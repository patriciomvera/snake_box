import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s650785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 68725987057755) (lf 57349) (lf 57349)) (node (lf 10256777044238889312262) (lf 1153058410180837560) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11142112669538808283150) (lf 3457381) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 56630151012359)) (node (node (lf 40133852274697) (lf 1008928926708973726) (lf 40133852274697) (lf 40133852274697)) (node (lf 120407194820747) (lf 3318163) (lf 120407194820747) (lf 120407194820747)) (node (lf 12685058197) (lf 1572928) (lf 12685058197) (lf 12685058197)) (lf 1053955576194228362)) (node (node (lf 42334217674757) (lf 66527500754985) (lf 42334217674757) (lf 42334217674757)) (node (lf 55528357437477) (lf 3178789) (lf 55528357437477) (lf 55528357437477)) (lf 7084382990303170461848) (lf 14027448465)) (node (node (lf 7600842271574581174406) (lf 2007157) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 92919941079177) (lf 3342661) (lf 92919941079177) (lf 92919941079177)) (lf 106115691372719) (lf 1777753))) (node (node (node (lf 4630814725) (lf 105181121531399715726983196) (lf 4630814725) (lf 4630814725)) (node (lf 31337759301641) (lf 208915598884980) (lf 31337759301641) (lf 31337759301641)) (node (lf 7010555477762724118670) (lf 3285391) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1035945575865442438)) (node (node (lf 92919001391241) (lf 123709890961617) (lf 92919001391241) (lf 92919001391241)) (node (lf 121506572230805) (lf 3178761) (lf 121506572230805) (lf 121506572230805)) (lf 93696104730989123407757334) (lf 14832738507)) (node (node (lf 95118293049477) (lf 1958123) (lf 95118293049477) (lf 95118293049477)) (node (lf 125906229436549) (lf 3162411) (lf 125906229436549) (lf 125906229436549)) (lf 12685107355) (lf 1794261)) (node (node (lf 97316510998665) (lf 136905641074869) (lf 97316510998665) (lf 97316510998665)) (node (lf 32438613270539) (lf 3342667) (lf 32438613270539) (lf 32438613270539)) (lf 21475369016) (lf 66526426767385))) (node (node (node (lf 2617319431) (lf 9298167940976811344076) (lf 2617319431) (lf 2617319431)) (node (lf 119309428007063) (lf 8255365183) (lf 119309428007063) (lf 119309428007063)) (node (lf 106114751766697) (lf 3449251) (lf 106114751766697) (lf 106114751766697)) (lf 119311039013063)) (node (node (lf 2885804043) (lf 15705358564) (lf 2885804043) (lf 2885804043)) (node (lf 34636696870935) (lf 3277077) (lf 34636696870935) (lf 34636696870935)) (lf 31339772715033) (lf 12322848423038629232654)) (node (node (lf 43432789811215) (lf 1679533) (lf 43432789811215) (lf 43432789811215)) (node (lf 10846928735012546469894) (lf 3522863) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 106115557138589) (lf 16443449557)) (node (node (lf 46731190509573) (lf 13798705064517816729654) (lf 46731190509573) (lf 46731190509573)) (node (lf 1053937981860438154) (lf 3277139) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 46734412161093) (lf 136904298930329))) (node (node (node (lf 11208417415) (lf 6376087631) (lf 11208417415) (lf 11208417415)) (node (lf 50031738724379) (lf 17249050817) (lf 50031738724379) (lf 50031738724379)) (node (lf 1532085) (lf 3506557) (lf 1532085) (lf 1532085)) (lf 58829040082955)) (node (node (lf 7453250302387237781643) (lf 7986815079) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 122606218076311) (lf 3195163) (lf 122606218076311) (lf 122606218076311)) (lf 106115288719529) (lf 131406606491791)) (node (node (lf 96216999387271) (lf 16040911023) (lf 96216999387271) (lf 96216999387271)) (node (lf 1384489) (lf 3326265) (lf 1384489) (lf 1384489)) (lf 4362592315) (lf 6376054807)) (node (node (lf 954862087519273109) (lf 66528305946681) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11879686309) (lf 3318163) (lf 11879686309) (lf 11879686309)) (lf 117111478853765) (lf 6107521051)))) (node (node (node (node (lf 1106053) (lf 68725718605853) (lf 1106053) (lf 1106053)) (node (lf 118208171548823) (lf 8389615675) (lf 118208171548823) (lf 118208171548823)) (node (lf 11142328850567594819598) (lf 3424615) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 12027736550504854511622)) (node (node (lf 84122371432583) (lf 1843297) (lf 84122371432583) (lf 84122371432583)) (node (lf 981886983952621706) (lf 3416479) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16443154581) (lf 1835104) (lf 16443154581) (lf 16443154581)) (lf 51132458688581)) (node (node (lf 81000834017453136196747268) (lf 57731139051561) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 29140078338053) (lf 3326245) (lf 29140078338053) (lf 29140078338053)) (lf 9150449853405433495704) (lf 123709085556881)) (node (node (lf 1224988445433233416) (lf 66528306044981) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101716168319113) (lf 3293511) (lf 101716168319113) (lf 101716168319113)) (lf 105015642808479) (lf 66526426882121))) (node (node (node (lf 11074084997) (lf 139103053766861) (lf 11074084997) (lf 11074084997)) (node (lf 48932092846101) (lf 16980599029) (lf 48932092846101) (lf 48932092846101)) (node (lf 8781505959783715618958) (lf 3277173) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 48933166964745)) (node (node (lf 6198790635083801870468) (lf 9445746397716005191888) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 103914386137229) (lf 3178765) (lf 103914386137229) (lf 103914386137229)) (lf 16577405111) (lf 121509793800333)) (node (node (lf 7527046280383705464964) (lf 16040943819) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1026919682631049348) (lf 3326251) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 16845889723) (lf 6241853525)) (node (node (lf 936828446616682632) (lf 1135043461982748852) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 58827026554891) (lf 3457357) (lf 58827026554891) (lf 58827026554891)) (lf 106115691389105) (lf 123709622509721))) (node (node (node (lf 4764852231) (lf 9298154428528259072156) (lf 4764852231) (lf 4764852231)) (node (lf 119309428007049) (lf 7986864191) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953460909) (lf 3187075) (lf 12953460909) (lf 12953460909)) (lf 972891882211819716)) (node (node (lf 5033517067) (lf 7047258149) (lf 5033517067) (lf 5033517067)) (node (lf 52231030431771) (lf 3211543) (lf 52231030431771) (lf 52231030431771)) (lf 35737953542169) (lf 100949364644899552838074382)) (node (node (lf 43433863536651) (lf 1957999) (lf 43433863536651) (lf 43433863536651)) (node (lf 100617059377319) (lf 3277107) (lf 100617059377319) (lf 100617059377319)) (lf 139101174472861) (lf 14832803989)) (node (node (lf 10182981059645553180693) (lf 135805189939383) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 24741897609229) (lf 3359063) (lf 24741897609229) (lf 24741897609229)) (lf 46734143692805) (lf 9150593986187843240088))) (node (node (node (lf 22541129293831) (lf 52232641437727) (lf 22541129293831) (lf 22541129293831)) (node (lf 10404224882845128286218) (lf 141303956119745) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 3825639461) (lf 3408255) (lf 3825639461) (lf 3825639461)) (lf 12175256455500821782538)) (node (node (lf 42332338626571) (lf 7986798663) (lf 42332338626571) (lf 42332338626571)) (node (lf 105014031999119) (lf 3326235) (lf 105014031999119) (lf 105014031999119)) (lf 136901614297257) (lf 8781650092566125297806)) (node (node (lf 113811198713999) (lf 1076488969238724782) (lf 113811198713999) (lf 113811198713999)) (node (lf 31338833174537) (lf 3506491) (lf 31338833174537) (lf 31338833174537)) (lf 35738356146207) (lf 103367511432038939215052822)) (node (node (lf 17044108140551) (lf 113643491687329514818043960) (lf 17044108140551) (lf 17044108140551)) (node (lf 11611185293) (lf 3473761) (lf 11611185293) (lf 11611185293)) (lf 1026932878649892996) (lf 14832853195)))) (node (node (node (node (lf 1089541) (lf 68725987057741) (lf 1089541) (lf 1089541)) (node (lf 118209782210711) (lf 13946297033705294348346) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015105904807) (lf 3178857) (lf 105015105904807) (lf 105015105904807)) (lf 127008023060679)) (node (node (lf 110511187370119) (lf 193520556818524) (lf 110511187370119) (lf 110511187370119)) (node (lf 1279038238836817932) (lf 3514795) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 3825655847) (lf 1495245658989871172)) (node (node (lf 95118293049483) (lf 1925227) (lf 95118293049483) (lf 95118293049483)) (node (lf 10773348927599102173188) (lf 3309863) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 4228341787) (lf 14027399313)) (node (node (lf 149534722342920) (lf 13724936103172250435636) (lf 149534722342920) (lf 149534722342920)) (node (lf 792726454291169416) (lf 3424585) (lf 792726454291169416) (lf 792726454291169416)) (lf 864796144030826654) (lf 66526963769429))) (node (node (node (lf 13221601413) (lf 139103322218709) (lf 13221601413) (lf 13221601413)) (node (lf 10330573028832560988180) (lf 17249050813) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 97318524526737) (lf 3211639) (lf 97318524526737) (lf 97318524526737)) (lf 12101532535098123534404)) (node (node (lf 7379454317793767399558) (lf 1153045214564909264) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 846763051944411276) (lf 3375377) (lf 846763051944411276) (lf 846763051944411276)) (lf 12282290327) (lf 1695823)) (node (node (lf 1171471) (lf 2072811) (lf 1171471) (lf 1171471)) (node (lf 56628003282983) (lf 3457325) (lf 56628003282983) (lf 56628003282983)) (lf 9224227824150619963546) (lf 6241820741)) (node (node (lf 936845489248239752) (lf 8121147495) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 102816082665643) (lf 3408207) (lf 102816082665643) (lf 102816082665643)) (lf 141300197695665) (lf 123709622493385))) (node (node (node (lf 79187223900077411688054791) (lf 6510338139) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 7969822186296669536392) (lf 1720442135784570942) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11879653521) (lf 3277179) (lf 11879653521) (lf 11879653521)) (lf 972891882211819656)) (node (node (lf 11476770955) (lf 13134604255219358924836) (lf 11476770955) (lf 11476770955)) (node (lf 10551816850382935736334) (lf 3326231) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 66524279119897) (lf 122609439695047)) (node (node (lf 43433863667727) (lf 7449927759) (lf 43433863667727) (lf 43433863667727)) (node (lf 127004935774343) (lf 3424565) (lf 127004935774343) (lf 127004935774343)) (lf 9298023808194401697964) (lf 9003002018649834291348)) (node (node (lf 99516339658901) (lf 2039929) (lf 99516339658901) (lf 99516339658901)) (node (lf 164929764409356) (lf 3211609) (lf 164929764409356) (lf 164929764409356)) (lf 55530505150469) (lf 6376104027))) (node (node (node (lf 40134925950983) (lf 123710025195727) (lf 40134925950983) (lf 40134925950983)) (node (lf 10404369013426501148682) (lf 3187075) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 7852171301) (lf 3539327) (lf 7852171301) (lf 7852171301)) (lf 129206509478091)) (node (node (lf 15944059559941) (lf 16577847527) (lf 15944059559941) (lf 15944059559941)) (node (lf 855771350710796430) (lf 3473693) (lf 855771350710796430) (lf 855771350710796430)) (lf 136902151184565) (lf 123709085573325)) (node (node (lf 96217938911367) (lf 17248936145) (lf 96217938911367) (lf 96217938911367)) (node (lf 57728185999397) (lf 3440961) (lf 57728185999397) (lf 57728185999397)) (lf 4228341807) (lf 14564384919)) (node (node (lf 47830433718279) (lf 136905775325369) (lf 47830433718279) (lf 47830433718279)) (node (lf 25841409253391) (lf 3162467) (lf 25841409253391) (lf 25841409253391)) (lf 47834058006599) (lf 16846151899)))) (node (node (node (node (lf 4630585349) (lf 51132995575837) (lf 4630585349) (lf 4630585349)) (node (lf 1253401) (lf 138004414546106) (lf 1253401) (lf 1253401)) (node (lf 105015105872015) (lf 3457387) (lf 105015105872015) (lf 105015105872015)) (lf 127007486173319)) (node (node (lf 110510650499205) (lf 123710025212113) (lf 110510650499205) (lf 110510650499205)) (node (lf 10478164980977407000588) (lf 3383707) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 4228309015) (lf 12249052438445024641036)) (node (node (lf 112709673787525) (lf 8255266891) (lf 112709673787525) (lf 112709673787525)) (node (lf 125905692598437) (lf 3424553) (lf 125905692598437) (lf 125905692598437)) (lf 8254873627) (lf 745557)) (node (node (lf 114908697059469) (lf 139104933028053) (lf 114908697059469) (lf 114908697059469)) (node (lf 1400875) (lf 3162443) (lf 1400875) (lf 1400875)) (lf 175926223028280) (lf 66526426865689))) (node (node (node (lf 7231862348606289805445) (lf 139103322218653) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101715094462613) (lf 139104664395965) (lf 101715094462613) (lf 101715094462613)) (node (lf 11879702697) (lf 3342711) (lf 11879702697) (lf 11879702697)) (lf 12101532535098123534344)) (node (node (lf 1812045835) (lf 194620672491620) (lf 1812045835) (lf 1812045835)) (node (lf 8117414155484147122316) (lf 3490065) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1515577) (lf 61028197556239)) (node (node (lf 17043571204103) (lf 1876173) (lf 17043571204103) (lf 17043571204103)) (node (lf 30239724199943) (lf 3408175) (lf 30239724199943) (lf 30239724199943)) (lf 103916399599773) (lf 7852433429)) (node (node (lf 46731190542357) (lf 7986798679) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816082649227) (lf 3539279) (lf 102816082649227) (lf 102816082649227)) (lf 1153027620231151792) (lf 119311307448473))) (node (node (node (lf 13355786375) (lf 53332690001951) (lf 13355786375) (lf 13355786375)) (node (lf 17044376608779) (lf 17249050873) (lf 17044376608779) (lf 17044376608779)) (node (lf 483381) (lf 3391869) (lf 483381) (lf 483381)) (lf 58829174317131)) (node (node (lf 13624270987) (lf 16443547845) (lf 13624270987) (lf 13624270987)) (node (lf 10551960982613777367054) (lf 3473689) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 66524279021593) (lf 131405532717199)) (node (node (lf 87420906365067) (lf 13503516619794991923246) (lf 87420906365067) (lf 87420906365067)) (node (lf 1035927981531660455) (lf 3522871) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 9298023808193998979228) (lf 7986683991)) (node (node (lf 117110136316053) (lf 66528440295513) (lf 117110136316053) (lf 117110136316053)) (node (lf 95119232770189) (lf 3244381) (lf 95119232770189) (lf 95119232770189)) (lf 117111747322053) (lf 6376087627))) (node (node (node (lf 22541666164741) (lf 123710025097375) (lf 22541666164741) (lf 22541666164741)) (node (lf 102814874558603) (lf 3252619) (lf 102814874558603) (lf 102814874558603)) (node (lf 12416622757) (lf 1294366) (lf 12416622757) (lf 12416622757)) (lf 129207314800843)) (node (node (lf 42333143965709) (lf 16577781927) (lf 42333143965709) (lf 42333143965709)) (node (lf 999903581552427150) (lf 3440927) (lf 999903581552427150) (lf 999903581552427150)) (lf 106115288604825) (lf 14027448521)) (node (node (lf 6420178585566483398790) (lf 2105521) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 10920940888539839889416) (lf 3547567) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 4228309023) (lf 16577650887)) (node (node (lf 47832447049751) (lf 1153058410315284664) (lf 47832447049751) (lf 47832447049751)) (node (lf 34637770711055) (lf 3309923) (lf 34637770711055) (lf 34637770711055)) (lf 47833655336967) (lf 16846119067))))) (node (node (node (node (node (lf 90117) (lf 53332555816989) (lf 90117) (lf 90117)) (node (lf 10256777044239291965446) (lf 2056315) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11142328850567594852390) (lf 3506533) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 56630687883271)) (node (node (lf 40134926016521) (lf 1008928926708908190) (lf 40134926016521) (lf 40134926016521)) (node (lf 120409073901723) (lf 3326211) (lf 120409073901723) (lf 120409073901723)) (node (lf 16443220149) (lf 1638472) (lf 16443220149) (lf 16443220149)) (lf 1053962173263995018)) (node (node (lf 42334217805837) (lf 57731273269289) (lf 42334217805837) (lf 42334217805837)) (node (lf 29139809902597) (lf 3227941) (lf 29139809902597) (lf 29139809902597)) (lf 9150449853405433594024) (lf 123709085556937)) (node (node (lf 7600842271574514024582) (lf 68727597867109) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 101716705222823) (lf 3211591) (lf 101716705222823) (lf 101716705222823)) (lf 106115691372703) (lf 53332287348809))) (node (node (node (lf 78582687194285503361908741) (lf 123709890977997) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 48929945346057) (lf 1711436586065756252) (lf 48929945346057) (lf 48929945346057)) (node (lf 8781505959783715651750) (lf 3482023) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1646665)) (node (node (lf 110511187435657) (lf 141302345474265) (lf 110511187435657) (lf 110511187435657)) (node (lf 103914386186381) (lf 3358987) (lf 103914386186381) (lf 103914386186381)) (lf 12819308727) (lf 13758980237)) (node (node (lf 112710479093893) (lf 2056427) (lf 112710479093893) (lf 112710479093893)) (node (lf 1026919682631073957) (lf 3244331) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 16845873339) (lf 1794263)) (node (node (lf 114908697043081) (lf 139104664461493) (lf 114908697043081) (lf 114908697043081)) (node (lf 58827831877675) (lf 3375437) (lf 58827831877675) (lf 58827831877675)) (lf 106115691421881) (lf 103972048106303450790821912))) (node (node (node (lf 4764803079) (lf 8265136760400524181660) (lf 4764803079) (lf 4764803079)) (node (lf 101715094446217) (lf 8255299679) (lf 101715094446217) (lf 101715094446217)) (node (lf 97318390276241) (lf 3473785) (lf 97318390276241) (lf 97318390276241)) (lf 119310502125705)) (node (node (lf 5033287691) (lf 1876069) (lf 5033287691) (lf 5033287691)) (node (lf 52228882915351) (lf 3293461) (lf 52228882915351) (lf 52228882915351)) (lf 66524279136297) (lf 12322920480632667160590)) (node (node (lf 43433863553039) (lf 16980418733) (lf 43433863553039) (lf 43433863553039)) (node (lf 10847144912193109426215) (lf 3162419) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 139101174472885) (lf 14564368533)) (node (node (lf 46732801187861) (lf 136905775440087) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053944578930204810) (lf 3293523) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 55530505183301) (lf 136903761928345))) (node (node (node (lf 7305658333200028598407) (lf 52232909873183) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 50029859659787) (lf 141304224555201) (lf 50029859659787) (lf 50029859659787)) (node (lf 1532087) (lf 3539325) (lf 1532087) (lf 1532087)) (lf 58829979639883)) (node (node (lf 1155085) (lf 7047274567) (lf 1155085) (lf 1155085)) (node (lf 105014032031887) (lf 3244315) (lf 105014032031887) (lf 105014032031887)) (lf 106115288719513) (lf 8781650092566125297862)) (node (node (lf 113809185431687) (lf 16040714415) (lf 113809185431687) (lf 113809185431687)) (node (lf 31338833174565) (lf 3359035) (lf 31338833174565) (lf 31338833174565)) (lf 35738356211759) (lf 7986667591)) (node (node (lf 954862087250813060) (lf 13872496543863466164312) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11879686285) (lf 3375457) (lf 11879686285) (lf 11879686285)) (lf 125907571875973) (lf 8255135771)))) (node (node (node (node (lf 1138821) (lf 53332555767885) (lf 1138821) (lf 1138821)) (node (lf 100615582834823) (lf 8255266907) (lf 100615582834823) (lf 100615582834823)) (node (lf 97318524510351) (lf 3457383) (lf 97318524510351) (lf 97318524510351)) (lf 118211393167559)) (node (node (lf 92918464454791) (lf 1585320401457348696) (lf 92918464454791) (lf 92918464454791)) (node (lf 1286173) (lf 3424517) (lf 1286173) (lf 1286173)) (node (lf 9002857885867424645268) (lf 2031736) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 42336231399437)) (node (node (lf 86321394720907) (lf 66527500509225) (lf 86321394720907) (lf 86321394720907)) (node (lf 55528894341157) (lf 3211559) (lf 55528894341157) (lf 55528894341157)) (lf 9150449853405299277976) (lf 14027432081)) (node (node (lf 1224988445433233416) (lf 68727329300565) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101716705222793) (lf 3342663) (lf 101716705222793) (lf 101716705222793)) (lf 864796144299327662) (lf 48934106505241))) (node (node (node (lf 13221568645) (lf 121510733389981) (lf 13221568645) (lf 13221568645)) (node (lf 48932092846089) (lf 16980599005) (lf 48932092846089) (lf 48932092846089)) (node (lf 8781505959233624260750) (lf 3309941) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 57729259986953)) (node (node (lf 7379382255801213173892) (lf 1013431976714764496) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 121506572181645) (lf 3244301) (lf 121506572181645) (lf 121506572181645)) (lf 12819292327) (lf 13758931085)) (node (node (lf 7527046286980976582794) (lf 16040943787) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1368103) (lf 3375405) (lf 1368103) (lf 1368103)) (lf 12550758555) (lf 5973385285)) (node (node (lf 7674638247921714299016) (lf 1117027413064843444) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 10994520702001000833034) (lf 3490125) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 141300197744825) (lf 136903762043081))) (node (node (node (lf 2617434119) (lf 9298167940976408625308) (lf 2617434119) (lf 2617434119)) (node (lf 828746454143238280) (lf 7986733119) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11879686289) (lf 3195259) (lf 11879686289) (lf 11879686289)) (lf 7969930299079227113608)) (node (node (lf 80396297311661228071944203) (lf 7852564549) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 34636696838159) (lf 3227927) (lf 34636696838159) (lf 34636696838159)) (lf 66524816023605) (lf 131405666967755)) (node (node (lf 25840603750407) (lf 7449960527) (lf 25840603750407) (lf 25840603750407)) (node (lf 96218610196615) (lf 3309875) (lf 96218610196615) (lf 96218610196615)) (lf 103915996946589) (lf 16443416773)) (node (node (lf 10182981059645284720644) (lf 136356019618006) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1351104630041640972) (lf 3424599) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 55530236715013) (lf 9150562459341049888920))) (node (node (node (lf 40133315338247) (lf 6376054815) (lf 40133315338247) (lf 40133315338247)) (node (lf 10404368998033204142090) (lf 17248821441) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 3825639445) (lf 3441023) (lf 3825639445) (lf 3825639445)) (lf 12175328519691929477130)) (node (node (lf 24740957888523) (lf 7986798631) (lf 24740957888523) (lf 24740957888523)) (node (lf 122606218043535) (lf 3375389) (lf 122606218043535) (lf 122606218043535)) (lf 136901614297241) (lf 8781650092566125265038)) (node (node (lf 96217938911371) (lf 2105583) (lf 96217938911371) (lf 96217938911371)) (node (lf 57728185999399) (lf 3350935) (lf 57728185999399) (lf 57728185999399)) (lf 4362592303) (lf 14967054551)) (node (node (lf 30238650343447) (lf 13872496543862660726840) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992653) (lf 3490145) (lf 12684992653) (lf 12684992653)) (lf 1026937276696404100) (lf 16846135515)))) (node (node (node (node (lf 872488965) (lf 53332555702301) (lf 872488965) (lf 872488965)) (node (lf 963870386419859607) (lf 139105067032763) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 96218744414351) (lf 3211625) (lf 96218744414351) (lf 96218744414351)) (lf 118210990497927)) (node (node (lf 110512261111943) (lf 193520556818520) (lf 110512261111943) (lf 110512261111943)) (node (lf 10478164980977407000588) (lf 3522821) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 3825655831) (lf 12249052438445024641036)) (node (node (lf 112710479093899) (lf 8255299691) (lf 112710479093899) (lf 112710479093899)) (node (lf 10773348927599370608644) (lf 3326247) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 8254906427) (lf 15101206673)) (node (node (lf 149534722326536) (lf 13724918087123332661300) (lf 149534722326536) (lf 149534722326536)) (node (lf 828755251310133384) (lf 3457353) (lf 828755251310133384) (lf 828755251310133384)) (lf 860289795624386718) (lf 53332287332377))) (node (node (node (lf 11074183301) (lf 123709890928797) (lf 11074183301) (lf 11074183301)) (node (lf 10330573028832560988168) (lf 141304224522429) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11879702701) (lf 3228023) (lf 11879702701) (lf 11879702701)) (lf 12101460469257547055112)) (node (node (lf 7379454317793767399556) (lf 1153045214430691536) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 990878240020267148) (lf 3408145) (lf 990878240020267148) (lf 990878240020267148)) (lf 16577388711) (lf 61028197556295)) (node (node (lf 17043571204107) (lf 1925325) (lf 17043571204107) (lf 17043571204107)) (node (lf 30239321546759) (lf 3506477) (lf 30239321546759) (lf 30239321546759)) (lf 106115557187757) (lf 6241820693)) (node (node (lf 1220629) (lf 8121147479) (lf 1220629) (lf 1220629)) (node (lf 96218878664843) (lf 3440975) (lf 96218878664843) (lf 96218878664843)) (lf 869299194305118384) (lf 136904298930389))) (node (node (node (lf 9597689991) (lf 53332690034719) (lf 9597689991) (lf 9597689991)) (node (lf 972878684850667656) (lf 1720442135784439870) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953460881) (lf 3309947) (lf 12953460881) (lf 12953460881)) (lf 972891882211803272)) (node (node (lf 13624254603) (lf 2007269) (lf 13624254603) (lf 13624254603)) (node (lf 10551960965571011592206) (lf 3375385) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 35737953443865) (lf 131405532717255)) (node (node (lf 81604190059559036492267526) (lf 7449927727) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 127005875364007) (lf 3473717) (lf 127005875364007) (lf 127005875364007)) (lf 9298023808194401697948) (lf 1761367)) (node (node (lf 117108525703317) (lf 66528440393833) (lf 117108525703317) (lf 117108525703317)) (node (lf 1351104630041640972) (lf 3277145) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 11953868503918762827780) (lf 6241869899))) (node (node (node (lf 13745036271621) (lf 123710025195679) (lf 13745036271621) (lf 13745036271621)) (node (lf 87421711769739) (lf 3195139) (lf 87421711769739) (lf 87421711769739)) (node (lf 7852171285) (lf 1179664) (lf 7852171285) (lf 7852171285)) (lf 113813212455051)) (node (node (lf 24740152582149) (lf 16040911047) (lf 24740152582149) (lf 24740152582149)) (node (lf 999886538786652302) (lf 3490077) (lf 999886538786652302) (lf 999886538786652302)) (lf 101716973658265) (lf 14027448525)) (node (node (lf 113810124955783) (lf 17248936113) (lf 113810124955783) (lf 113810124955783)) (node (lf 57727112224777) (lf 3473729) (lf 57727112224777) (lf 57727112224777)) (lf 4228341791) (lf 14967038151)) (node (node (lf 47832447000599) (lf 136905641107641) (lf 47832447000599) (lf 47832447000599)) (node (lf 61026049810471) (lf 3195235) (lf 61026049810471) (lf 61026049810471)) (lf 56630151028807) (lf 14967070875)))) (node (node (node (node (lf 1409392645) (lf 68725718556701) (lf 1409392645) (lf 1409392645)) (node (lf 13745439023113) (lf 2072701) (lf 13745439023113) (lf 13745439023113)) (node (lf 131404458746023) (lf 3539307) (lf 131404458746023) (lf 131404458746023)) (lf 127008023044231)) (node (node (lf 92919001325701) (lf 141302345490653) (lf 92919001325701) (lf 92919001325701)) (node (lf 1279072873654419468) (lf 3457287) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 3691307031) (lf 1495245658989821964)) (node (node (lf 95118293082253) (lf 8255266859) (lf 95118293082253) (lf 95118293082253)) (node (lf 99517145063557) (lf 3457321) (lf 99517145063557) (lf 99517145063557)) (lf 11585104751532957843482) (lf 745559)) (node (node (lf 97316511015049) (lf 139104933028021) (lf 97316511015049) (lf 97316511015049)) (node (lf 32438747504683) (lf 3244363) (lf 32438747504683) (lf 32438747504683)) (lf 175926223028280) (lf 66526963769417))) (node (node (node (lf 1105927) (lf 121510330736797) (lf 1105927) (lf 1105927)) (node (lf 119307280507029) (lf 16980353213) (lf 119307280507029) (lf 119307280507029)) (node (lf 106114751783057) (lf 3375481) (lf 106114751783057) (lf 106114751783057)) (lf 12101532535098123517960)) (node (node (lf 2885787659) (lf 1892581) (lf 2885787659) (lf 2885787659)) (node (lf 990895282651824268) (lf 3522833) (lf 990895282651824268) (lf 990895282651824268)) (lf 35737953558569) (lf 52232104501263)) (node (node (lf 25839664226311) (lf 1876141) (lf 25839664226311) (lf 25839664226311)) (node (lf 56628540203047) (lf 3440943) (lf 56628540203047) (lf 56628540203047)) (lf 139100906021037) (lf 102762974726248130400518164)) (node (node (lf 46730922074117) (lf 7986798647) (lf 46730922074117) (lf 46730922074117)) (node (lf 129205167055019) (lf 3162451) (lf 129205167055019) (lf 129205167055019)) (lf 1153027620231119024) (lf 136903762026649))) (node (node (node (lf 10134610055) (lf 6510338127) (lf 10134610055) (lf 10134610055)) (node (lf 32437673631771) (lf 141304224751841) (lf 32437673631771) (lf 32437673631771)) (node (lf 483383) (lf 3416479) (lf 483383) (lf 483383)) (lf 43435877294091)) (node (node (lf 11476885643) (lf 16443547813) (lf 11476885643) (lf 11476885643)) (node (lf 86441664369572064459407374) (lf 3490073) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 94300641436780481776877608) (lf 131406606491847)) (node (node (lf 96216999387275) (lf 16040943823) (lf 96216999387275) (lf 96216999387275)) (node (lf 1035923583082487942) (lf 3178809) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1564735) (lf 5973401623)) (node (node (lf 99516339626117) (lf 66528440164409) (lf 99516339626117) (lf 99516339626117)) (node (lf 11611234469) (lf 3277149) (lf 11611234469) (lf 11611234469)) (lf 125907840344261) (lf 8255168603))) (node (node (node (lf 40133852209157) (lf 122610245034143) (lf 40133852209157) (lf 40133852209157)) (node (lf 120407060603019) (lf 3260675) (lf 120407060603019) (lf 120407060603019)) (node (lf 12416622741) (lf 1376296) (lf 12416622741) (lf 12416622741)) (lf 120410416439435)) (node (node (lf 42334217707533) (lf 15503777959) (lf 42334217707533) (lf 42334217707533)) (node (lf 1351717) (lf 3473695) (lf 1351717) (lf 1351717)) (lf 136902151184553) (lf 114912858284177)) (node (node (lf 7600770206283894702214) (lf 1712305) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 89464347826474012186542088) (lf 3178821) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 4228243487) (lf 14430036119)) (node (node (lf 47832446984199) (lf 9445854497302812229816) (lf 47832446984199) (lf 47832446984199)) (node (lf 61027123585063) (lf 3342691) (lf 61027123585063) (lf 61027123585063)) (lf 56629748359175) (lf 9224371956933029609626))))) (node (node (node (node (node (lf 90119) (lf 68725718605901) (lf 90119) (lf 90119)) (node (lf 87421443301511) (lf 8389615723) (lf 87421443301511) (lf 87421443301511)) (node (lf 11142328842320922066958) (lf 3539301) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 12027736550504854519879)) (node (node (lf 40134926082057) (lf 1008928926440472734) (lf 40134926082057) (lf 40134926082057)) (node (lf 981871590655615114) (lf 3350935) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12148056213) (lf 1671244) (lf 12148056213) (lf 12148056213)) (lf 1053962173398212746)) (node (node (lf 80999653353768227677749252) (lf 66527500738633) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 55528894308389) (lf 3260709) (lf 55528894308389) (lf 55528894308389)) (lf 9150449853405433594008) (lf 14027432137)) (node (node (lf 1187857) (lf 68727597867093) (lf 1187857) (lf 1187857)) (node (lf 101716168335497) (lf 3227975) (lf 101716168335497) (lf 101716168335497)) (lf 106115691307167) (lf 66526963769431))) (node (node (node (lf 9463472261) (lf 139103322218715) (lf 9463472261) (lf 9463472261)) (node (lf 31337759285257) (lf 208915598884956) (lf 31337759285257) (lf 31337759285257)) (node (lf 8781442908838841073806) (lf 3178869) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 40136939708425)) (node (node (lf 110512261177481) (lf 141302345474257) (lf 110512261177481) (lf 110512261177481)) (node (lf 121506572230797) (lf 3391755) (lf 121506572230797) (lf 121506572230797)) (lf 12416639143) (lf 14027432077)) (node (node (lf 112711552966797) (lf 1925323) (lf 112711552966797) (lf 112711552966797)) (node (lf 1026915284316102788) (lf 3260715) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 12819325099) (lf 14631485652)) (node (node (lf 114910844559497) (lf 139104664330421) (lf 114910844559497) (lf 114910844559497)) (node (lf 58826892337163) (lf 3391821) (lf 58826892337163) (lf 58826892337163)) (lf 106115691421873) (lf 123709622509769))) (node (node (node (lf 1543626759) (lf 9298167940976811344028) (lf 1543626759) (lf 1543626759)) (node (lf 119307280490633) (lf 8255299647) (lf 119307280490633) (lf 119307280490633)) (node (lf 11879686313) (lf 3506553) (lf 11879686313) (lf 11879686313)) (lf 119310502109321)) (node (node (lf 2885902347) (lf 7852597349) (lf 2885902347) (lf 2885902347)) (node (lf 34636696870927) (lf 3326229) (lf 34636696870927) (lf 34636696870927)) (lf 66524279136281) (lf 12322920488879339945998)) (node (node (lf 25840603750411) (lf 16980222125) (lf 25840603750411) (lf 25840603750411)) (node (lf 10847144912192706764806) (lf 3195187) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 106115557073053) (lf 14832804037)) (node (node (lf 10182836931263069331460) (lf 136905775440055) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1053944579064422538) (lf 3342675) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 42336097181701) (lf 9150593986187843240136))) (node (node (node (lf 1122313) (lf 6376087583) (lf 1122313) (lf 1122313)) (node (lf 50031738740763) (lf 17249018081) (lf 50031738740763) (lf 50031738740763)) (node (lf 12483739828) (lf 3359103) (lf 12483739828) (lf 12483739828)) (lf 50033081278475)) (node (node (lf 15944059559947) (lf 7047274535) (lf 15944059559947) (lf 15944059559947)) (node (lf 122606218076303) (lf 3277083) (lf 122606218076303) (lf 122606218076303)) (lf 136902151184567) (lf 8191291231262545068174)) (node (node (lf 96217938927759) (lf 131407411798191) (lf 96217938927759) (lf 96217938927759)) (node (lf 22542605918217) (lf 3391803) (lf 22542605918217) (lf 22542605918217)) (lf 35738356211743) (lf 5839052823)) (node (node (lf 954862087519248516) (lf 13872496543863466164280) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 103915460010125) (lf 3408225) (lf 103915460010125) (lf 103915460010125)) (lf 117111747289221) (lf 104576584825608357357895706)))) (node (node (node (node (lf 1138823) (lf 68725987057749) (lf 1138823) (lf 1138823)) (node (lf 118207768879239) (lf 8255266875) (lf 118207768879239) (lf 118207768879239)) (node (lf 131404458762415) (lf 3506535) (lf 131404458762415) (lf 131404458762415)) (lf 127007486189767)) (node (node (lf 110510650499207) (lf 1585320401457348696) (lf 110510650499207) (lf 110510650499207)) (node (lf 15944730714125) (lf 3449251) (lf 15944730714125) (lf 15944730714125)) (node (lf 1499191) (lf 2064508) (lf 1499191) (lf 1499191)) (lf 51132458688525)) (node (node (lf 95117487743115) (lf 13282196222757368004648) (lf 95117487743115) (lf 95117487743115)) (node (lf 55528357404677) (lf 3227943) (lf 55528357404677) (lf 55528357404677)) (lf 1531963) (lf 15101206729)) (node (node (lf 1224988445433233416) (lf 68727329300533) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 6789194545579406164104) (lf 3375433) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 864796144299327646) (lf 66526426882073))) (node (node (node (lf 10000375941) (lf 139103053766813) (lf 10000375941) (lf 10000375941)) (node (lf 10330428896601853558792) (lf 16980598973) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97318524526761) (lf 3342709) (lf 97318524526761) (lf 97318524526761)) (lf 48933166948361)) (node (node (lf 7379454313395251101828) (lf 1153045214564942040) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 121508719730837) (lf 3211535) (lf 121508719730837) (lf 121508719730837)) (lf 12819292311) (lf 14832738445)) (node (node (lf 7527046286980775231620) (lf 16846250155) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 30239724216359) (lf 3391789) (lf 30239724216359) (lf 30239724216359)) (lf 16845856939) (lf 7852466261)) (node (node (lf 936845489248256140) (lf 1135041811574325428) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 10994736881380184383498) (lf 3539277) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 106115557171377) (lf 119311441666201))) (node (node (node (lf 4764917767) (lf 1826911) (lf 4764917767) (lf 4764917767)) (node (lf 972861642219094152) (lf 7449862207) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106114751733905) (lf 3219847) (lf 106114751733905) (lf 106114751733905)) (lf 936859236700815496)) (node (node (lf 9597722763) (lf 7852564517) (lf 9597722763) (lf 9597722763)) (node (lf 52228882882575) (lf 3277079) (lf 52228882882575) (lf 52228882882575)) (lf 31339638497305) (lf 114912858267791)) (node (node (lf 43432789794823) (lf 7449960495) (lf 43432789794823) (lf 43432789794823)) (node (lf 127005338443943) (lf 3326259) (lf 127005338443943) (lf 127005338443943)) (lf 139100905971869) (lf 14295802005)) (node (node (lf 10182981059645553156100) (lf 136356019486902) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 164929764409380) (lf 3473751) (lf 164929764409380) (lf 164929764409380)) (lf 55531042086981) (lf 9150593986187708924056))) (node (node (node (lf 22541666164743) (lf 6375989279) (lf 22541666164743) (lf 22541666164743)) (node (lf 10404369013426501156891) (lf 1157563659344150720) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 7852204085) (lf 3473791) (lf 7852204085) (lf 7852204085)) (lf 12175328519692063694858)) (node (node (lf 42333143932939) (lf 6912794663) (lf 42333143932939) (lf 42333143932939)) (node (lf 122608365592727) (lf 3391773) (lf 122608365592727) (lf 122608365592727)) (lf 106115288703145) (lf 8781650092016033906830)) (node (node (lf 113810124955787) (lf 1958097) (lf 113810124955787) (lf 113810124955787)) (node (lf 57727112241161) (lf 3375425) (lf 57727112241161) (lf 57727112241161)) (lf 4362592287) (lf 14564384967)) (node (node (lf 47830836387863) (lf 13872496542763149099064) (lf 47830836387863) (lf 47830836387863)) (node (lf 6936768500368374268044) (lf 3514795) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1026937276964839556) (lf 14832853147)))) (node (node (node (node (lf 1409359877) (lf 68725987057693) (lf 1409359877) (lf 1409359877)) (node (lf 963870386017198214) (lf 138555311341786) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 131403384971431) (lf 3359083) (lf 131403384971431) (lf 131403384971431)) (lf 127007083520135)) (node (node (lf 84122371432581) (lf 193520556802136) (lf 84122371432581) (lf 84122371432581)) (node (lf 1279072873654468628) (lf 3547567) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 7986421815) (lf 1495237412451287052)) (node (node (lf 86321394720901) (lf 7449960523) (lf 86321394720901) (lf 86321394720901)) (node (lf 99517413531813) (lf 3375401) (lf 99517413531813) (lf 99517413531813)) (lf 3959775259) (lf 8265082710607389065360)) (node (node (lf 79724190736521) (lf 13724936101521842143284) (lf 79724190736521) (lf 79724190736521)) (node (lf 828759099802173576) (lf 3490121) (lf 828759099802173576) (lf 828759099802173576)) (lf 1581121) (lf 66526426865737))) (node (node (node (lf 13221666949) (lf 139103322218701) (lf 13221666949) (lf 13221666949)) (node (lf 10330573028832560971784) (lf 16980549853) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106114751783081) (lf 3252619) (lf 106114751783081) (lf 106114751783081)) (lf 12101532526851584983048)) (node (node (lf 1138699) (lf 843877) (lf 1138699) (lf 1138699)) (node (lf 990895282651873428) (lf 3440913) (lf 990895282651873428) (lf 990895282651873428)) (lf 16577388695) (lf 43435743043599)) (node (node (lf 25839664226315) (lf 1925293) (lf 25839664226315) (lf 25839664226315)) (node (lf 56628540153895) (lf 3522861) (lf 56628540153895) (lf 56628540153895)) (lf 106115557187741) (lf 7852433477)) (node (node (lf 15944596496389) (lf 8121147447) (lf 15944596496389) (lf 15944596496389)) (node (lf 129204361732267) (lf 3457359) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595545776) (lf 123709622493337))) (node (node (node (lf 10134560903) (lf 53332690001999) (lf 10134560903) (lf 10134560903)) (node (lf 972878684850651272) (lf 1720442135247568958) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 7084346957107568115856) (lf 3342715) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1663051)) (node (node (lf 10403045515) (lf 1876165) (lf 10403045515) (lf 10403045515)) (node (lf 10551960982613777399830) (lf 3408153) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 66524816023593) (lf 113813078204559)) (node (node (lf 81605370651179753903570950) (lf 61029808201775) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 127005338427527) (lf 3424567) (lf 127005338427527) (lf 127005338427527)) (lf 9298023808194401632412) (lf 6376071255)) (node (node (lf 99516071190661) (lf 66528440393817) (lf 99516071190661) (lf 99516071190661)) (node (lf 164929764360204) (lf 3391835) (lf 164929764360204) (lf 164929764360204)) (lf 11953940565910847266820) (lf 8255152219))) (node (node (node (lf 22541129293829) (lf 123710025162959) (lf 22541129293829) (lf 22541129293829)) (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363716797751741415444) (lf 1245208) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 120410282221707)) (node (node (lf 42332338626565) (lf 16040911015) (lf 42332338626565) (lf 42332338626565)) (node (lf 999903581552459926) (lf 3522845) (lf 999903581552459926) (lf 999903581552459926)) (lf 136901614280873) (lf 114912858316945)) (node (node (lf 113811198697607) (lf 16040730801) (lf 113811198697607) (lf 113811198697607)) (node (lf 10920724715757726105608) (lf 3506497) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 34638307647519) (lf 16577716439)) (node (node (lf 30238650327047) (lf 141303956054201) (lf 30238650327047) (lf 30238650327047)) (node (lf 34637770743823) (lf 3228003) (lf 34637770743823) (lf 34637770743823)) (lf 43435608825863) (lf 16846119115)))) (node (node (node (node (lf 2483200005) (lf 68725718491165) (lf 2483200005) (lf 2483200005)) (node (lf 31337759301653) (lf 68727732084829) (lf 31337759301653) (lf 31337759301653)) (node (lf 131403384938639) (lf 3211631) (lf 131403384938639) (lf 131403384938639)) (lf 963883583378350214)) (node (node (lf 110511187370117) (lf 123710025179345) (lf 110511187370117) (lf 110511187370117)) (node (lf 86322065875085) (lf 3490055) (lf 86322065875085) (lf 86322065875085)) (lf 7986405415) (lf 13758980293)) (node (node (lf 112710479126669) (lf 7181262891) (lf 112710479126669) (lf 112710479126669)) (node (lf 125906229469349) (lf 3506473) (lf 125906229469349) (lf 125906229469349)) (lf 12819341499) (lf 185823505596500)) (node (node (lf 114908697059465) (lf 136905641205973) (lf 114908697059465) (lf 114908697059465)) (node (lf 25841543503883) (lf 3260747) (lf 25841543503883) (lf 25841543503883)) (lf 21475369022) (lf 53332287234073))) (node (node (node (lf 1006706695) (lf 139103053717661) (lf 1006706695) (lf 1006706695)) (node (lf 101715094462601) (lf 9445872513900345000124) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953460911) (lf 3408249) (lf 12953460911) (lf 12953460911)) (lf 119310502125765)) (node (node (lf 5033271307) (lf 1925349) (lf 5033271307) (lf 5033271307)) (node (lf 1302559) (lf 3178773) (lf 1302559) (lf 1302559)) (lf 35737953558553) (lf 61029271330831)) (node (node (lf 43431850270727) (lf 2072781) (lf 43431850270727) (lf 43431850270727)) (node (lf 56628003266567) (lf 3457327) (lf 56628003266567) (lf 56628003266567)) (lf 139100906021021) (lf 14832836821)) (node (node (lf 46732801155093) (lf 7986667575) (lf 46732801155093) (lf 46732801155093)) (node (lf 129204361715851) (lf 3195219) (lf 129204361715851) (lf 129204361715851)) (lf 1153027620096901296) (lf 136904298930377))) (node (node (node (lf 11208351879) (lf 53332689936415) (lf 11208351879) (lf 11208351879)) (node (lf 50029859676187) (lf 141304224751809) (lf 50029859676187) (lf 50029859676187)) (node (lf 168229171806260) (lf 3441021) (lf 168229171806260) (lf 168229171806260)) (lf 58829979623499)) (node (node (lf 13624369291) (lf 15369543845) (lf 13624369291) (lf 13624369291)) (node (lf 87421577519247) (lf 3522841) (lf 87421577519247) (lf 87421577519247)) (lf 94300641436780481776877592) (lf 122609439662223)) (node (node (lf 113809185431691) (lf 16040943791) (lf 113809185431691) (lf 113809185431691)) (node (lf 1035927981128999046) (lf 3211577) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 35738356244527) (lf 6376054855)) (node (node (lf 117108525670533) (lf 66528306077785) (lf 117108525670533) (lf 117108525670533)) (node (lf 12684992683) (lf 3342685) (lf 12684992683) (lf 12684992683)) (lf 112713432342661) (lf 6376087579))) (node (node (node (lf 40134925950981) (lf 122609976598687) (lf 40134925950981) (lf 40134925950981)) (node (lf 120409073885339) (lf 3285391) (lf 120409073885339) (lf 120409073885339)) (node (lf 16443187381) (lf 1409068) (lf 16443187381) (lf 16443187381)) (lf 129206509461643)) (node (node (lf 24740957888517) (lf 1108016365720617126) (lf 24740957888517) (lf 24740957888517)) (node (lf 29140078370853) (lf 3490079) (lf 29140078370853) (lf 29140078370853)) (lf 136902151184537) (lf 15101206735)) (node (node (lf 7600842263877932630150) (lf 17248690353) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 10920940896786378440712) (lf 3260741) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 106115691405487) (lf 16577650839)) (node (node (lf 10256632915856673923078) (lf 1121531563521802424) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 61026049777679) (lf 3391845) (lf 61026049777679) (lf 61026049777679)) (lf 56630687948871) (lf 1810525))))) (node (node (node (node (node (lf 141837671120900) (lf 51133398229021) (lf 141837671120900) (lf 141837671120900)) (node (lf 100615985504407) (lf 8389615707) (lf 100615985504407) (lf 100615985504407)) (node (lf 11142328850567594852366) (lf 3359079) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 12027736550504451858438)) (node (node (lf 79791760605869319544422404) (lf 1004422578034032798) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 981886983818403978) (lf 3391749) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 16443154597) (lf 1687630) (lf 16443154597) (lf 16443154597)) (lf 1679437)) (node (node (lf 81000833945388945089052676) (lf 66527500738601) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 55528088969221) (lf 3309861) (lf 55528088969221) (lf 55528088969221)) (lf 9150418326558640242840) (lf 15101206733)) (node (node (lf 9346855575561) (lf 68727597867061) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318121808009) (lf 3260743) (lf 97318121808009) (lf 97318121808009)) (lf 105015911243935) (lf 53332287348761))) (node (node (node (lf 10000343173) (lf 123709890977949) (lf 10000343173) (lf 10000343173)) (node (lf 48929945329673) (lf 208915598835804) (lf 48929945329673) (lf 48929945329673)) (node (lf 8781505959783715651726) (lf 3228021) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 57730333745223)) (node (node (lf 110512261243017) (lf 141302345441489) (lf 110512261243017) (lf 110512261243017)) (node (lf 121508719730843) (lf 3522827) (lf 121508719730843) (lf 121508719730843)) (lf 12416639127) (lf 14832738501)) (node (node (lf 7526974222789667537028) (lf 1925291) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1026919682362613892) (lf 3309867) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 12819325083) (lf 1744981)) (node (node (lf 792713258540826760) (lf 1135043461982748884) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 32438747488267) (lf 3440973) (lf 32438747488267) (lf 32438747488267)) (lf 141300197744829) (lf 136904298930391))) (node (node (node (lf 2617368583) (lf 9298167940976811278492) (lf 2617368583) (lf 2617368583)) (node (lf 119309428007061) (lf 8255168575) (lf 119309428007061) (lf 119309428007061)) (node (lf 106114751766673) (lf 3539321) (lf 106114751766673) (lf 106114751766673)) (lf 119311039013001)) (node (node (lf 5033385995) (lf 7047258181) (lf 5033385995) (lf 5033385995)) (node (lf 52228882915343) (lf 3162391) (lf 52228882915343) (lf 52228882915343)) (lf 35737953542185) (lf 12322920488879339913230)) (node (node (lf 43432789794827) (lf 1135035764260307116) (lf 43432789794827) (lf 43432789794827)) (node (lf 10847144912193109417990) (lf 3227955) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 139101174472877) (lf 16443482325)) (node (node (lf 10182981046451145187332) (lf 136905775308983) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1417261) (lf 3391829) (lf 1417261) (lf 1417261)) (lf 55531042054213) (lf 8265118743802991411352))) (node (node (node (lf 13745036271623) (lf 6376054863) (lf 13745036271623) (lf 13745036271623)) (node (lf 50031738707979) (lf 17249018049) (lf 50031738707979) (lf 50031738707979)) (node (lf 1482805) (lf 3383707) (lf 1482805) (lf 1482805)) (lf 58829979607051)) (node (node (lf 24740152582155) (lf 7986864231) (lf 24740152582155) (lf 24740152582155)) (node (lf 122608365592731) (lf 3293467) (lf 122608365592731) (lf 122608365592731)) (lf 101717107875993) (lf 8781587041621250719886)) (node (node (lf 113810124972175) (lf 131407143362735) (lf 113810124972175) (lf 113810124972175)) (node (lf 57727112241189) (lf 3473723) (lf 57727112241189) (lf 57727112241189)) (lf 4362592311) (lf 7986667543)) (node (node (lf 1237015) (lf 13872496543863466033208) (lf 1237015) (lf 1237015)) (node (lf 12684992677) (lf 3440993) (lf 12684992677) (lf 12684992677)) (lf 1026937276964864197) (lf 14967087323)))) (node (node (node (node (lf 9262121092) (lf 53332555767837) (lf 9262121092) (lf 9262121092)) (node (lf 118209782161559) (lf 8255135803) (lf 118209782161559) (lf 118209782161559)) (node (lf 131403519221903) (lf 3539303) (lf 131403519221903) (lf 131403519221903)) (lf 113812943986823)) (node (node (lf 92919001325703) (lf 1585320401457348696) (lf 92919001325703) (lf 92919001325703)) (node (lf 51129237069845) (lf 3482023) (lf 51129237069845) (lf 51129237069845)) (lf 4228325431) (lf 51132458639373)) (node (node (lf 112709673787531) (lf 13282128667113555558440) (lf 112709673787531) (lf 112709673787531)) (node (lf 55528894275589) (lf 3260711) (lf 55528894275589) (lf 55528894275589)) (lf 4228341803) (lf 123709085524113)) (node (node (lf 149534722342924) (lf 68727329169461) (lf 149534722342924) (lf 149534722342924)) (node (lf 828759099802173604) (lf 3408201) (lf 828759099802173604) (lf 828759099802173604)) (lf 864796144299262110) (lf 53332287332425))) (node (node (node (lf 11074117765) (lf 123709890928845) (lf 11074117765) (lf 11074117765)) (node (lf 10330573011789929414664) (lf 17249050869) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106114751783085) (lf 3162487) (lf 106114751783085) (lf 106114751783085)) (lf 57729259970569)) (node (node (lf 7379454317793297612932) (lf 1153045214564942032) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 121508719730829) (lf 3244303) (lf 121508719730829) (lf 121508719730829)) (lf 16577454263) (lf 8117504253868195217548)) (node (node (lf 7527046286980976582788) (lf 15772246187) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 25841275035655) (lf 3440941) (lf 25841275035655) (lf 25841275035655)) (lf 16845856923) (lf 5973385237)) (node (node (lf 936845489248256136) (lf 2023543) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 10994736881380318601226) (lf 3359055) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 141300197728441) (lf 136903762043033))) (node (node (node (lf 4765048839) (lf 53332690034767) (lf 4765048839) (lf 4765048839)) (node (lf 972878684850667668) (lf 1720442135784570974) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953460905) (lf 3244411) (lf 12953460905) (lf 12953460905)) (lf 972888033719779464)) (node (node (lf 10403029131) (lf 6778560549) (lf 10403029131) (lf 10403029131)) (node (lf 52231030431759) (lf 3293463) (lf 52231030431759) (lf 52231030431759)) (lf 66524279119913) (lf 131405666967695)) (node (node (lf 43433863536647) (lf 61030076637231) (lf 43433863536647) (lf 43433863536647)) (node (lf 127005875314855) (lf 3391797) (lf 127005875314855) (lf 127005875314855)) (lf 139100905906333) (lf 16443416725)) (node (node (lf 86321931657349) (lf 135805122822326) (lf 86321931657349) (lf 86321931657349)) (node (lf 1351104630041640972) (lf 3539287) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 46734412128261) (lf 1794139))) (node (node (node (lf 40133852209159) (lf 105784551419033653416149022) (lf 40133852209159) (lf 40133852209159)) (node (lf 10404369013426366930954) (lf 3162371) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 3557072917) (lf 3506559) (lf 3557072917) (lf 3557072917)) (lf 120410416455883)) (node (node (lf 42334217674763) (lf 108203214782563847118569510) (lf 42334217674763) (lf 42334217674763)) (node (lf 122608365592719) (lf 3440925) (lf 122608365592719) (lf 122608365592719)) (lf 106115288703129) (lf 114912858317001)) (node (node (lf 113811198697611) (lf 1958065) (lf 113811198697611) (lf 113811198697611)) (node (lf 31338833158153) (lf 3408193) (lf 31338833158153) (lf 31338833158153)) (lf 34638576082975) (lf 16577667287)) (node (node (lf 30238247673863) (lf 136905775554745) (lf 30238247673863) (lf 30238247673863)) (node (lf 1433647) (lf 3539297) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 14967070923)))) (node (node (node (node (lf 2483101701) (lf 68725718556749) (lf 2483101701) (lf 2483101701)) (node (lf 963870386419851398) (lf 138555311341754) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015105904783) (lf 3391851) (lf 105015105904783) (lf 105015105904783)) (lf 127008023109831)) (node (node (lf 92918464454789) (lf 123710025212121) (lf 92918464454789) (lf 92918464454789)) (node (lf 1279072873654468620) (lf 3358983) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 4228309031) (lf 1495245658989871116)) (node (node (lf 95117487743109) (lf 7449960491) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119098552453) (lf 3408169) (lf 95119098552453) (lf 95119098552453)) (lf 8254873643) (lf 712789)) (node (node (lf 97316511015053) (lf 139104933028069) (lf 97316511015053) (lf 97316511015053)) (node (lf 828759099802157192) (lf 3539273) (lf 828759099802157192) (lf 828759099802157192)) (lf 175926223028280) (lf 48933972287513))) (node (node (node (lf 13221798021) (lf 123709890863261) (lf 13221798021) (lf 13221798021)) (node (lf 84122774184073) (lf 16980549821) (lf 84122774184073) (lf 84122774184073)) (node (lf 97318524493969) (lf 3309943) (lf 97318524493969) (lf 97318524493969)) (lf 99135754527523827993837576)) (node (node (lf 1006739467) (lf 876645) (lf 1006739467) (lf 1006739467)) (node (lf 990895282651873420) (lf 3457297) (lf 990895282651873420) (lf 990895282651873420)) (lf 9076653869361651826838) (lf 52232104534031)) (node (node (lf 43431850270731) (lf 2072805) (lf 43431850270731) (lf 43431850270731)) (node (lf 56627600613383) (lf 3359023) (lf 56627600613383) (lf 56627600613383)) (lf 139101174472891) (lf 5704818709)) (node (node (lf 29139004497941) (lf 66528440279127) (lf 29139004497941) (lf 29139004497941)) (node (lf 102815948431499) (lf 3490127) (lf 102815948431499) (lf 102815948431499)) (lf 1153027620231151800) (lf 136903762026697))) (node (node (node (lf 11208302727) (lf 6510338135) (lf 11208302727) (lf 11208302727)) (node (lf 1269787) (lf 1720439936224313406) (lf 1269787) (lf 1269787)) (node (lf 450613) (lf 3375485) (lf 450613) (lf 450613)) (lf 50033081294923)) (node (node (lf 11476787339) (lf 1876133) (lf 11476787339) (lf 11476787339)) (node (lf 10551960982613777399822) (lf 3424537) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 66524816023577) (lf 122609439694991)) (node (node (lf 81605370723245044522893318) (lf 7449731119) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 819750800968704134) (lf 3473719) (lf 819750800968704134) (lf 819750800968704134)) (lf 9298010295745849426076) (lf 5973401671)) (node (node (lf 117108257235077) (lf 66528440393785) (lf 117108257235077) (lf 117108257235077)) (node (lf 103915728511147) (lf 3490139) (lf 103915728511147) (lf 103915728511147)) (lf 11953940565911115702276) (lf 6241869851))) (node (node (node (lf 40133315338245) (lf 123710025162911) (lf 40133315338245) (lf 40133315338245)) (node (lf 120407194837147) (lf 3227907) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685090997) (lf 1277980) (lf 12685090997) (lf 12685090997)) (lf 129206375243915)) (node (node (lf 24740957921293) (lf 16577781959) (lf 24740957921293) (lf 24740957921293)) (node (lf 999903581552459918) (lf 3359007) (lf 999903581552459918) (lf 999903581552459918)) (lf 136901614280857) (lf 123709085573321)) (node (node (lf 113811198828687) (lf 2105553) (lf 113811198828687) (lf 113811198828687)) (node (lf 10920940896786378440740) (lf 3522881) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 4228309039) (lf 14967038103)) (node (node (lf 47830836371463) (lf 1153058410315284696) (lf 47830836371463) (lf 47830836371463)) (node (lf 61026049810447) (lf 3260771) (lf 61026049810447) (lf 61026049810447)) (lf 56630687899719) (lf 14698504347)))) (node (node (node (node (lf 4630683653) (lf 105180088500219139439820828) (lf 4630683653) (lf 4630683653)) (node (lf 48929945346069) (lf 1711436586065756252) (lf 48929945346069) (lf 48929945346069)) (node (lf 131404458745999) (lf 3260783) (lf 131404458745999) (lf 131404458745999)) (lf 1035945575462789254)) (node (node (lf 110512261111941) (lf 141302345490649) (lf 110512261111941) (lf 110512261111941)) (node (lf 103914386186389) (lf 3522823) (lf 103914386186389) (lf 103914386186389)) (lf 7986405399) (lf 112713566560397)) (node (node (lf 112711552868493) (lf 13355992209000575352874) (lf 112711552868493) (lf 112711552868493)) (node (lf 125905424130181) (lf 3522857) (lf 125905424130181) (lf 125905424130181)) (lf 12685107371) (lf 1761493)) (node (node (lf 114910844559503) (lf 136905641205941) (lf 114910844559503) (lf 114910844559503)) (node (lf 58827026571307) (lf 3293515) (lf 58827026571307) (lf 58827026571307)) (lf 175926223028280) (lf 66526963769369))) (node (node (node (lf 1543577607) (lf 139103053652125) (lf 1543577607) (lf 1543577607)) (node (lf 119307280507017) (lf 8255365231) (lf 119307280507017) (lf 119307280507017)) (node (lf 11879702673) (lf 3424633) (lf 11879702673) (lf 11879702673)) (lf 110514274869385)) (node (node (lf 1812062219) (lf 1925351) (lf 1812062219) (lf 1812062219)) (node (lf 17044242358287) (lf 3227925) (lf 17044242358287) (lf 17044242358287)) (lf 66524816023607) (lf 12322920488879339946054)) (node (node (lf 25840603766799) (lf 2072749) (lf 25840603766799) (lf 25840603766799)) (node (lf 56628540137479) (lf 3506479) (lf 56628540137479) (lf 56628540137479)) (lf 106115557138605) (lf 14564368581)) (node (node (lf 29139004465157) (lf 65427854778423) (lf 29139004465157) (lf 29139004465157)) (node (lf 1053944579064430763) (lf 3227987) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1613893) (lf 123709622395033))) (node (node (node (lf 13355835527) (lf 6510338079) (lf 13355835527) (lf 13355835527)) (node (lf 50029725442059) (lf 17249050849) (lf 50029725442059) (lf 50029725442059)) (node (lf 1499317) (lf 3473789) (lf 1499317) (lf 1499317)) (lf 50032947060747)) (node (node (lf 13624500363) (lf 1892455) (lf 13624500363) (lf 13624500363)) (node (lf 105014032031895) (lf 3162395) (lf 105014032031895) (lf 105014032031895)) (lf 94300641405253634983526424) (lf 131405532684431)) (node (node (lf 87420906365063) (lf 16040911055) (lf 87420906365063) (lf 87420906365063)) (node (lf 1035927981531652230) (lf 3309881) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 35738356244511) (lf 7986733143)) (node (node (lf 117110136348821) (lf 66528306077753) (lf 117110136348821) (lf 117110136348821)) (node (lf 11611234445) (lf 3211615) (lf 11611234445) (lf 11611234445)) (lf 125908377215173) (lf 8255135819))) (node (node (node (lf 22541666230281) (lf 1008928926708973774) (lf 22541666230281) (lf 22541666230281)) (node (lf 102815008776331) (lf 3293443) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685058213) (lf 1425454) (lf 12685058213) (lf 12685058213)) (lf 1053962173398221003)) (node (node (lf 42333143932933) (lf 66527500755017) (lf 42333143932933) (lf 42333143932933)) (node (lf 24741763391493) (lf 3522847) (lf 24741763391493) (lf 24741763391493)) (lf 136901614182553) (lf 123709085573265)) (node (node (lf 7600842271574581174410) (lf 140753461969072) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 10920940896786378424328) (lf 3293509) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 106115691405471) (lf 9076798002144061472918)) (node (node (lf 10256777044239291973655) (lf 1153058410315055288) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 61027123585039) (lf 3424613) (lf 61027123585039) (lf 61027123585039)) (lf 47834057990151) (lf 53332555817037))))))
set_option maxRecDepth 524288 in
private def p650785 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x154428684b9191a320415987fd0172006c6988565059234ec5448c59144a289c3f184731b4709bc6a4c45d1a8f2b8c61a8b469a772f944484d318b3634ec5b78a8918b228946988a26820f06cc071828d18ee095c1588d1b191a31cc15980b9003635740838d490d0e08646a38d938e3e1c8c4204d2f990206cc071828d18ee095c1588d1b191a0acc3fe80b90036368c697871f0e4621043438107155229c456f8b431aba364c288856504de11743f1846b08e636bc5114db5990602646864d938172006c1468c770366038c6da4d5d955629e455f8aa914e22b7c134826b08b21c640e64d2f851a31dc0d980e304ae0ac46448d1b191a31cc15987fd0172006c6c982191a8e36dc2888565059234bc39287cf04de2b8c53c8b47177e117423981bd144e1c7462c87871ab934be3fe872711222f945448c59144a289c3f184731a5d36de0d98c771b6b095c15987fd0562346c6468db39a7636826d5c5191449351e63b8dad18fa346c64687fd04ae31e46d587e70e4a1c9c6a3851104d22b7c5388abd039a11ac2398db1944e36be62c8a8916de16826d6c54b0a7211926d5c2f505ee057c10a4d478ffa34ec6a34d93991206cc071828d18ee095c1588d1b191a0acc3fe80b9003631d46b28d49057a36943c0873d0e4a1f3c6c98511059209bc4478adf17ca29c45448abd18b236a60e28da788e6289a6c9cd931a7711ac239859b1a76289a6d2c24f04aa015410b4da3803602e414681b301c631dc12b82b30ffa0ac46408d1b191a156c28e846508ce36862ce8b6f151231645128a270a3234c63f18d309b3f223c6cecbeb15222dd42ce4d9b8b3636665ba8a9117d622526cbc59b111e2dd46cacbed17d5364e0e28abd14e22b7c13785191b1228926c8cc2316e5363e1198d8d96e2362e6208ad69b1331645448d8796de16726a3cc890ffa31dc0d98727107607346428abd14e22b7c6a3826904d614643ee8a2518b22a245b78be50b3608a44474d859916360e6878d7a9b030df46bfca95163d35f654a8c629af7271c4ff4d7989c6083c6b54d7798ee209c41987250ea6152464685410a6a119424687fd036612b425185a50b4e35ac63a8d6d1ade35d65128a551ae7315c6b8cc6718c935be4a4871312fd35b650487e304de2b8c53c8b47177e11740de871c9ad71ea41274d698146320a6b3cc5b18b135965548aab14e229e456f8abf038a071c22c8d638e3209ba6b0c82710661c94108887705e934b669682689abf02646414cc1998231626aeca8917ca222a6adc84d10b60bdc6acc167190d355e2c1820709c60bd41278d558fce1cf46a9c76b0e49353e1038d4f0112057c126876b05e5353e1038d4f0ed60bd417984a302b2092c6a8c095001d353e103824f049a128c04a82f102b2003a6a6c4b909aa34d41254d4b938e13ac3d789fa9a9331cc63c8a1b0b2a06cc071828d18ee095c15882b30ffa02e400d8107020a1a1c1e38d4714e22af40e281c708ce11ac23987270aa2289c420851d18b21f9c54482f716de059463f856b0b31351e1e3868718ea322450d85950ffa2b7c617826904d6116c28685190a221c6c3e787dd0aa22894420847718ae316439e825515322a240518c6517ca320c445879b1a8b294c52a88e71381350e5448d4198b2289a69fc55b05e934f62b58c7e9a77316462d8b6e9a732dbc2cc4d378946119269ac0a118f534ce5128a271412281c2398d318e7234be1378d2d839a34ae56f8c49157934a62ad856d18f2059417c4d279a1e27fa280c46108c61402692c5b90b7a15fc2c184f108c9348e69188b1115e20946874d2390e621dc6878d1d1165348645888af0fda343a68fc3ed18f9087e10d821f0c75347641888250e49250e4a18c7c9a37153429e84649a33079c0d9821b1a2f092c63a4d15932e27e2687c7a71a1d344e0da81b9199534462e285c11997001c665871c9a1f1ecc3924d0d82c2056c0074d0b826205a416b886d190d342667a864d0e7e17b2683c06500fe020463d8c83088a25fc49a893b128233d446088f311ea19341c8873f006e17b2682c93712622302681c01707a934064c189ec99ff2bc467ecc23166133ee32986510bb617744608615001d33de51389ed19ee316267cc2931032201c38e4cf798b630f267ac9210ca6194446a8cf391e62302678c88d19df1a6c676cbe519d7316c5d24ce982d206aa673c301079d339600980eb000d338e5798ce197da318266fc701111a21746434cdd9412289249ecc8d127a321266dc39907a133665fc88b899af0e6c2034cd598923092669c8230e493346663897e999f23341ea4ccd800e2a0453f4ccb978233266108a7a998f24841cb839511ae23d44604cc589c213b42324cc399762252660cc5b17c932fe4ae8c7e997b0a5465dcbe51973316c5764cb795ee32d66338be299670e6c1e64cb1940227fc4cd89c508c932be27a84e908c9184e32886530bb2176c39286110bba184c460800f0cee0382656c7a50f621c92655c939190932a640a8894994f1c1437c8c850cb6321a652c5610b35328e3de87c1190631d4042823499431d3c24489aa993f0d3c18a8464993b31ec1a68c7e99371bbc2ee86e30ce6003a64cc84f10aa1c7264bc4b909aa0e4e1c98c7a992b182c2ef8724992703643424c918dc61bac06c8682991f18ec31880430c11) (ReplayFast.packedGroup 6 0x376c1378e0b977e382661a8ae29c0f12e426b84d3191631ec52c80a508a23342702c7e31449380e6f288909beb1c446414dcf927e31f26decb4308b9358e2888d4988ba2d0c5a38a7114f22af45718d63039934f644a82119982289a084cc89020e08440844aa988e61ce40e68abd14e22d0c5dd845d04ca1c72108c01b01720a340d980e318ee095c15982b11b9e084463c87fd1a7a3232108c28d18ee06cc071825705660ac42a28c7d01f6321441d882b0e4a14d42a084651b9e32343fe80b90036160c10882f5109a2aa257ecac1058f332400342298f5619220e3ca9115f9042664481b301c60a3463b82570566041c6408109038e1ff411442c584660b042cd4229845222545f58a9116ea16842ce8225058a3522114c229044e16846a48b75058e36f20e3c109191232041468c770366038c12b82b30ffa02e400d8df5190a20ec41587251b861d4c5ba8a9117d6071a700c56503ea0b620e3c89511221cbc42981c71bff1c7455e8c49177537d60848c8919020a3463b81b301c6095c15982b1020e1ff405c801b01f631f46fa8dac9bfb25844ae8dfb927623026facc750366370c5ba8a9117d622544488781058e37d46fcc24d094e09526e1cdc30b42167438c826508d6123c0e3845d157a37de6248b429beb01946a44df3869237c61f3838e9bdf25844ae88c09b8716842ce846b0a22370a6f4cc4915bd36ae0538c7a9a93064455b8a8f16e62fa42ce82c9112104266448c81051a31dc0d980e304ae0acc15881071b9e3234084801b01721ff46d58d9904d316842ce84bd099214446a482689b571e4c11485a116de2a2462c8dab08b211cc1348a2315c61f8c53c8bbf1bb536ae0e68abd14e22b7c6d582689bb71e1c3c9871c955736442ce4109955604226e7c54f107e31f407d8c849abb22540e2cbeb15222dd42d04109803602e41468d5d18f2320408381b301c631dc12b82b105661ff46448c751bd2071425c84771bb63214084882b078e1c942a885a10412373a6edc68701f6210463e87e71b5a081c6ed41c59912041c6f48c75051a31e40d980e318ee095c15981c5190a20ac3928209049e092c3b5806505ea0bcc2ad81311bdb16746f5cd910321071664481071bd231d463c81b301c60a3463b825705661ff415880b900361a1c07d884118fa1c8c3e787e71b5a09ac1038adf15c6093c12582f514e229e43c087c500ca162455e8a77112a029c63f81c5000e2f9c63d846b08de2a341978b1906e937a663a8c790366038c1468c7704ae0ac415987fd0172006c393873d1076071c6428abd01f629c463e8adf1b5a09a413582070a221f741278de7912212e46f2cbef1bc736fc2cd4de18fc611cc5114ddf8efa1dd417a4ddd93f21dbc5004ddb89460bd26ecc8951baf06446eacbe91ba7308c55b4dd18322372e2d08d919b222ada555c01b01720a346ae8c791902041c0d980e318ee095c15882b30ffa322463a8aab1b963214084882b078e1c9410487af049e12e423b85a10aa2373e5ba851d15220bd45f58dcd909a22426e5c0e305660ac455587fd19121a1c07d884118fa1f9c6d684eb040e0bd4127855b0f0237266ce88949b7f2a545bb4aab8e7a20ec64280fb18fa36b42758207049d041e14680e3020e02e400d8dbf1555371e56c8dc598462c6a6e1c26f1a56071251cc85f147137064ff8c8a9b7f31dc0d982570562152464682b30ffa322469ec85f155133865388bbb0e392aae071828d020e31cc05c801b155530be5128a270a32261c22e4aab836631dc12b82b10a92323415985350a82119463c85830ffa322412b8d5b155334cc51cccc1112128ce5f58ce11449041e63981b301c60a3463b825705620acc3fe8c890172006c640810708be118c2468aa9191a20f4519882d14721c94555856d036631dc12b82b30ffa32045558c2f1a7a12e4254859b16ea2a445f588950f021e7c6b4c9f7191534f669e8b7515222fac44a87810f3e352e5008c8a9a7b166c26b8c8b138e27e2617c753036631d41078d4b191635342cd8b7515222fac61781c7157a29c45dd871d10a6223c3c0879b1ad20932617c72f15c3217c4474aab84ae31e41088aab0ab60bc40b28d3c955706cc12b8c791a9e31d43a9848d185e2b7c5708ae314e229d453c8abd18622d1c5df8aab08ba11ac0de859b0e3a2dd43ee8dbd95222fac4484aab8366095c6a78c7504221d4c22c8519039a1e4c55582f505e2213443e8165111e321c63f8be312ae356654c8c6514a92aae555884d10b635641794c2f8366095c63c8d4f18ea08443a9826904d6116428a85190e321f740e68abd14e230bc55582f505e221f40988165190e31fc4ab8891080e36ee5f18daf98ce2cda555c48d0b1231fc2ce8b6d16ea2a645488c6517d6294c52a888f12a61e7c4e04aa9990206cc071828d18ee095c15882b30ffa02e400d8a1b0aa20f1c0828aa9155635946ae8a7114f22b7c5a18abf1b5d35f66be859a9b1336245114db982ba36de04b800e9b5f36bc28882c904de117444887e308e62fac6708a229b5f36bc22e81cd0a321e4c39c8a23198222526d7c45908d609bc2cd88531a772ddc4488d2f952a2fba083cc810366038c1468c7704ae0ac46448d1b1b5a34bc23b85510a3a34ec0834d7d96ee35f45114d3b8366038c1468c7704ae0ac468d8dad08ee)) (q (ReplayFast.packedGroup 6 0x1eec4cc8a009d2f308c5da4e9582ce06a2749c99315862f846154e9182ca069a747cbe71d1b31045c84e7f83962af45388e7e8fb71f6c5124e8b8a4209cc13b8d5104aa092c1028209040e003c39284650e7e11fc01c4e89885a10a421383490762119272dc0071cb62dea743c06b1d0b04f40c846f38de6321a741c85b14ad3a0631d86390e6e17d457e4e7f977628943ed871c9bef137c22e8df716b539f603281909cf701ac31c8049032125164a28c7c9cf335c45b64e77832239d66ea88909b0b36146424afd95fa072a739ce5b157939c66d48ab09cdf144c5124e6d80521d1c2454e6b88ba2a145a64e698ad61672733cbeb15222dd47214e658ed61ddc128484b8e5e1e1472f484790961c844234e638a1a1192730c7831cbf37fc0e54e5d98ce2eba72dcc4914dd370e6e1859c9cb3319c5b64e4b90be15b472588909a6712d44ff45599a6602240d845558ab211842aa4e57876a31fa72ac9271181394e6248bf09ca326045134e4f8e72289a726c6e5190d392e65b82d49aa302246a84d779aee36926b0cd6118e9392619584089b73057c0074db7811636da6daca571b4335c45f14d79873203826bbc73d0e4935863d78209049d35262fc86389a6706b40d881591aa134b625c828d8e7a1d1c5004269803606cc071825701720a3463b810904d20acc1588827106e20cc2a28e1f0e4a321463e848d0ea603ec6398d2d18f22aa46998a6b036631dc12b82b3104e20e41588e1f10661c946a48c8b1a5a31e46bc8c75191a1ff45138c5718b22a645448c6515aa114c38981ad036201946b082c10af608cc63f87a11b6935860d98c7704ae0acc41388390562387c41987251a92322c64687531af231d42468d6d1a5a31e46b08c8710da35bc52a4d6190ea38546b78233058629526a4cd0f09ca35ea699c25718ee06cc1588e1f091a11ac6a4851114d612e412b8c7703660acc1588e1f1a5a31e441988270e4a35e463a8d831916136463d844d0b7635dc4368c870dfe06c40d6808b1b7134b62c18d60946328c464642698366095c1468c770212320408282691a66322c724801b01c60acc15887fd104e20e441b8833191a321439280fb0ea631f46d6848d1b420a3463b81b301c6095c158810502120acc41b8c8501f631f46d68839191a09a43fe8c811a66322c72480b9003631e46b0855b0b362dbc5448c591a59392607184b909ae31d415982b1104e20dc41988a3190a1c9412780fb041e358e6d68c7c9a670414640810904d2296c646828d18ee02e412b801b0366038c15982b10ffa20dc64280fb18fa34cc6d68c59091a2a245b785a10b3a11ac6b14939926624e2723c191080e36bc5584e4598fe37f66fe897e9c8324d44604e0f8e661f5c707871c95b731145f68ada9b6707b42cd8b6d16e22a645468af715ae0b646d8c755046536265f08ae69b0b250463e4d7d950a30b26a7c141032109a66a78c7904d204146408109051a31dc05c8257003606cc07182b305621ff44138839106e20cc3928c8d190a1d4c07d8c7d1b5a12345548d7d097236126a7c105190204241468c770172095c00d81b301c60acc15887fd107220dc6468c8501f631f46d68d610ab636ca698c70d190509a60828c8102120a3463b80b904ae006c0d980e318ea0acc15887fd104e20e441b88330e4a3234642875301f631f46d6820f1ad612e42518d6118f215b46984105990204241468c770172095c00d81b301c60acc3fe8827107220cc3928c8d0ea604146a782690ada36c425e8aa91ada36226d8c28d18ee04240d980e304ae0acc41988270e4a1d4c41c8c8d0ffa02e400d8d309b432aa46d84269851a31dc08481b301c6095c1598839191a1ff405c801b1a5a31645448b6f04d134b65138a2508e61ce428c8d2c9a9f06cc071828d18ee095c0848c730566226c41988270e4a20e464682b10ffa31d46a78c79003602e41468da09a9f353c1048d6b05ea11dc28e8464820b0a3463b81090366038c12b82b3107232343fe8c810172006c0828d3318b22a245b78e411c8715b42ce4d8589ae3612720c28d017209a270ac7810f4222c43878c829a6f11dc28e8d369a63166c5b78a8918b238546984dc396da36a66338af69acb04c40a881ad087e31fa082c28d18ee04240d980e304ae31cc1598839191a20cc413872505621ff464080b9003631d46b287a9020a0f1c72088b11c8631e46d0cdc316de2a2462c8a2708e636a46d04e43841209340ce82f29c83323464081b310ee1ddc63c8d6b0ada12e423b8d310a1a154271fca99156138f661889c09c1709bc705871c9c7731ec1a48c7e9c7322345f18be715322a3457b8ad71c3538de21e844f18fe31ec19783749bf724d46fd4e35865e1002719ca77000d38c60c88e2f9b22165a716ca8f1c572adc0c84e298c7618cc47186089c2b116c70a4e27800e09bc712ce0914ed388e53b803b000d38864ad895f1181375e6eb88929c3f14d42a084649c3b2a145744e1b83d60b6424782329c332b8c1374e17986a2efa6f0c1f1046536a628885651bc229c455e8da89bc32b7c5a1826f1bc2117270ac5191552288a709caf705b138465d78c671719383e3eb873317762efc5388a79157a2b8c70747118f3a1e7c6418c8b0e22029452c8caf19a124e649c88c09afb15b46b68d7c9c1f09bc22c81cc9c1b) (ReplayFast.packedGroup 6 0xaec29c828883bf1c8438f800b0222077c69987131ea60acc6dc815d0e863e4a699c11103be3e24006800b00ca31cc0558f971a653e8616c82d703d2389a712ce25000d3e7e61a8a7693ab27545294f9d83d607a46644f9b89ae166c6d98b6d16de2dcc54c8a89151e2ebc62c8ab70d82062c796868d1f33260c5134f978e1a1c846568f8918ea1c7c15988b311561d345358a650c92320464586dd09ae321c443816b1f1f3df463f4f8983a60aca699c111001600340558d3303be0f7415b4d338e1a1c8465681df02220384699874d056534ce4a08649126a24ec33f860d1181077e08882791a6636b423281df057534ce08880dd128203547a980db001a002c4ff87211f123e54656870d1a663e3c7c880a90ea211141c4829f07d93e56006800b0156139c0564f8992823e227c9c88711553e2608880d51ea6037406d800d001627fc3908f89195a1c346998f8f015211147c887510c920a7c30683ed063239027c8c5df0c7e38843734f8f8e1a1c8465680dd01aa27fc0e988b30ea218fc4b586e69f13003400589ff015602b43da81d3049e11143a884b10bd20c641c74f538e26112c0d64d3384e627fc390871f110e3d4c3a88d3311553d4e006800b03a622ac3868713015534ce005870d162724ec2f449ff8e821d3c58989ff057636b47a984eb14ca34cc1274f059296254445c4df194fa3c124ffcb130e9e1d047c48a65057636b429c89ff116533ce4bf893519e527fe532870d0e2602cc2228caf13fe12cc6f84f8d9ce20b5a7c5c0590c9102ce059800901613e26589874f05763d4e2418f529f0f080c7c2c71d15923e0e6268bbc9f033cb43628f4312963aca74ec8b91d3a001a73cc59b1cf23d927bfc84d11553df60a18f7b8ad638c27bcc8051eef281c5114f7590c2219c38e4f73828221b47b04f7194d6320426b8f6f8ad63d6a7aac7a1120a18ea79ac8db090e299452f89a896273cd40128111001e016408d87410e962c4c7aa4f6d890e0c9a589cb13004a0444007805707d23dae222838e96270094088800f00b2015c23e8741127624d47a988c114ca27bc47e896d11652a165428b129ed311741018f67968a31345644f6594aa295c5028a071ec726cc4d88eb29ec3062c5588a99175e1b1c36285f31ebf17c47964f5d876210827adce2f03253d662228a6b0a8a16e4662852705693d56059870d0c913cd60128111001e014c02a811b18e6038c3a7874100ca3cf47aa8dad0546128c27582f11e6a322a7aac4b91eaa29ac7a08c809eaf15a416b4f558e8222b445986fd0e9e0ad423e8f550e421c7c13a88869eab11942758f53927e24ec4d44f518d7e17cc45c8f4f940a247a7a6c6391e973ab46214f4998ce30ea7a3c6c51e8b063471f8bae9e87281c40287e49e83372c0c94f3f868e11745858c4d16893cd607189d108fa1d1c3a787410e421c7c79a88b314be234c4d44f3d849e095402a8f3b804a003a79cc4b909aa135c63d8c7504aa3cde047809b001d3cd663c87130dfa31cc643888710da05044568a6b14ca3204645856d031e2ac455b8a99151e2bdc5b982d90b3e079c25c84d71e67093c63a4f3187be1092797c87911553cb632b86591d671c7445c8eb317813cae53289f69e5316fc3448f279ca21d42792cd4f0ada38ba791c713116134b63928d2d1c613c8647688e50c713c7e196857708113c7640b869a9e370e6c2b884069e330e742034f1795122e9434b4f158b7216ec23b8d0f1e061e9c43984650a420bd417b805b04293c4e0f7832f0982128266ac5330a7e1192563c99519aa2b1a788c6570cb6344434d4f0f8d3633ac5594f0d9e16150c29b8465198a3bc2785c5bd0b7215fc6624f0997ee265453e8c289e0f2ac455a8a99151a2ebc58c8b9106fe18e431d83010be617d42f88d110e3a196c09b8bc10d8a29f44a58f0597ee22e2779c43d089e112463f8c7b18fa050c4ab890b01f606345588ab515322a345d78b910d8e1b14779863a9e07160c27285ba9e032fd445c4eff991628044fb84e5139e22ec45f88f112fe11244a34efd8ca619244fb805911ee188277dc879190d3be62f886c69def13bc2324ef58afe09d417a4ef38bea17c432b865b1a213bc62c185ba9ddf17bc776c32b11f93bae029817c9dd3093c01381d303b202b400680531dc93b9e29b857f0b6d3b9614384650b060bc2771c1ad036205646db4ee190be3b7e2b682d69dbb027c049800f127205b4339895f0c1a1b9a76dc091013a003a76cca8115853b5e3048007170631345394ed5928232125a6cb4d1da71c745428bc49da329f4767cb4908b93b36003815714e631345564ec98bae07347648b7c957f30d455f4ecb9ce20642764ca7d15813b1e09e85f5032218cc762ce8d15693b0e0a181909993332422e4ce9886e33a2760cdff039939ce0038e73039936e60ac8db89d7f2a5457f4a83800e2a145414ebd8c6618e446385d69d7729d45c14eb98b12119275bc45d1d6b22e45a48eb398422fda758c97f127e24dc68288f511e20e3c4fc899b0651396672c8b369afb35f44c94eaf8bae18ea756ca8f1725307e53e8c1e9d570ecc2134e53932622e47298c249993001c6648b489d53109c63f4ea7926a0d344604ea5896a0852751c27305653a860508e9f886e3a4237ac6f51d293a7653f8be117f13a6e3c088929d33))) (q (q (ReplayFast.packedGroup 6 0x2e945768fe31fb206cc11b8fe504ae0a4251eca3d19193f6663980f91fb13f9663d824f0e9e009c50080ad1916014c26a82f10ab6167a7f1cc811dd312e42d04ee583be1ed439084491fc20bbc176857f1dca13bc7744fe18b7216ec2718cd49fbf1c7c3908fdd857a221a7edcb4b17c22f0a7ecc93f191a207434b8f290d353f5e029817a9fab13542d04fd38be21d6c31c4fd181f23d6a7e6c0f903253f2647986489f7f034c0074f89885231fa72cca6f000d37ee72c84069a67002c00680ae93ff36440c4495d8c1a37ea0efc00b001a02b2058c0b11ea625740ef86fd1f523dec45941df81623d4c6398d3313fe25740ef8025001e015c02a872100ca321c7e48fbf053a0a8c3a887b51ef631d42228f891f9a31e4144852b0a4e10842dc8c7f1f8232027e6c4450546038c7a98c7300ca3c2c6408fcd05f222747ad856b1c893f362228f0b1902038c032855b1eb53efe7e480b11ea631cc69989ff12ba077c012800f00aa038c39080651f9a0bc42ad8fbf055215143a88c810f6a3dec63a8f891eb53efe0ef8d33004a003c02a80b105e2156c7a98c731f7e27fc4ae80e30e42019415a81d318ea02cc2228f891e163d6c6404fcf98fe3ae62c38eb89f9b2574390871f18f23f343a1888711593f360588f5318e6321c0a08fc91a6627fc4ae80e30e4201943a887b51ef631d47c4818b156e2a3c5b982b50a8a3f2e640856d0b353f267df8d33024a00945894fc78b7232027e2c4eb09ee11927dfc95d0e423eee656870d116525760ef8d33004a003c09289ff12ba1ed40e9809116261d427c7c18d1eb32a5455d495d94d632040ef8d33004a003c02c805700aa049407180b11ea631cc4ff872100ca31d47d68f590e1a2574643892910f231e42b6859f16e62a3c55b8189027e31fc2198963076b109437383b50d0525763908cad1ea631cc5358c811f5a299464580e31e4a3dc47ad8c7918fe156c178843308520a744ae89610ea2177c4604f5981623d4c63a81df1a660094007805700ca02cc7a98c7301c629946458f7118fe0f7c6d6c44512d61092699cd3312ee36b26f9c58918fd36b669987070e1a27fc6d68c750f6a074c3a8802b162536b6699870d01623d4c10c80b3088a36b464085450b723d6415b8527198936b639089ff01623d4c699870d043202cc7c484450e3e1bf47de81df00ca37cc1c283891f1e36b41f68935127625b41d888c11f7632bc7df4dad80ca02c4699870d04323d4c0598f8f1b5a152c251896d1d113f0e5c686329f1f1bf46438f531d873e3c6394df38e4227fc0588f531a661c3410c80b318e63e2422286fd190e01947618dad1efa37cc63f4ec39a661c34641872113fe02c47a9821901663eac64587a118e63e2437e8c8703be3b0a7e0c5691c5e353a761c44500ca0aec0d981dd046a003c56b8057151a0e3c55a896d07b610947618c7e9f57343c5004f89888a12e47ac8c811f5e135c6878c8a9eb315142de4d3381623d4c63980651f1211147d58d331f723d6449a893b0972230447a88b3071e1d0c1f382ba9eb3321c2228dfd18fe050c45987431ba232042a28f590b793ee6222897e9a67077c7c48f3718ea3ed46418fad1a653ed604f8093001d34ce0588f5318e629ac640821912d629947d58c871f12077c4ff871f00ca188c7da8fb91f7a3f0449a893b00ae2304007834f0056009c10a8d329f8311141c7893512763eec4608fbf939a23f27dec0590c393eee22f846309463a241e24fb9888a019449a893b11820fb46d68f7d069e3ede2128c7e9f6b077c7c48fab12d625046428c87088a02c44ff806500520e04007805514ca322c3d08f5318e6188c5358c810d0e2c4c69981b31f6208d463f8ad708522a342ad8b710b3534ce3908751113e34cc15d82f91b5a16247c74fb18ad63e8a7d5cf890162077c3908fab1f523ec47d9c96b1f4b1ba44a08fa49f6321e46994faf89723eba7d5cf890162077c39080650366074c3a181dd18ea003c4a080590126320c4948fab1f5a22ca7d7c4d71a953eb65358a651902135c6454fab90f231e47d48a6b14ca3204645856d1f4524a637286eb12521a0a7d4c4451f4f25fc49d8e209f471e8411a8f919b1a167a7c4c0b11ea6077c7bd8f8903a607743a680b31f16003a7c4c0b11ea63dec0ef89ff00ca1d44015800f00aa015c7c480911f223e8a215c42b18fd3e8e6438c751ea631cc38f8fa3116629ac5328c811916135c6e84f918bb2077c05887211f223e9649a86829f473d4c6398141028631e463f84331bfa0acc15d88ab14d629946d6854b05ce142c21484b712c2272a7c4c1df13fe02c47a98f7b0ea200ac007805700aa1c9c39080b30576093c69988b3115636b42a785450972128c2758f2f109a32346408c8b190e3e2463f84331f493e262b589571cf2230c4a085e89ef71c8465687b501653d4e08d8f528163077c4ff87210262014c007802b004a009c3a887811a1e32b43da8c8b190631d47c482b305760b8c16e82e51b5a152c2a28c8109ae02c404b816502ce31ec2858c7f190e242c2b589570b322db45b88a99151a2cdc61f840913d60d2619589af096d02c6029813100ca31cc0588fa3115e0d247bd8c7e869311141a48fa592d60f742114fa3888a1bf40be834907ba3e5e4b684229f13077c029800f004e1c840128d338566) (ReplayFast.packedGroup 6 0x29ac6408c7301f220747d6859b16de2a24576829b036631645d28721195a1bf45328c8b0e4e22ac426901b126a24ec51388c1130218343a886e70b7e195434c501b929238844618e78a02b38941384eab8ab615b42b58c7918fe05b44b18eaa9ee302c463b83fb14d632040538c871fee31cc07c8fad04321bf45328c8b0e4201943118f9b1ee231fc4b1901b0b3615b463c81772029406e0588c7707f6029c64380651fee31cc07c8a6519163dc463f89630432188c7cd87a114be323440e8fad0dfa1c845b78b7116e62a245468a8f15da2b5c55b82970466062c09882bf18f2405643c8fa49fef1bf42228db70bd304341a6c15d0359029e1fd80a718ea3eb40588c7714be32344a08c85103a29ac6408a6519161c9c03285e919061e847538c7f12760d32753c9570ad6166c5b88a8d1722400424bc59b16de2a2462c8a25144e260c73c8867201d0d362228def069a31cc6db815b07663a9c212434d9bde0fec5328c8b014e31d42f48c830f421c7c3588fbd1f5a02c463b8a5f191a2504642881d088a29ac6408065030a03e41a680ab00ae014c24b8428869b17a46f783fb14ca1c7c3588fbd088a00a449a88c1069a23f41c784a91399125e6f7855b0b362dbc5b88b7315122a345478aed15ae2adc14b823303160afc63c8445126a125c4604f9b80163fda2f4c5e907f6029c63a8fad12823214358844514be32345358c8114ca322c39387210e3e0194656870d014a024c7da8c730c923df42f7862111f631fc46f88f307661094211813102d6156c63c886d1f3517a61fd80a718ea3eb44a08445016231dc52f8c8d14d632045328c8b0e4e1c7c032802b0bd202947da85df0c7e31cc7be8c7f076637bc49a88c1069a23f421184af139917a62df8c85190617a4461901517222a345b885a0a02b1e8440e90010c6617c4796900f202940660da8022a02f03fc0768006a02b1a44809ca2520232ea46118c5ea01f28145038eb2814f0fec4bb80a6972b2a445ca500b93be278431d4d4788ba351c13840a79e6e01941fd8a6b190202c463b8a5f191a02846398941190a029c07c900918fe0ecc04d87b5103a11148058b13201e062c5598a8915da316414d81b31e4d403e0508c730f6a04c40a08425084e31e41c28eb903b222ac176824ea01725ac1fd50098ad6050c7ddcaab03150fee4a083fa9dcb3bc48044e098dfa3ea269fc96d0e4e03e422283610e3e019449a893f1276230464688df103a0d0c63c84971e16062c6408ab3156a2adc26b8a89151a2a3c5768ad716e60a5c119859b04ae079c69f43fb990a0fec3da8c750e42343c64580b118ee3b947dd8c830e4e1c7c8058db718e6403437e8c871f7a1c9c80680f9088a0d8438f806512da24d449f893b1182323446f881d06863fac63c849703162acc5448aed174a316414b8697144a196c32b8659141222e41388e0917e9403607c844500ca3ee47d48949190e37f449a893f127631fc4608c8d0286237c40e818b1fd62acc7b08a8910ce2e947968696a0170fec3da8721016231dc7728fbb088a002c00680ab0e2604347d488af0e421c7c77188869ea315ac52a46b58d261ad431a863311fe1e247964a79975e3054632900b1eca159c22e81bf000e29dc53f8a7915022b8c5918bf91ea1402e5a38b4914f229f45718b2317ee3d4613883ab0cae3d42804ccd51e15401e38e8f8316153bc62708ef08b13160c66a43fb816231dc4598707190a24fc646881d127624d446088df12da1c4c63980f90e3e1c847728fbb0dfa3ef46438c83088a0d843938065068631e424b818b15662a241fd44978262050c63f834d11fa10a42128589092e3ae2802ca891566064a24bc3db139a13d41c743fb927e323440e8aed174a316414d86970d3606cc79443438282062c5588ab315322a2454b8af7174a1a5c34d865b0cb2170c2e288b91e5a2fcc5fc88690be229d45408f61161629fc00381f700a20b6424b83fb0685400e0128ff7024d26764ce8c8aa00317cc47f86389fff170c34d4ffd89ae3d6a7fbc00d01553eee2228065195a1c34052897f1f5231cc6fe8c87128224d449f893b18fe321464688c1028603e440e8fc9031616fc7874ee58e423eec63d80b118ee1c9c390871f00ca320c7728c7501661c4c22588af116621343c08d0f191613644858941190a3e9c4bf8dfd190e252449a893f127631fc64688c1103a237c7f3c8871ffa3fcc7fb80e31fce06b27fecc8318f6242c42680b318ea019409881ad01c600941f58feb1ff202bc54c805518ca3ff47b282e70ad63f1a7fec131035a0bc40718feb1ff2156c7fdcd711ec93fe65c68ba30c721ad434b4ff79fd63fc27fac71d178230840f48a7b000d3fce3638e110c713fc62f985f11fc63cb478b8bb09fdf097412c8d109fdb2e345c78a9915122bdc5d282d90d2e07b47964feb8b863d5434d8fe999d62e3a7f3c131190e213463f89571fca170c4c18f55144e359c5c74fe59fc62ebc5da8a99151e30ec62b8c6d13d628945208f649fc71b147af86c6820b32042cd8db316da2dbc5b88f2d15322a245468af7174a2b5c16b8697020a08d2798c44b1e6206b27efce790ab63d7414382f09fb3196c32b85f119953b963da88b30e2602c43838c850dfa22b47ef8c791dca31cc0328c7701f232040c98ab7151e2dcc5598a8918b2)) (q (ReplayFast.packedGroup 6 0x34743a4873d0142354404a8c7b021a0fec0d68c790262035c0ae8c87162629ac5328c8119163dec2b68fd5049e21b47094b138e421c7c5894e1396da079c54c8e129ef73bfc23b855308c6140a77fc3ed127611e41934efd85e631e276ac1e71d570bd463c4497892e0194053882f190a0264641883318ee03e40c98ab7151e2dcc0c28dab0e3e34743a4873d0e8e1c9c7558c871dfa31e47218c8114d63b5463a80b3201a3bfa77ec06503262adc5478b7315662a2457687fd14e232042d0859d052e40242ad825718fe29c464088b105ee29940b58f3919153aae053873d1dfa3aac5388c809d5736ac390859d1d5615ac63f896302ee3e9277ecc7914e2390c6404a7194d622c224bc0a7013206146d587490e7a226c24b8c811f4e1c8438f8ed5110e3b940594497814e226c032882f190a02644198c7701f2064c55b8a8f16e61c7c68e8c8d078e125c5384a7989aa26a2538cc8700ca320c07c819315662a2457687fd052e0a6c4268ab7151e2dcc39e87470e421c7c44385a10b3a402425c846b091e158422e8b43169229c453e8abd17ee29e47d78c7494f30af45598a8918b22ac454c87fd0e4e086414681cb191600040018f991e0a29e26d5c0a7106631dc4178c8500ca11242258433190231cc63f80f912bb15ac810449790f2390c63c4099814e1d1439e8f8b014e1cf43a28099190e257432441059512095c57682968133029c4178c85106631dc04c8c7301f21c7c3a2873d0e8e1ac40828efd191636ac6408449092d3b56390871f1162221c7f0857f05da160c23284ef049d36ae0328193156e2a3c5b985a109aa135c1a64105813231cc053882f190a20cc63b8a6b190204145328c8b14d632047d684d5069b36ac63a410580ca26a204cc0a7011a0264051800f18ea0d346438ed514d63eb40824ed5889604341fd834d0e3e1c8439e8b13910e22c2082c10519010d36086844b0699041638f8d1d191a1d1439e87470e4e1ac40828c8b14ca3bf224bc97f1f9218843244105889604341fd8c790ffa0414436856d1cf222d424b43fb82b206b2082c10d0896255c63f815b0359029e0828ed50e26112c05381ac876b07b43c682328163403c51240a79daa112c08283b5190e0fec5358c8114ca322c0538c7b09aa02c463b8a5f191a1c9c03280e3004a047c0868c85001e354440e803b00aa015c0468c7519061e844858ea718fe2c4c4b587a118ee1c8421484250ab614942cd828716de2dc45448a8d15da2b5c5c88c3f05360a5c119863b13da06cc7e98fef130231e43a8889f05e53b561fd8a6b1902299464580a718f613540588c7700ca31cc4d48ed49ee3156463c4f3583d22dc45468b9116de2a24576829b052e3fbc10f4ec380ca36e40b28559013231fc63a8c830f423a9a4d4c0f91e81041602983b5190e0fec5358c8114ca322c0538c7b09aa02c463b8a5f191a1c8438f8065128224d449d896b12f225dc64288c111be3c9c4d481051e6a00ac7614105903a04c46408c7b09aa1c9c39080650f0232b43da8f7b190631d40c2890b1d4e31fc0b28c7910da15b4082859b0b862ddc31d8a95172d3cd60298c8719021c8438f80650ea2009c761c00f1f2605640b58ec29353297c646881d1182014c0988a6500ca260479a89a9144e117c230848318b227345448ab307da035c1e2800f082623f430e80991fed3c9e01280cd032a049a1dac3fb14d632045328c8b014e31ec26a80b118ee297c64680651ee20ed40988053001e00ac0148025004e2504642881d1e4e24ec49a88c111be409c3a889a909063ecc1f65027826231ec26a872700ca1ed47bd8c7502d2059c63f8c790ad640966d985a116de2a2462c8a27144a260c8074fb39916135423083c502ee05a463c8c730ada3f42793c44b086631cc63f80f9031215ac71743b592823ecc63f8963204a3dc437e83fb14d632045328c8b014e31ec26a80b118ee297c6468721190a20741da800f004a009c8148f7b0b422dbc5448c591e4d0ed602b805907693c9e0158f269f6740947b883fb14d632045328c8b014e31ec26a80b118ee1c842b5859916e62a3c55b8941190a409c8148c7301f21bf40328189027e31e443c8fb2a0531bf40d6502792820fec5358c8114ca322c0538c7b09aa02c42b5859916e22a3461f8f710dfa1c840328025001e049c02c8089011a24a463a8c83113e242c7d187a1036627b458989810ea140964bc83fa9ee31bf41fd8a6b1902299464580a718f613540588c770e4201944a08c851ee231fc2b5859916e62a3c55b9027204a112c6398f7b01f23cbc0c4813f18f1409e098815d1fef3fdc63950258e420fec53580a712823dc463f8c850dfa31ec0588c7700ca409449d902703be04340d650278c1a3902812ca6b1902299464584d50ad616645b98a8f156e1bf44b586eb0dce21e406981ad18f231cc09f8ff781f206227b8c00d00161bf4219896302de0ecc213842509560d7445d88bf11f63244373887901a61634230851d064e0fb2053c0b118ee0fec5358c8100ca11140538c871fee31cc7b88c751e6e25047558c85204703e4810caab0325407e7ac81929ee33dc476a501b9012097414b4f7187f63eb40588c7714d632040538c871fee31cc222806501f23dc46418fb51d56166c5b98a8f156e406c80ec1310311406e63b8a5f191a) (q (ReplayFast.packedGroup 6 0x12e44d48c8109c613bc4e68cd508ca23f42dc80570afa0d5a162c0990dfa321c3898c73014e22943868833105e1d1c3908065088a0b1479b85e919160bd435a84b909f23e541c2838909e632042328f7d076e31fc1f68f2712da109235ac721014e1d1c04c88a5058a17a464582f51e6e20cc63b871318e611144178c8501f21c7c38686fd1f7a321c64188991a3a32343a4873d00ca093c2de8c810d6a34b418c83811a7e081c23282f3201231fa69fc73d0e92093c3fe87270e421c7c63c8d77028212d40c58ab3151231647cc8d3f11fa390269fc9491ee534b605387470e921c8404c88a5058a17a464582f50d6a1c7c22285bd190220cc39e824f1e6e1c4c6398899105e34b46bb84b1071d34b66428c7701f20194103846504fe0edc1f68f2705ee221e2ad90208d6b0c5424545e989fe3eaa17ac2c5014e20cc63b80990e2631cc4528445105e321407c86fd190e019417a8c7f0bd214fc44345e98e3e3474639883318ee20bc64280f90286062c55b8a8f16e61ad42f48ee5110f402464046b5897213e42d08c8085eb0b14053883318ee02643898c73114a11144178c8501f21bf464388990e3e34743a4873d0ffa1c9c03282f518f205040c58ab7151e2dcc21385e9097213e47e545e98e921cf4390871f049e35dc25684630b76154a213c45f09e6369217acf37076602d410c8c770e2631cc22286fd190e1c346418c85191a0194772816b19020bcc2a9846705ea25b421342f585ea0af407c855b0b3612fc2f48aeb15da2bc45798a9915122a3c5488c6515662e3c5d48c6103163e6409e86b50b8a001c53d8a7f14fa2a045e08bf91eea3c147b245e981f20a6c14b85e903162acc55a8a89151a31645c8888713be402c4f085c51d0117a609e8afd0b8a17a45448b8f2016221c4fbcc5f151e2ea434d48879ef2288c5048d468bd32e9462c8f990d6a1a4c5c686b70d723fea17ac0f916de2dc45b98a89151a2a3c5768ba518b22e4455b829b1f32062c09e86b50b8a2bf2179c16b04fe161c17b42c5814e02643898c73114a111437e8c8711321c7c39e874700ca31d41628ee519023ebc7be8c7f05e6118c2c385e90a420bdc17a8053042917a60538099114a1c4c639883318ee1c7c37e8c8718ea20bc4438c8b0e1a320c3d08fbd113234fc64242f38bd201940538099114a11141628ee519021c4c639883318ee1c7c68e86fd190e31d439e87471f5e20bc4438c8b1efa31fc3868c830f423e6c7de8899190a1c8414382f30aa634fa179c45f062a3dac02b821505ea106417945e980ca029c04c88a5088a0b147728c810e2631cc4198c770e3e1bf46438c750e7a1d1c7d7882f110e322c7be8c7f0e1a320c3d08f9b1f7a22646428721070a17a414389f708ee34fa4fbc5051d72129c17a45e988c217a2443c0a7106631dc38f8099114a11141628ee519021c34389882f1f3631cc64280f90dfa321c44c87470ffa1c840328fab09ea32bc1c285e918fe050c0c58d2d1566156c5448aed052e095c77582f68bd33ae41d88f96858b029c41980990e1a1c4c41790031f3631d463b8c73114a111464280f90dfa321c641871f0e7a1d1c3fe872100ca31e47eb814103162acc55a8ab715122a345478aed15ae2dcc2f48c811f5e0a5c1628c8b1f5632bc1c28d2d0ab615a443ccf5d18fd0b163d082c48bd3029c4198c7701321c4c63988a5088a01944178c8501f21bf4643814103162acc5448c5915622a64632871f1a3a32343a387fd0e4e1c8443685e90b7a16ec7d58cd50ab616046458c7f12ae3e647b245e98712331429985b90a4a0fb22accd51021a15622c4c5bd0b1216ea285cff11fe51426285845f0a11125e54a8adc813317a47098dab013225fa050c4e519a902664a485e91c2631ec43c84b9014231d424b8c731b56026464180a7105e321438f8d1d191a1cf43a387fd0e4e1c840328fa71bfa321c63f893512d2237c47889f71916242c3d088b1109a3f9a2f4c879014231d424b8c731b56026464180a70e3e3474646873d0e8e1c9c3908db7021a0fec2f488871d4e322c53284e91e563ee447889ce90f3029c3a3873d10f228046458dab092e31cc6db85e9021a0fec0508c750132320c38f8d1d191a1c9c39088871d4d28065328a009d4f36dc2f48c87021a1ff403287a11e463ee45358fad190206b40ad8ea69e4725ac4584ea79d4e31fa43ccdab014e1c7c39e87211c2621e42de85bb116233542c18f23110d3cc612d825919913c8e7098dab1f4d2c4e0f68ff490f3320470980a70e7a1d1c6a5871f014e34746468c7b014231d426988331c26125c6398dab0132320c417873d0ffa1c9c390806512161e845898f3518f23c8c4268879035a321c012810d015e3a9c02a805718fe3cc46f7894911863f7a79ac56d0b362dbc5b88a89151a316456b8c3f1f320ed44f589b101613b0e5e0871c9c2731ec0508c75092e31cc6d580991906029c4198c77105e321438f8d1d191a1ff4393872100ca29ac532889b1f5a3204645890b0f422c4c0d680e3004a0434057805500b224a46438ea718fe34a42cd8b6f16e22a245468aed15ae2e4414b823304ae3f4c79a8efc962731d464187a118f6242c03281311e4e384c63c856d0b362dc45468c3f13d626c45894e1382ce3b0c6434b138ada4092050c49718e636ac05388330e3e) (ReplayFast.packedGroup 6 0xc9a192c361078e0c92284c3610b2a274410c8508994732246518c8a8d3f1a7c642467d8cfa321a33bc67719091a0635886870d011a0e34386828d0b1ac434246758cea321234ec69d190919ee33d8c868d471a8c642467f8d621a1c33f4673990a19cc64340ad830a188c1b080ac825b0f1c1458687025904a61e38687030a04a20bdc6b1030a0af40bd417987de0af40c2817882fb0fbc358818502f905fe1f782bd030a1ac40bf41a7834e31ca17bc2f718f10be617c8c78835306a463941af835e31ca374c6e9190d17b634385ec83cb0a2c0f241e38432078a2f5c6230bd51f3644489d10432188c3e647ab99061eac64547a799121e9c645420998f2082463a4945990a251464643dd87ba31f22a2cc8118fa151463b454b98ee152c63e454f98ee31f42a78c8c8a8f3234640854718f90f5e1eb8c7c824331f40908c768237046c63b411f990a31cc08f8c7c888731f463d844318e510b663f8c7d085a31ea224cc7d08923202223cc8118e6111c63e442f98fa32042178c7e822f31cc08b8c7c886331f4639843118fd3bee3588fdc83070fbc35882bd030506061f782bd0d6206140c0445587de16541b08185078e11520d6c1ad18e506ae0d58c72836306c46394d25991631e46928c80824732140918c768de3321464486f1190d1a963528c84821f32140878c728233321408c8c728e133214644870918e51c16641870519091c1e642870719111c2e639870b1909343e6458d0f19111ab63568c84907f20fc63b46a18d423212354c6a919091a9e3538c84906332244188c8c907b323441e8c76907331dc6468839191134766468d1d191122864508c88905332144148c8c904732144118c889077321441d8c76905f32144178c889137226c6444835990a322441a8c8c90870a2c3438889108521164448a1b05162112416cc8d105a31da415cc85105631da41bcc8518ee20dc6444841943622243438840908f286c14588890d0e211a43acc8710ea322244bc8971911226644c8c88913b227464445e98d62222415e85e890ff2224358887e9103222415e888090f731e443d8c8690fb31e443e8c8685d70bac63c4d2399123bec63c487798f221dc644487398f221cc64448b391663222455c8ab191122a64548c88916322c4644484994360a2c34388488aa3165450d83c70aa129b650d8595111227445364cf998f2322c6468d23191110f663f843d190110d621a8c8088773204639843b18fd29a66408c8b14d23222227cc81089e31ea229cc7308a632024b3ca7f1786001c0da822f03da0afc67c496592ca259c46042f185f20bc43f9887e823731cc08d8c7c849b15340e884610e4220f44d282b505761d4406785e11db6003c1448205049940de5138a25130e40d6504845ca0671e7c26b8895206327ac817cbe7205b310461f483f991a20fc642502b8dee22ca814c85f1125409e0c9818f00fe04fc21a50258326063c03f8143086b31ec21a8c7ea01b1ed43d48724a017020c03f8c830f7f1efc63a50038102064a7fbc0650106020463d8c7509f608241294fe78dee1ef44584fe1916222cc43a8d1c9fbf11bc0e54fdb8f7a1f04641808118e93f2e0a0818e9f67050c78d4fab8fe228627a2cf450d8d3e9627884e508c92a060a0814318f231fc2c2842f0b6529f65278f93143d0c3e50e8a0913ca26cc4da8f630e3a23445e08bc314fa2a0453d8b4b000e0c3c22e4f83936626c4303871d1f062e0a7cbca07100a195c43087e49f2b13cc0e8825494eb260c740845d10ce2d145a48a7514fa2c2c5fb88b90bfa1da436388ef008a050c1a04f93930a260c7b14aa394be34744574a9182662a8a544c07f01ee06245448ab906fa2a4458e4f7b930a06e43cc8f7a9f172bb462d8ad49ef708d456d89ec9ef32fb46224f758e3a403c5e08337058d2a2603f818915662a2457682970536097412d81b9036e1c745e08bc314fa2a0453d8b4b000e0ccc22e4aa381ca09640c480cb1562319c5514f6b86620cbc74e46e58ce61b9254aca9516813d762b68f3b828221b416c4f358c161b92793c1b31e47093463a4f0597da2ae277bce8113ca278c268879916993bae5128eb9944e3a9e5048a071d0326144c38b4c9c833f6c22e4e13819a3cea669c82f19a537f638188af1162208c6564dab928201841784d3f836204646dc81ae969b2d3422e4d2d8f3e224a4a0c2f105ee1ddc10a493f927e25046468c85153320444484a8f827e217c6eb4a8d876215f42114a7997c62f9c54c8a8d15ee2b5c1698109045d229602980d7001d2216032839491070e541c780290651092e231845f078e155c125870d18e9092e0e7824b1aae0094159470d80fe1ad63cf8dd68bd3220c3918884885322fc1a984230852035c1e145b987a20f541cd839f05fa0c0475b455997c62f945f38be915322a245468a8f18ca2cb461f8ab713d6062448385591eca0fd41e8455987ee0f42277c4d50b3d1096032881307db39d40c942f589c63bda162c55918f10a362ad8569049f0bc463c40999b560262093c025024d029e1468c8a813302643868713058a02cc38f86fd1f7a31cc05388a5106631dc4178c8500ca24d449d896d1182093c645828d097213f44d48c80849f31ec38f806513a20bd41278a791901093e39e8749049e1c8438f85bb0b1212b46bb42f580ca))))) (q (q (q (ReplayFast.packedGroup 6 0x183c6434169990e31fc0b48c7292bf257c6434963990e258c63f4177990e31fc0bb8c7882cf321c639816718f1067e0cf8c72881b103463f438b871631ea0cdc19b18e510de63f8c7b086e31ca225cc7d089631ca220cc7d1902110463d443398fa10cc63f443998fe10e463d445198f61144639443f98fe10fc639444d990231cc2268c7a888b31f42228c7a8b6316c464048279912209c63b466f990a19bc6434871990e21c4644427b84f631da357c6af190922b64568c889a4332246908c8a915f22bc6444247848e31d2122c24518e91efe64187bf191108ee11d8c748493092463a46418c82320a3d6cc750f5a320a3d7cc750f5e322a3d4cc890f5231d23d2cc890f4a320a656cc83195a3222323c647190519163228c828c87190c64147c1991632243e08c748f6f322c3db8c828f6732243d98c8a8c7b18f464147b199121ec464147bd990632243de8c8a8f8f222410c86230f8d1f2610c888913a21f223e2c8890c4627443e249f593ea322a67accf5190528ee51d8c8c946b28d46464a2b9456323251bca37191928b65168c8c945328a46464cc7998e31ea1edc3db18f90f9e1f38c7c87c30f8463e493392663212498c931191924de49b8c8c927724ec63e4935926a31f2092cc77190a049463e411d98ee321408e8c728333066463942af855e31da1efc3df18f90f661ec8c7c85530aa463b43e587ca31f21f5c3eb18f90a8e1518c7687d30fa463e43e387c631f2088cc7d022231da086cc7d021a31ca155c2ab18ed0a961528c76853b0a7463b411598ee04546394197832e31ca085cc77021631ca089cc85022631da412cc8d104a32226e7cdcf19191b363668c868df7320c63986fb190d1bde6448c870dee320a377cc8519061bbc6434cdf99be31ca381cc8519121c0c641470f9912320c3878c729a6334c464446f999061be464346f38de6321237ecc890dfa321a389cc890e2631ca37fcc89190e1bfc6394d0d9bea31ca380cc730e02321a44fc89f1911169e2d38c80914f229c64448a3914632222d7c5af1901296e6458c8d14b63222517ca2f1919299e6458a67190129966458a65191129666458a59191929766458c8d14ba3202530cc8d14c2320252fcc8914be3232531cc81191a298c6444a6b990229ac6444ca193a232824e5c9d11395269e50d89d1134d1f2e4e8862304321f2a194c3c7065104be1e3828b030a1a1c0974d0598fe3434639412b85160f1c34381850255187e311861e8c431ac43104cfb9a0a32324a3ca1b078e1a1c4a349ad943626b2191c361078e0c8a4d5c9d113551b9e3738c868847108c63f42bb857631da649cc8319f63212648c6871922321a50aca1b142925a63588c9287df0fbc3588968942f286c50b428785160a1a2a9ca1b051616542a94285857a0a2c14242b9857231da15ac2b518ed0ac61588c7685670acc63b42b7856e31da1ddc3bb18fd0f0e1e383c2877f0fbc1e383be9caf395c63e440b881631fa1d9cc7d076631fa1dcc3b918fd0ef61de8c7e876f0edc63e43c187de0f1c1e043c587de0f1220ec41d18fd106e20d8c7e8827104c63f4415882a31fa208c41118fd0e061c08c7a870b0e1463d434b98fe0d2c63d435d86c20d721aac35518fd327e63d8c9f18f90d461a88c7a86bf0fbc1af435386a631fa1a7c34f18f50d6e1f7836106b50e0e1c18c7a8b270fbc15e859286b30d841f7835886af0fbc1b08356842f0af410b421384320af41094215843208520f0c219051607822abc28b14360f1c2ab45559436165414583c70aa914164e882190b2a1412283c9d106c20864283450393a20d842ca85028a77323429d8c7c8a6731f42998c80876331fc1d88c7c8a6f323429b8c809427284c646427d84fa31da141c28318f10b9e1738c788b5316a464045a58b4a32022c6c595057a16322d1c5a31901105e20b8c7e883f107c63f4419883231fa2becc7f0afa32022c0cc810b0231fa2c7c3ef057a16542c742ed85da31e2174c2e918f10b8e1718c7885df0bbc63c45ab8b5632022c8c3ef057a16542c8458b87de16542c54df39be631e22c3cc790b0e31fa2c2cc8118f2161463f45839902160c63c457f990215fc63c46e38dc6321a684cc830d0e3422375c6eb190d1bb63768c868bb732142ed8c828d571aac6424c9b990a321c64d8c828bb332142ec8c828bcb179464245e78c461a1c2f345e18bc2320a2eecc850bba320a2efc5df1905178e2f18c829a1731cc6858c7e872f0e5c63d49fb93f6322a12ac25518e909461288c7484a7094c63a4cd199a231ea2d9c5b3190116ee2dd8c8093fb27f464549f993f2322a327c64f190532c66458cb1191919363268c828ca7194c64146518ca2320a324c6491905250e4a18c8c8b7b16f464045b78b6e32022dac5b5190102be10c862306c202ba38ac889030a1a1c31186b10e2918fe31f8c828127320c0498c7a814b320c63980a518f506560ca8c728347068c639419d833a31ca1c4c38918f50276641809d18e9090e1218c74847f08fc63a40a3990631cc0518c749abf357c639409598e6025463a409f9906027c63d409b98f6026c63a41a1834231ca1c3c38718f50d361a68c82812f31ec04b8c72811731cc0458c7a834b069463940a986c208640c280a881670d8410c81850c4602ca055c1850432188c055432786c2) (ReplayFast.packedGroup 6 0x31dc63a824d191932266418c892056321a640d02719013e6e8128c809f2b31d48068c889eff402c6444c8b98f2322c7fb8c809edb32246458c871fce320a7a9cc87191a3f846444c8599163f6c6444c7d99163e946404a8198fa2a046404c7b98ee31d47ca8c7a954732245518c8c8dcb32143728c8686c30d847b640a1990231f40508c8a813331f404c8c889de73bcc6404a79911229e279acfad191137be6f78c7e9e2b31d47e28c8a9403322c5008c889e07322c63c8f031901086663c8c890432322c78a8c8094e332045388c889e1b320c7da8c7a9deb320463d8c8d1e1a31e2710cf7f191131ce63b8c811dea31e2343cc8918ee31f47a98c728517321c79a8c82830b388464341278516061434381269253321c34389288c471ac43118fbc9e7b08640c286231f353cae6448f2b1915109e79e8c74857b31d415e842718f5250610c894118f136ae10c8dab18f13e9e7e78c78951b31fc6408a8d18f921e643c8c7c9b5b31fc63d8dad18f933566408cd518f933ce6798c7c910b221463d42c598e631d41628c7c9dcb31f46408c791dca31ea7b8cc7b18fa3ea46434e0998fa3e9c643493f98fa31ec6438e09191110a649f8c7c878f31fc1e384289dff31f47dc8c7a943731f41b08efe849731e450d824b19010bce63f82f318f10fee63c83fb18e5162663e8c810b1231e2778cc8118f23bc463d4f0b990231e47858c7a9db7320c76d8c7491070f1c4418c7a9dcf32046468ee718f134fe63c8c851a7e31ca17acc7505ea320279bcc751e6e31ea797cc8918f23cbc6434ee39f92320a669cc8519a63222699c3610c46086469941df86c2188c0c281de9dbb061415e86b11fad37f66428c891bfa320a745cc7518f231cc7458c769aef31d415e8d769b07322c6c18c889d1331f463f8e8918f536de6398db718f535466398d5118e939967328c749d4731e47518c769d6331cc63d8ee318f13a666458c8d1d3231d2752cc751ee231ca750c2191d4933a66438c7b18e633a463f4e9f98ea31fc63d8c731d4231e274acc79190631ec6428edd190d3a466398c791d2a321a722cc7b18fe31cc74f8c789c6f31cc63f8e9118f11bd66428c8718e61bd463c4d619916358463c4e1f991632347588c7a9b7331cc6dc8c789b4b31d415e8da4927324e46424229991608a46414d659aca31ca703cc73191a381c6414d5798f231d46ab8c809c2b31dc70f8c809bbf377c63c4df99c6e32026facc731c2a32226eece4518f9364e6fc8c749af735ec645471198f632343888c729a4f322c6938c889ac7358c63b4d6f991235bc6394d6b9bba322a2cacc751ad63222280c361043216542804d2998fe34a46394d5b98e6356c63c4109911204226a6c8890d0e286c6c94d3598ea353463941079112041a683cd0718f925864b08c7e92b7256c643429f853e31da156c2ad18ed0a861508c7683b7076c63b41dd83ba31da4e1c9c3191527164e28c8a84eb31dc13a8c7884ef31dc13b8c7893df27bc645499f933e322a4d1c9a31919265e645899719190b7616e8c7885c30b8463c42df85be31e2210c42118fd271e4e38c8a8a9b31dc2a68c8c9337322c4cd8c8c934b269464649a19342322a2a0cc810a8231da144c2bd0511075e0eb8c74839f31d40e78c7683a731d40e98c7683a331dc0e88c7483b3076463a41d583aa31d2107c20f18e9081663a820518f108de11b8c74840f31d41038c7889cf31ec2738c748dbf1b7c64346db8db6321a308c61119051836641860d190d185e30b8c8693e727cc64549f193e2322a271cc8109c631d227ccc75190213e463d44e9991613a463d44eb991613ac63a44f5991613d463d44f398ea13cc63d44f7991613dc63a44ff991631ec27f8c74847b08f463a44f1991613c464044e5991613946404239847231d2120c24118e913f66458c7509fa320229fcc7d0a7e32022a1cc8d0a86320268dcc771a3632322a4cc8d18ee152464042a7854e31da2d6c5ad190114e663b853918f914f6646853d18ed14d663b85351901184e64186131909329e6538c828f87320c64587c318e90c6663e831918f50c7e18f8c7a863b0c7463d464b8c96320a68acc8d1a2a322a1c7c38f18f50e461c88c7a871b0e3463d431598f60c5463e431798fa0c5c63d4395872a31ea18dc31b18f513b663d84ed1901138664084e118f5331663d8cc5190132be6458caf18f5274663a8d3518e513ee6458c7b09f63202105c20b18e908361068c748c2b185464146198c32321a046cc83011a31ca048cc83012231d2047cc75011e31ea044cc75011231ca13cc27918ed09fe13f8c7885030a0463c427398ee09cc63c440f881e31fa36ac6d5190d0b961728c788dbb1b7464346e18dc2321a0adcc7f02b631ca0b0cc7f02c231ca0b1cc8702c631ca0aecc8702ba31ca367c6cf190d05d6643817518fd05be63f816f190d0566639815918f105ae63f816b18f105c663f817118f1057e639815f18f105ce643817318f105b663c816d190d059663c8c7f02ca31ca419cc89106631da4cccc8b133232323dccc830f7231d23ddcc8b0f7631d23dacc750f6a322230ec6b10c4618724e6c9d11399182e643860b190519e633c8c868ce3321c3388c848da71b4c64346d18da2321a36bc6d7190d1b6636c8c868d971b2c6434c95990e3254641460f9906)) (q (ReplayFast.packedGroup 6 0x42ae32686510e7e17b2854c6550d2d429e6578396a14b204c44a50a3940e2892711cc351c4542863c08894a13f225484ec3d521372f9484ccc5b1659425e5b78c5b165a0f5284ac39d1ed5424e49b8324a12329644bf508f936224044f5508d8ef61882845c7810f36194a844c8731f29421e3bb8d1ca10b1e04459508384123aaa83fc7c11a9541ee2df869a884b37ac277419d884a25ac0ce8cfaa0cb048c0074dbb912636ec200419d927a41ec64e819d204d417642d8e76833b01940ce842514be29642338dcf20ca03ec1a681930f3e2adc611905ca0f706742128a5f127a29642b5907b1b9e419407d907f210301947fe834ca0ff03ec233902711f64144326905d0b7e308c55b8ba9031e1a54098814320fb1954373507b92ee1092812cb7915732aec0c74711952a31c2212c19d08be1184388899b195e352c8128d6b13f201944e788bf11e223e447b897f20d640341c7893d1b9e0bec07d8425147a28643fc82b51f9a191e55c83d517da2cca212c647014e347439287c70e2a20b43f387e91e6e1094376885f02d941e63cd879f069941de15d80cf0569401613982b4849b1ee412649e9932a27a2388d0050e2241dc2b58dcf033a1c1c07d8aab20e941de0ce8711200a15ac6e790790b3a364483b507981f624f283bc193031e050c09f902b1a4602047a987a9154541d637e90738286063a838c065204141be64e906aa00b373c388819d08c224c467d8961193a25fc813893d1a62019407d906f09e60e3c17d83d5200a2cb2837c0651e7a135c1e18f5b0ab6108a388c71120ca40aa836c05706bd41963cd819d08ce24f46e780fb20ba308c5988ab70326019404084f3072e0bec1ea5063907a41864168724a0bb2dcc5f48893112a215c428880b0e3a2f0c5f08b4b0b3a15842b3845ca0571be470fc97f145f257c67d471190b61c445178ab718462fa44498d2d0f020d342798397090a0952517c19d127a33ec6e780fb031e064c0a18065193a409a388cdcf033a216c3cd889317de2de455d893d01f61c540c98065010213cc668419da0ba02944e88461033a025c8158e1f0f42418c517906100ca117c49e8cfb1b9e237c4bf894912c2257c2c5871120d241ac2cf8b6f16da2dc462d8c6718822e946328ad720ca08cc0f39066a0d711dc23f838ea0d311f4243838ea0cf21344368db905f1419652b8a551366280c51e87fd1072040c7ee4e1f995e387a388d05d19f640ac0ce897f12be258404b89d120c611843889040a0c712e426b8e1ea0c315ac82d905f926e37ba815c96b20ba274452f80a514b21e8426b8db700ca28bc22f905b0b3e3e8c5ba81b317da2fac49e88951126204c42f8273205541765179026a0b7156c2b5856d02ca3e2282ac84d10b6217c0b386e8945f06745178a3192fe23d467d4a2fa0aa019405289d107020e1452c84d719f628bc5188c9d091615ac0d98fa2a0ab297c52c819d19f625ac47d8c9d0ad6415c6ce9054a0b32de45bb859ca0af216c42f8167209941568288892a0a71c8c3b58c90a0a31e043cd8650a09b213442d86ea83b7042c08a800e833b06740ed90269ea3255c7a8504788ee11fc1c6504388fe0e5a0edd043033a409482384bf0e26076c686879b0e16204c44a8bef16f22ddc5f28c5b174a2bb4380846708be413400780b51b9e040c2ce82970a22413c1af856911be351c38d8fdca09f327467d504d833a411c825c4b906360e5a824c5690b39411e38981db1a1a0674812879b0e16204c6ae504596f22ddc2d041db833a076c0858115001e409c821c35119f5410642d856b207940fe27985e783a2345a0edcd0d033a1c2c0ed847b090a0e5a0edc1a708be346c23082b105761fb406a8289204e117c68d8e45034e36e40af831b03b600e41af82bb117620f42f3503d9bca224a81cca9508114096230899b14b232bc4fc902711f233ea0cec7131a1a1c0422f846100ca36dc4e881a3033a1c448128d1b2072266c52c8caf1a9635ac3e3883d0e860aea81cc4d72072156c2cf8b7116ea31045f68ad717d608d444a81b30ffa0aea81cc4d720722de45f78d2d109a217481dc27305ed40e65bb8add0b3e08d40d982b10ada09ca812c7130e16204c4e884610e22409481c84d71ab940e638989d108c21c440ce808b0e02266c52c8caf13f235ac4d78ea105e2217466f8be318ce319467d88f911e23e242b5895714ad4096389870b102627442308711033a022c686870108be156c7d28d9b133632bc6a589f91ad61f1c75087210b16273c81c8c9d12c2409281cc45f08c2163443f8efc9b37135c6cd4fa594b2297c26b879b1f4940ae68d810b0561409e1c88479072940966db819d01b63eda806c47b090a0e3a805c1171a093fde1d9810d1a3d3f9e78683969fc326c452b4c0b9846302c4774fdd8d3617046414fdb8bde18e2784cf0911713f5e6118ba8987f30fc6208c6a9f9f37540c54fc9822e36dc7e2c00f06960e427dec8ff13d53ee607181a69f6b15842b3856d1ed13eb66268b4508b93d9e1008f6708b93ea65ba8d9511253e964098d9a99772254646ccbb0535321e4d989b10206320e34d86970b863cb263fc315193a0e3a63cc7ab0f6e1c9263bc19318eb2adc6118be911292596244874f03c522267e385bd0afa3312358cc8712ca31fa178c6b111120bc463c424d9906) (ReplayFast.packedGroup 6 0x44ac55b8c2317d2429488d513b94ce33ec4f791370b7944be2bf912ea2731ff44465137946e14dc2a189f9138a119289ac5490b7928a66868085145144ce34b888d0caa2134371511b99f6237c49e8dcf223644c64f78a670a9228b42db8ee70b0611944cd9061947a35ac0539060a25f160c232512d84ee2592895c7810f3a352c6e0899911ee44a6324912b0ca1447e34b869b1e5a0c04777c8c706fd32063c0888c94531e7466f870117ca2fbc62d8b79174a2b747ee81ed046527ce0f78d1093df27bc27e8c7d09f612e44988cfb127a24dc6e78a6713e61ff451a8a290f3a02147778103223e35a447888f71902114c4bd819315662adc62d8c23174a2fa434b888d0caa213442d86e2990333ec4988a6713e628d449e84fd13de28a46e78937097213ec63e8eef223e35a447881030ffa14dc2868d251f8e424442f855b0afa3204380815112ae3be288fc73d0f8e1c8c4214eef810a1e743fe853711be299c416883d0e4a1d4c4e18d690ed61db43b88c7310be446c4468fc717ca2fbc2938c5b16f22e9456e8abb046a06cc15880e31fba064c0c28701192128a667d89f3146a299c514882d107a31e47778724945327cc51a87fd13de31f428684fd09f633ec49e89371b9e299c514855b0b5215f42bf885f0206237c6408d0d12fe25240c288f102a235a43c0888d17ca2fbc62d8b79165a2d0476acf1f0b71320642f8103225d28a64f784fd127a373c08189f3146a28ac3fe8c7d0a6e13ec25c893119f6299c7e3843d08a625ec03f819315662adc62d8c23174a2b645f4869b0b7e28a43f68c79190128a603f853114520f043c0800b001a02a432949f393de31f429b84fd09f612e467d893d1b9e299c4f98a3d145a14a4297810310263f1c229897b00fe064c5598ab718b6308c5d28ad917d21a6c2df8a290f021e74640cd6911ee1922514c88d0466213442f8ed493e731f429b8a6713de143427e84e509f612e467d88df126224f449b8dcf145226644f98c810206204c894911f1a4a3f1c42f855b0afa44b4898879d010a22345f28bef18b62de45d28add15761a6c11990030b8207b46418700a263217c686912f80fe04fc7ce512d90be33ec49e893712fe25240c281511df233d4771912b805617b277cc93d19f6237c3ce888d17ca2fa462d8c23174a2ed477c8fdca23f143425c843d08a625ec2d4807f0a62064c1e08ab3156e002c00680d718b6308c2f680a912822cb456c8be90ca6217c3ce911ea253237c12b85271f8e10f44b7845312f601fc0c98ab3156e316c6118ba515f61a5c34d86550b7e39c414187250ea6444c7ee91278c2e21f437151138c221922738c85f0af604fc16b4c8192ca095c13a852710be3f1c21e84530af603ec09f82d71ce232024f7cc7d0a6e13f467d8a67224e44844f79113116628f44bd8fc70a4e2592893c9f31a1e20945098a3c93df33ec53389ef2243347451a8eef938635a24f7ca6718fa444c29b84fd127a373c0818cfb115a22cc51e884d12da1c4c4bd8d310dfa27bc8018d251f8e0504558855b0afa319c4ab8b37175e1b1c7778408a22714dc5158529224928b65158a2d222631f42948a132242343c892cfc7224725ec4595121a22631f4297852909fa139427d84f1145628b467d88df127a373c7e382b7056a114c4bd802d03c604a43a1874d001a033405489410ca61e7488d511f846a08cc446873303da07ac3ff871d17862f845a5845d222f0bf41ea5113945628b45148cfb126224f449b8dcf1ad627e46a589c511ee444c88b511d80fe062a88dc85f087a113c22980fb00fe04fc6408ab3156e316c6118b2d15b22bec88cce1b0b71444e2db85291432119439087f92225445e5148d4b1ad628b468785bd0fe244564bd8aa2a22716f415b82b5089e114c4bd802d03a217b409487c7001a02a43264965856e0ad40168964a22304fc42f807f1bad24b6496852d077d443e5b8910d98822c62885c3510729237646e85eaa213308c59e5107828615ac4ab885b0b3a2db45b98b7518ce308c5f68baf156e2fac36381910c52224a882c13107fa1ba44268a54a2070e542588250a203019404084e7072943fe42b889293b715ac0a1895713b543f62b58949030a050c4edc85b031e2adc6118c6d16e62fa452b859f13b6224a87dcab7184631b287ccdcf1022361287bc7ef0dcd43d635f90f38d1218ca878c48711b60ca2877c6eb0dce1fbc34150ed9f6e3e2429283c2a1d71fe414450e98222048400750e79022373a709c0531c25439644188db071d0d8646d83609f0b3e1410050e3949e28744f342138426018a870c77f0e49437e040818a914b108c4528f88a1bb014c00750db80aa12da86ccc9d151a331486bc38f151a0c541ed84650b02108a86ac3c31f6d434e2a0853521a3331444150cf8afa16046628465072a0e3c18d8f0d1e6e014c05550cd82821b12865c08300fe1f0c12950c980ca020c03f86f9218d3e760c48ab3156e316c6118aed15f60a6c14b82d9036e06d412c8f9c9c830b5c16c828f04b607b411a871d099a3902863c7c30ca1431600a872f15f9430e47a835ca18313c44cd8a5d1a9542fe2ec8750a17b1f7444850bb8c1e194285cc271216f37a46124d5d89a6357285ac8cb144d42ce0e28890a16333d44bf50af912a2dde5f78b7916ee3f52856c851111d))) (q (q (ReplayFast.packedGroup 6 0x237c5f28bef18b62de45768b2d18b22c7c56e8a27144a26045048a05193235a425c84fb0f02339466788cd118a263407e80eb06fe0ddc036832d1991339645c8bf117f231245f08c2514fe455c14d823500da33928abc1b70372264a2fdce611456114c4f7881514ce24e408185fb1a1a25fc49088c11186234c46a91570f0245646778894a2b3455c63c87cf0f02040c40a889517ca2fbc62d8b7915da2cb45ac829705360f541e881b7036a06e41cf839b073a26fc2ea515794ce34346a58d690c921de427289ce9fe33fc4363515389f6299c8a945fb93de20545158e6112721e7444a8be518b62cb4081845314ce0f5417d85fb09f6454e1c7839720da118c22f84ab13e7155c2da45fb9272040c4f788151cc21e7444a8be518b62cb41e8839d073e0f545768297174a1a5c3f0869b17de2de456e80850bf6240c1b885b9046607cc4f945fb9cc202143ce8939020628ac22989ef102a454c4b688950bf645440b381af035a34cc8aac0250259454e042879d0206114c40a8a6712fe1c0444a915197ca2fa462d8c23174a2e4c31c85f30be23f728a7c37f165a316c58b514d89820df22fdc10317ca2fbc5f48c5b16f2308c5768b2d174a2c7c5c9829705360f5434d863904b206d41808f6b06fa13042dc85fb0bee3fba6decc491b793986515845313de299c27e85bd0b7614742ab845f090632647304d1980ca346272ccc491cb1398653384fd1a8327e46b589ce993322fc45d894713f21c2c478897e945727bc40a8a6701ee28ac49c8c9909fa398485e8b7917de318c8508d40a17b2cd455d83d503260bec0328083089e0e5a730c4fd01ee205453387050f8637046a088f718c6431c728cb7900ca2aec0c94ddb95da316c559818e95c303dc40a818f15662adc62d8c2318b22fa46a0878115c135067288d4a993303dc6a0839f07a232645964d41945624e44f78e61217a03dc40a8e61052e097446f8d4115662adc62d8c2317d2376c5705137930227e26edcc59165a03dc40a8ddb17862f845fc88b9199e289a85ec9ef102a03dc14d81b9036a06dc14b8d4115662adc5588c5b1846319c5968be9152e0f441cd839d217a09c46a38ae3186a29dc5df80071bb61c740f7813b00ce0ce4446875d00a141862ec86489f371a743378f1398f21922730c0f715da326662d8ab31a8128ae07b89ef102a28ac6a08ab3156e316c6118aed165a2e945ab8be9052e0a6c1ea83d10d2e1a6c3f080c7036e06d40dc88cf073e0e6c4df85d50f3a223470b827115c62b9461a8c21177e2e7464c866c9c2f217442c8d438cda2b7e38e8e17173526fe5bd8b7f18922f845f88a6f16862eec56f8b071172001c22e871d04e20c442ba89bf1e25350653390030326063c032807f028613ec2278a2d8df23342515c0f713de205453384fd1f3628ac227897b1a9626044698a2d1a82316c559819300ca194c12a874b006a17b26a0c8151a8128b607b8a2c945727bc40a8f9b09fa03dc5338a2b1a8628b604181931566316c5768b2d174a0a5c14d83d50d2e1a6c3f08737003e0bf47308a2c9a8703dc40a8d4b1302234c4a3892112fe1be40a1818f1917350c5594a2b93de20547cd84fd14ce352c6e088d3128e22fc515834d072a0e5c259835f001243c2515ca6709fa3e6c6e080f719162acc62d8aed165a2e9414b829b07aa1a5c34d87e10e6e007c2378e611455322e658819319163c0c4e74f9b89fa03dc53387810f861ebc3dd87250f9e28b42278a2b1962064c03285bd1e0616ec1cb851d08fe1192515c0f715662adc5588c5b1846319c5768b2d174a2fa454b829705360f5434b869b111a031c39b801f05f611bc1c783971cbe2bf41958065145528b607b808303262acc55b8ab118b6308c6338aed165a2e945f48a97052e0a6c1ea83d10d2e1a6c44680c70e6e007c18082fd073e397c57e8f6b14571d743b0813b00a127be5338dcf127a33ec4f791371f3628b45158a351a9641843e185bd089e45342295149a03e2fba516ca6719f627bc89b8a2d0b7944c60418192996304fc0c74a2d94ce33ec4f791371f363a6449e89371b9e10f4227845312f603ec51691310106453465888b303262adc6118afb2292079c2db8ee70ab604fc42f82d8a2933a648989149229b020c07d87810f82204c63b514b881242561cf9094a2933a6486091479e6645160f2913b84a6009c79951318f8644a447b8dc0a24305b43744a2d927a373c22980fb12f6113c4b7843d14ce33ec4f791371f363a6446f8937145a44c409f857b214a217c0c78ab3156e2ad462d8c2318822cb457d8be9172239c416c825703ce0adc15a802d0252003405a80cd01a644843c087c30f5e223404187250ffe1fec2f486e70bde18cc89d8d1103ea16e289dc1f90b7144866e0825311ee02b489450a58f8222ca7cdca6719f627bc89b90a51f3620e451690610b7a25944bd88af11661fcc6874f9b99f6237c49e8dcf020644ec21e844f08a644847cd814312ae450e5598ab118b6319c5968b371da9448689d897b214a299c67d89ef2242343c3d38871154544866a58dc1224222a44cc89c3228321c4392513f92ae3d8289ecee312fd44ae0a0808103160d0c55987172237316c5d28fdca14b299c67d89ef226e429422785bca14b299c67d89ef127a24dc6e7913b08a625ec07d807f0326) (ReplayFast.packedGroup 6 0x17ec4f78a6712f634c437e90751566316c5968ba5231e464c8c89178a32731f42bf919190da368a8c7c5bb1f8e139470a518b8cae196c7054da38286255c7a28f470be617c42fa86570cb63f7440b8f2d0e3a2f046108a7b000e0c341ea49a18bf644dc4f78a67231a113c6d188b31162462c3f3883322c61c94230845f0a8213c44d088769b47343c3e78827032622bc5598ab715622134439887118b6308c633813f0af6255c5968afb166e3d1c78f82d71e36445c32d8da2a31b17ec4f78a6712fe24844a388bb11a6462c6878827115e0fbc438518b916622c46b491898fce20cc3ba8724a30f1ef4329513793de299c032913711aa251c4909185010201fc69884fb089e33428c2c4530e2625fa89bc06513de299c54784530e2606c40d7897f03b6248402e805f128e193446b808507212a3e0328c85010234c43294a2b8e6e007c0e6496587360f423d5c39f073a22e40038f6b03d20df447180508bf727bc4b289390bf6299c3d58a8f145613ec63e84e5226d460e5a5845ca303192432980590c4144de28684b9102244dc2ad85a90afe149c42f91612302460c4ab815111222fbc5f48be316f2308c6338b4115fe2b745da8c65080e3c7c16c82d70d8a29541ce81ed0fc235b47068fa100f208d28c1c5350e0245f40d781ad0216076c02c9182a30322043f39180a307393449487e923031c844f8517d82ba058c00781db0362009c15851378a6a3f1c229807f22e6213442d885f18e609d410a817305ed28ae2fd896512721eac4f7881114ce28ac8be89cf095e12d42dd844f08a6432c89b517f95062e828beca2b0bf6259449c87ab13de299c3c08d4b1302204453389cf095e12d42dd844f08a6289c8658ce522f73d646314a2b94ce28ac3c08dc094572a3c4f78965127220442fd8a67145645e4227845300fe44da8bcc5bd1e063852515c9ef12ca24e44088a6714552a3e2fd89ef14ce13f454785bd0b76150470a84af095a45d43dd9177a2c627e28bac9fb1e66074c8b1516181f639d46584a8f89fa17ec4b289390f5627bc533896f089e114c4bd8a8f0f76074c6e08f33096a273a547c0fb09fa2044392916122c6352c3c089f9139e12bc25a90cb22d62a3c43d9170a2e739d467250cb80ca432a8b8c2771d5545b670a85b6a2c313f4230845f0a8207442db91610f86020c8b3916d139e27e28b7c2171a2d45b63c080fb1022234c4a389250b2645ac37486e302e6187a8b5c14310b645a60c68dd51115459e3f387f30569458627e89cf1b811eae4f78a670e3e1eac8b084fd1a963704469877d135a45960e88f32a2c7234c4d651618f5627bc6a6871f1022299c8b089f118fa16f42dd8e15095e37028b0c44f08a625ec03f80fb19ca2acc55b8c5b18462e945f4869b112222542df885b0f3a182c324515f9b8244f646984f11359339607d81928f571eac3d7878113de2044672844f08a6021489bc0fb18ed33964f7876f0f5e1e046a6871f1022299c4f88c7d0b7a16ec70a85831457217c4498be518b6316489b8a2693e3118429a8e610a4e3f1a4b2c5fb13de299c45f88bb128e28ac4b2913d13e233943d5876b0eda1dc48af84fb18fa0214639885f22b60474229870b035a06c44bf8d3300a6060c4af515f8e3e27bc45d8a671ad626b422f85410b7a25bc227845312f623f4042835700ba457c3754ce599ca1c844158ecb225a27e2765c4f118fa14d47654ce598f21c9439e87410e8627e427d8c7d010a14d415d82b5023a2a3c13a49f193de44f445f8a6713e21dbc47c88f1138a23dc70a85bd0b6e113c229897b00fe339463c872501661cf43a182bb056a044c09185270512003c17182df00c53396390882b19ca1f1c73082b708c21aac3518a170b2632643fd887b22bf41348aec1431bad44f645d8a6709fa1f0c3d787bb0e4a20ac89689f9138a38542de85b7089e114c0418ce5056a07442328a8f0afd33962938ce4a25b26b4244846108be150415a85b719cb164c13b4c998c9a384c357496593de22fc45d89470bf6299c6728c9912ca26b4230845f0a8211f46e089c30e4a20ac89689a18b2616da4b2ca671932268489e8dc1138a2594232513d94ce32644b28c7c9c7f1c1489e49658a6a1d1c3a789650576095c13a80e3023a39c409f8af71c7e063a672ca2b13de22fc45d89470bf6299c6b48d4b095223c44e188f709e213ec63e84fd1c2a33940428ecb0e4220ec50a915904ea149c42f8fc708a6456e09f8dd6a2b30adc08986a5078225fc2d485309d971c94415827d1cc30adc15a802d03c528ae4f788bf1176251c2fd8a670f0228ac6b48d4b0952270c47b8c7d09fa38543ce8ce58e0a418432487250d4e1aac13e82b6945727bc51587811176299c64c879d0e0a33944d6874f0e8e1d2c8308ee30ca623dc30a897f1b82113c2d680a902460aea672c54108fa12244d08dc1138623dc39286490ca220ac3558065225a0ae409f82571d9639c264cc8bb09fa37044e189c51c2a16dc64c846103a226842c9872504ee20ac15a4c9988ca26b42bf874f1b4928ae3c088bb14ce114c385897f11e223cc6b48dc108fa26b467284fc8bf727bc53388151456114c73085fb117e22ec4a3870b12fe257c47888f310b6326444787811ad2370423e89ad19cb1e748304c9988a6299c4f788bf1176251c385897f11e2)) (q (ReplayFast.packedGroup 6 0x2a3a199c213087a299c199813122320504896c6fd12c625fa88cca67042610f472089ef134224e438981ad035e00940968d33235e4462199ca67042610f472089ef134224e440e833315d62bb45788c6718b6308c5d78ab317524474389912d1bde258c46188d510da46bc89e85c10d3544b6533833315da316c559911d23090cce5338213087a0ccc8968cbf22f146365d6918996f22cd2272c5bb08463aa4272805d06b944b61998a67042610f472089ef134224e440e829b0372230446188d522f2258c436912d227a2de45dc5179a30a25fc03f86fd1a9e45d61e89153a1322aca89ec94912c625b43638ff10bde1ef4324512d86662cd41e8433394ce084c21e8e4113de268449c881d052e097412c825b053606e40da81b707320ccc61a8b231b46246c48e8ecba0261a5a199c43d14ee2d1c5df800708ba1c7401d81e900da0ccc24684c106ba3b2c21189630af221ac2ff82d900a22bec6118a9a9d97156c43589bd05b2128457c8c4116a939068c7857d0b0231f470a85bc9b47207414b825b04b20eba4d0c8bf117625844a3870712fd084e89e89a11272237c65585fb0e0e27bc53391530f021ef43d987c11a1e1e9c3e78823115e213443988710af605444ab8ecb22ea39046d1912d0226048c08e89f902fe003c05988f9138a23dc109517594ce113c4bf88f111ea27e483488829c8302148ba830122be0f542608b2b165a2cc46338c5b18462bdc56a8af105b2087414d881b1c8145d68ba82ff235246ac2608c67165616e28bac08507aa2cac5968b2f1662319c62d8c4118462bdc8d58ad515162bc470d81b500460a6c2e48e409d9712e427d8ecb010a457c8d481b505fe08d41ea909915a9457e1808909229d454e49c870713de299c4598cd3105e270c8af8f2aa27b268449c8cab0bf61c1c4f78a6701c6368c07b8453230a06c40d6895f11e2014c80188b31e563704417913ca0071ef43d98d0f104622bc43987ef03061abc00585ea9b4720dc45788b30f7a1ecc6878c898fde2ba63f98ad38d5e0acc01a85ea934317ec56989a101f6040c8c64ad38bf627bc53384fd15a632245748d250b7615fc2ab848320fd2ba63e08ae8991313f45338c8922f12b4e2fd87c109fa27bc5338ad31912463c2de851d0b26150425684af22e932263e0897b214a22c48c48dc095a717ec3e084fd13de299c5698ae992f6429445887e7014e2122569c4fd137f16f42dd851d0aae117c2c947ab8f5604fc40e807f03122acc55b8ab118b6308c6338aed165a2e945ab8a97052e0a6c4b283d507a2445c12c825d036a06e4180839f137e3dac2ea86990cda2e6c61a8bf514ee2efc45c80070e3a07a430180509343469c4d085fb13de299c5698c8922a6114c03f8ae9116622c43f3884d1a4621243a281931566316c5968ba50286255c7a285ef1b461922574c81d0f7a343c80187cf1566316c5768b2d18b20a5c14d896507aa0f4488b81b906020e745745153a34e2b4c2fd821994ce349478189ef12fe24844a388bb11a6454c2d18219116235a443b89cea2a73c0c6a04c8993de299c27d844f1e1625fc2dd8f03124215fc232894708fe22ec8a94ad3a34e26842fd89ef14ce32242298ad3235e46d48d991851242251c45d88d722a546d60d881af019a04b40048182a36734cc8aa81ad2363014c0c151af93de299c3de9185116622c449087e7128e212445d88d50e3e4602569c9ef0bf626846448453234e20745339119235e46144af818511ae454c6999155035a058c5698011015d46be2fd91a713de26846448453103a06c40d780cd025a00440178ad2a29f453c1ea4ad3826217ec88c845313de299c8c2894912be061437091530af6230c46988b1010a1e043d391ad097246a45698c67166e452e8a5840695a72bac5698297058608ca8d4d1ab2352319c59551ad8b7627e425789cea3572bdc59b82d7080e102412c839f1ed546a604283d1073e0e747b58409166e2cf46338c23162a2b4c57d837d1c36240c2dc511994ce1ef47b691850db6061446a864899132074533813f22321eac3de8c891eda213443888750e4a15ec053874518fa2a3c2868f9c8f5704fc40e808120062acc5588ab518b6319c6208aed165a2e9454b8b19052e0a6c4b283d507a21a6c34b825904ba06dc0da839f119e19b45cd8c3517ea29dc5a38b0308ba0c4426087aaa23320747e58ab3156e316c6118aed165a2e9456c8afb16ae0a5c14d896507aa0f4434d825904ba06dc0da81b9073e16fc46789bf151e175488c89551ee5446609f9118a34f27bc4d0881d0bf61c4c4bd8d310dfa400c040814315662adc5588c5b1846319c5768b2d174a316456c8afb166e0a5c14d896507aa0f4434d8697036e06d40dc82fb073e0e742e1865715d2469c88ccfdd22561e2c4349118a34f050c46f895522a63d847b582c9081146965fa8a77168e22e4003845d067e17cc6bec1e900a12ba61388a271afa2ba28d1d19f1a1e209c8d0c873115d467e45988b11066209c8cec8770e4946664ab9199166e102478f919b866216e28ccc84d16562ccc6338bed175e2eac83a49a18bf626848c6c4530e2646328cbd1371a1e4656413919390e222ba89bc8b3116220cc41388750e4941d63fe87e70d361c942e085c310ee05447f849a18bf644dc83a89a0a3232cb45d28da2a0eb) (q (ReplayFast.packedGroup 6 0x46c8c785270a4a0ac468f80331435406610989351276230422489ef14ce2a1e54385bc8c83084c2248a670c823bbe2c480a11a492e164678eee95cf0c548534a8799aa14fc4e28dc113f21d044d648698a8a3492320cd41042624d449d88c111be361422489ef14ce04fc32084fb18fa01fc286903510d238242bd886d12ae353c7238ab3156e2ac462d8c2318ce2a1c57d8b37175e3cec16b8f1f219a1b1c0f481ed018e1f8432c83ad16462c9c61a8be117ea29dc5a38b8515ce22e4003845d0c0e09bc2e1830501e24062434c13f14ce34c437e819115662adc5588c5b1846319c5d28afb175e42e440e80f910d142e609f918f0ab621b479d895705ae07a40f690cd018e1f848c58fa11a22205c07a869aa06b190427d807f1a82084c09f8e4103213a4e42f84288c83350410989351276230446f8d85089227bc53386411b4a207407c886912fe23c46e089f90f66458c230845f0a7e164c2da4869827e34c437e808103162acc62d8ba50d363f742e185c110d244fa320cd41027e084c49a893b1182299c87c864112da257c6838e1790ba39da320ca67042611246a0813f126a24ec4608d8512fe385c07c8e930b7a16ec66a84ab095e23f43208dc09e8740945f74ca78df2217487c813f1b0a255c2148be517de2f8c62d8b7918ce2e9457f8abb18ca1a5c738818b14aa1f84653807314123e82749c0810316390642f8dd50851385e5338213089236962a285bc9a83084c2248a6713f52c862da8a9f87ba33541a9842293f7121c63e80a113e715f47e344878b7a16ec2c08cd4867f1a2c7a18d10843307ac0f481ed000e29cc53d8c4d184230c45a490351a89084e4f78a67042610f410c89fb067e13f489e89f315c2121c6d185bd0b7614746d284650f86120c6a5448794ce27bc109843d067e13f489e89f3090e37bc4b088d31a81121e5338213087a0cfc27e8ae1153e086489e89ef13e620544fd897f1c2e1c543e18d4b11a6251c4888927090e3f2c5598c5b15da2cb45d2829b052e445c1e8869b0e6e007c0e5825b04b20ebc55e8c491641121e1a68397072a121c878834b08ca002c2be817b1d51385e109843d14ce25fc19f84fd15c22a7c10c913d13de27cc4fd86f90b76369640a857d08ca217c233889117ca316c5768ba518b20a6c34d8a270e6e007c0e585c31d252d6e5f4889095c316142dd49f388c6117c2c089f2953f08645338213087a0cfc89e84fd13de24e44b0897f0de6050457044db99722aca19fc9fb0432084c21e89ef14ce136c720833f0b0a05946d28d250b763aa428f8c7c867f299c109843d09b6368c10c8e4113de20544fd833f14ce10f44bf8d0d0e021e7466f8be518b62cb48d3808522a2240c514837107a90cfe40a8def12c6230c42f889117ca2fbc62d8b7915da2e9462c8a9f05360a5c34b869b144e06dc0da81b904b6096432c8993184a30ac6248be117e229bc5a18b7f1172001c22e85d50be60cfc0f4806f029a014226dc9fb0432084c4f784db102a2d6c70b90b900fe064c5598c5b15da2cb45d2829707a21a5c28a80c50fc224748b4c271075e2b9c5f08b26a173084c8d34e1793de084c10c89fb14ce10f426d8b5b1b4a25fc40a87050f3a020463b4da5902a37bc4b188c31956216c4488be518b62bb45d28c5905360a5c34b8a25144e06dc0dc87e1018e282485c899296b727bc26d8219102a084c4fd8da522d2469c70b807f16b5385e3ce808103262acc55b8c5b18462bb45968ba517d20a6c14b83d10d2e22340dc825904ba247470b51a7887a299c27d85bb0b7a15f42c0846520de120c6b591aca2d31c14379879d010221740a0916889b7299c109843d09b626828d2c93922f3257c4bf44db843227ec4f78da522f2136c03f8193156e308c5f48811112a1e745adc6f910ba45ca26dc21913de45e44088da513f6084c21e8a6709f62a3c2da855b0afa1604232885f08ce136c44886f917ca2fbc0a08c5b16f22e9462c8aff15761a5c0c58ca70cae01cc66e8fa089b71e74040889317ca2fbc62d8b79174a2b7455d869b031617142e081390266001c5378c49157a2d6c0e68235045e124c26d4a8f9c2a38ec54790d2a2f3369410c87050de61e7404084e49b4b08644fd8213087a27bc533897f1bde258c655885f028220444488bef16f22aec88e818b09f6019466849fb842610f45338da501ee27ec89ec4fd231e16f488cc5811c293696109843d14ce39040818da392721c2c6bec96112fd27ee10c8213087a299c07b80fb127225844bf87050de61e7404084e5134316148c744e590ba0d0e0a08dd6866726b46b44219842610f44f78a67134224e4720821902060cca10cca6713de084c21e89a11272161469285bb09f631f427e851f09ca25b410c433394ce084c21e8e4113de0ccc27e87c10b7616f42be85810aae12042418f331b4a1df44fd433394ce084c21e8e4113de0ccc27d8343230a16ec6f7841b151f235c1c74343868601940408d3119a10d0e4d08939103a44b40a08a8f052e096412d829b037206d40db818b15662ac462d8c67165a2e9454b86970d36196488c897f1a62170c1a191a50be630d45918da307a60bec188838f16020cac6248a6f1afa001a88ccab318b62e9434d85bf1562319c5d78def118621b489e4a8f95da2bc462d8c2315662ea40c5869b0b7e) (ReplayFast.packedGroup 6 0x4c40a1813b000e29bc53b8c49186a2af45cd888509b20c541c78d1f11f60f1406f86e6910b03a407a85450f3e22545f78b7915ba2f9462d8ba5046608d432e8a2b039a22dc34887190cd91ace3cf889517d62fb46228bef16f22aec5f28c5b174a237c2c286b301f21a5c0c586550262030c7548f89076632741aa88fb09b216d400786e70022196409e8e9c8d67161454f879f112a2fac5f68c4517de2de455d8add17ca316c5d288df0b6612e485c8233046a079c0d985b50cba1a5c0c5865502623aa47c482f907be23ec8b382bb0dce353443f465d83661e7c44a8be518b631645ea80e301ea042415882bb04ee210439386b3201e287c4c381cd157a31245f88bbb11721c7432e88510fc91ace0f981f11ddd16d64838d008597084c6e78a870596337c6c285b501f2207449a893b1182237c22486b3097239cc09f857b110a062c7048cf315662adc558886d12ae316c6118c67174a31b456c8afb175e1a5c34d8a57076a3cec36386570b7e3f740f486491f061e0439b82349ce7337c6ee912d1a6205040c58ab3156e316c6118ba515b20ed47ee4cdf9a0e020469846b38d6615ec09f82131b9e36142da80f9103a0b2c543844903162acc55b8c5b18462e9462c8c6d0d2e2214704886d12ae196432b8ca794ae2c867c98a26910b04fc0c58ab318b62e9434d8d310dfa3fac2e089571ee51ace5438449126a24ec4608def1642156c1098dcf1b0a16d407c881d0596237c6ee8cdf225a34c403f84d9028221b43d0890b1fd6062c7bd8fed1ec22acc31c86b31e2d16d65438449059636942a28fc7094624d449d88c111be361410985b501c60fa41ef90e9110a164c2308507127e0d441c88099012627c43fe912a910b12e42248ddd1bde42e489683551a6201fc0a08fb70f42242c0c5805f156e23f461189af188627aa2dac4a30a8a11242da859308c2149c2928507056e0ac468f8833062e078a2dac4a30a8a11246f790b90afa141c23d847905620aec68f80db104e0a22165ca87126a24ec4608d851b9e084c87c879f112a2f9462d8ba50b6a221407c869705961a6a63ec07f032530be54f8fc6859703e43cf889517c6319c6328bef16f22aec56e8aff17ca316c576885f059604fc2bd818b05b2086c14d42cb889237746f782ca910b16d41098dcf21f211243cf889517c6319c6328bef16f22aec56e8aff17ca316c62c8ba5126a24ec4608d8510be22144b68c2f0d2e1a6c165813f0af6329a165c4b911be112485c807f04660ed411a818b03d2007c39b814102660b2c00386f914e6170c6888c4d1eca197460e8958985f12e480c90352172061c2bd8c2e910b16d425c82131b9e43e454384490f3e22545f78b7915762b745f28c5b18b236146ee8d07027e40d40c545b5842643e454384490f3e22545f78b79157636142da80f9090e16f42dd813f19aa062c255807f110930be61782d68b6b2a1c22485450b6a156c1098dcf1b0a24d449d88c121f231f44b6879f112a2fbc5bc8abb15ba2bfc5f28c5b18b22e9489e869b1ce604fc653d0df194d39ce66f857d0b0201fc26c8465031608d423381390266007c39b8e72a27b217c3cf901919be04fc6178e70a03301fc26c903498fb1e7c44a8bef16f22aec57f8be518b631645d28ddd027e15ec738885f18f92a1e49a893b118236146e78449042629ac4b5897721f21e7c42f8e9317ca2fbc5f48beb18b62de46118bed174a316457f8add15762ed45c98c45150e12e42d5913d01f21a5c34d86550b7e406409f857b1ce2062c16c825b04ba019404081eb03da3a043268a1f13ce17bc3068a3f0d8d406685c807f2032062a89ec85f0f3e44f409f857b1ce230bc34b818b018e1f8403f80731f421434662513d897242e403f90350d2e062c32a90198262050480c50d791f63e2285cccc5193a2a3281ac23303d607a47774a8790be2a1c09f857b1ce231f6617869b031616fc032808100fe221447d864c985f0b640f481eb01ea03a40038a7b18422d246174a878f3e337c03f8c7d01f21a5c0c586550262050454386e698fb337c26c879f00fe08cc0f481eb1dde062c0a0864118f940667c488fb0dcd3bbe07a80e9000e29ec6a0cc21169240da66fcc9d21ad31f62a2879f0b6615f42c0846518fe01fc26c8235036613c4543c5ef0c1a27be48586388c830f7c874817506aa3eda278c2b1057635343f688811921084e53389ef0426112449a893b118213c427e8a8689e3084c2248a671dde19046a08213126a24ec46088df1b0a11244f78a6719be4614389894912be23c40a8886d0af62a1c25c84f109f631f405090351f8e20742928e3901c6043408b800f0076406485c8781214e2eb45d18ba516f2319c62d8aff15ba2ebc5c782d905ae328c0f68fef0372087c4848ff0a17322cc6b487471359429e34b869b0cb2196c2e185c51d3940663de808d19e938e60d88d1f0052286a66fc6411a82084c2248a67203212e427d8c7d0a1a40d487c89351276230446f8d8519be38242bd885f1d26255c0a88be517de2fa45f18c5b16f2308c6338ba515fe2ed463282d90d8a1b1c52b81eb03d207b432c89c1186230dc6268be117e629cc5c488b9202e3ffc3034cdf9a1a1c04514879d010a054442e8cdf1c722fbc53c8b7903d22b7480b823514f606dc7685035814231f427d844914ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19470c808315020bd42d585af151a063c09881430c1a193432886e70dd61cfc3d68e72951b0ec45468ea906aa23ec0b5864d001e00c401b8d1e95032a0466a85a7040e2a7c68b82530e861eb40c787250262050c43d82f89503063c0988a810c1a193432886e70dd61cfc3b58e738fde1c9270cc4f9072e0e541f38c9f0afe16ca6d2d0f9126a24ec4608d8515662adc62d8c23174a2fa434b8429112a1954426885b0f3618343714d41a25e16ca420c54510820fa41ef90e917eb08145fa82f50b5609d463985310fe228525fac5b30afe160c23281d109163ccc3a089a69083210417a85ab04ea0adc1588d4d03a608e439287e71d5521062d9857f0b0611940e882bb056235343f682df0e4a1cf479944f1839e0ac2187c2cb126a24ec46088df1b0a373c22484f114d6190409f8841061e20745fa8d310dfa21b44ab8c2f0106063c7a28ab30be2446a617c4f90b7a16ec1f38cd509560e3a5fac44909e229ac1658bf5185e01947bf8083216130be22482cb09e229ac3208bf5061e36144208dcf126a24ec46088df0426207409f81891566316c5d286970d362ac46338b37156e308c57d8c590af625fc7048d41129221b46178f3b0cae124c7a285cd009a1d947c24bf594d624d449d88c1089213e477f85bd11ea0f9c1c7430f859613c4535893b089215146d28fc709f20bd429389f3061e01940418d3119e61942187c2cb09e2151453584491b4a3f1c17a852713e6190427c84b91b0a21042bd813f0426373c49a893b1182237c5fa8d310dfa0634485886d12ae2acc55b8f451e8e316c61185f10bea196c32b8659174a2ff46368c43214e344452a8817061d2fd609f8a6b226e22cc458886d12ae1ff4419818d1e8a2acc55885ef18b6319c5d28baf0d3641d42df864893e73e54123882705692106535844901c603e42a28da51f8e13e417a85270a4a2102320c48705ea14cc4f944f1859636147498bef16f22aec2788a1b01f232c46c28e9305962fbc5bc8abb09e2286c07c8935127623042248def0c8225fc86c80831f961be2320c93b1bde36147498be518b62e9487c82cb17de2de455d84f1143603e434b86550d362f8c6338c6517d2308c5c9885f0426373c49a88c111be11240c58141027204cc32086f921b21e6c2e285c31216001c31c8a7314fe31345f08b8317f2182445c89b3140a245452746418c823bfa50dc4490a8a16f47e384f905ea15f42938525027e063c07188418562073c50d44f19b0a3a4c5f18c6718ca2fa46118b9317de2de455d8aff17ca316c5d2885f21f2084c6e782cb126a24ec46088df089225ac4bb84f101f21a5c34d85bf108213e486c813f0af639c40c582d904b209740328019007e001c1ca8a7711f630d43268b9b214e17042e1866d13df25347b248418b7e195407c864100ca020c3268fcb0c1919060c5813102821b9c2f7860d0f3627ba278c97712d636147498be318ce31945f48c2317262ed45f78b7915762bfc5f28c5b178e217c87c82cb126a24ec4608dcf0892084c2a284f1027e15ec73882d9031e095c2bd885f01c603a415882b703a621043e787e90fce2fd4371864111f6183403280831aef13e41ca4bf584d215ec09f885f12ae43343638a5514ae1a2c32c876514123e4c8c587910e75190646f86e30bde18343cd86330b82170c7b2894d11723d8c5fa8a53186a282470c44f192ee25ac6c28e9317ca316c5d290f9059624d449d88c111be373c22490d909e2038c08890e90c821a6c01d85bf214e3b6c359c6150c9913c62a284f10b5616042be846503a20aec1588d4d0fda35da278c545089216cc17a8a8d07620d5447d8ea91436002c0e7817b09e11a062a28fc68cbb062c0988f8885970b2c49a893b1182237c6c28dcf0892084c32e8a6b19be3b9426c86810d66350607c881d03262acc5588ab518b6319c6208ba518b22cdc58c86970d362e1461786fd1c1130be40e89570286196478f88b91a822fda359ca6b126a24ec46084491bde16146174681889229ac2c48ee5126a24ec46088df1b0a373c10985451f8e16142bf8583142e119423c847b0d662a1c071811121d200ec3408d310dfa429c0a18f8f17591a06704919f02861a040c68ab318b62e948538cad104e21cc13b87fa950f347c158827307891ace2ad87fd100a205c15d82b501c643a4173803b115e22b469886fd0f02242c4ab8143031a2adc5588ab51846319c6208c43166e2e442da89eb080e18ec4d98f630752344232ec2cb08921acc32e807f1dc9197635982131b9e1e7c6c290f9112a2fbc5bc8abb059624d449d88c111be11247e6865c910b215c688465d8f3e22545f58bed188a2fbc5bc8abb15ba151477284d90b6a08cc11a865d03251ace1098dcf0f3e361487c889517d2308c5da8bef16f22b745f28c5b174a0b2c49a893b118211244b589770d660194040807f21b2221407c869b0b7e19342f7860d10b6050c4ab86c6910b151444284b90b56331413a8a8707d243a41a88390950f0ac415b81b31a9a1d24118872503ce1f9c8b848858a8a16cc1ca83970afe327a359c79f112a2fbc5bc8abb0d66064c07c85450f3e22545f58bed188a2fbc5bc8add11be038c44284b9046608d40d9865d056216d413a8cc4910b1e7c44a8bef16f22aec0c885450b6615fc2c1846508ce03a407a80e311be) (ReplayFast.packedGroup 6 0x9c68f8a87090f14ac158421f9d620c3c0cac1171b71041e1658935127623042248213020e0654320857b043e25b43898d0d0e0243e442f879b12ae0544445841797de2fa45f18b791846319c5a08bb518ca1b1c52b85ef135e392447e43eb86f635440d78e7303610f1608b800e86f704340ae81ac843f373c6c2844912760b2c0ca821f103a0dec08386410af6084c49a88c111be25fc7048cf3129221b420b848712160f140d781b101c60fac08685bd030612e417a803b0a1a429c5d48c2318da310c62f8a5714aa26cc4da8a07206e3a045a589ed17c21e54299cbc30e390f16109837b05960654224810712fe190449d821f1c1233cc20b84871216054443689490af636146e78065012a354404c80b5021a06b406b83c505ea14cc71c43c5903a16f42dd8cd50a7e12b40f28f330f023e547f987cf0be217d4688863b171e0f145c8448781461efc67a441790da373c6c2881d126a24ec46088df153e10a40d781b117ca038c086811718b6060c6848ba50076429a1bdc195020e11246174195859624d449d88c111be36146e78213032a25b43898d0d0e0243e43cf889517de2fa45f58b7918462fb458f8add1726311420b84d9121602142da8a290c7218ec4f589ed046a006c2f785f5135e261c47e832b06f60c4c5808b0718922f845378ac3202e28aa20bc2131b9e0b2c0ca871321f21c04686896d126a24ec4608d85089243641c4c1510f3e22545f18c6718ca2fa46118bb517de2de457f8be518b62f1c42e89570af61b143638a5714aa327c16c82d70cb6195c32c85f10bea127c5048d6d1a223e4c39d918a832b0b2c10984491b9e361449a893b020e06541c484871bba15ec56b8fc707d6105a56bc4a30a0e11842c944879b9e361449a82cb020e06541c48213127611242de85bb090e0fac2ad84178362105c0d649678e461f2a20bc13100a6019440e84d912fe3824679894910da060c64f80b51a6602648948781195a1f3c1f48233076a08d40f48d1287d32b5456b83c598b6310462c8c6b144e3e644c28f64871311242a2811b0b7a3f1c0d68e390a4a105c06b83c4832b041c1658935127623042248eff11ea259c6628533061e3f1c292819503620fa41c841958712065468f4c9f903a21b43cf888b17ca2fbc5f48be318b62de46118c6718b22bfc5da8c6505ae1b1452b825d0cb22c824b3c38f07ce16f2083c2cb126a24ec4608d850892084c535896b12ee43e442f810712ce2a7c0d781b1021a045c0078d0502c6017402f857b12ae23f444889af1b692a7e03280951aa2028c448810d0f36242c5f481ad184604c4682815d176a2e4c4ab91510d8a1a2c31d496789f2274454f421f8a8a046c0d881ad13a202546a880d701aa347c1588485064d041e535885f21f225dc4b582cb126a24ec46088df1b0a373c22482130f3e223c5f28bef17d6316c5bc8bed174a316457f8add188a041c10f84b90b5e327c4b385b5108201940368079035e06c46d2810d1ce7045c0b1800e92cf1124165897714d6217c109879f21f2223c5f78b7915fe2b7410f85af193e24d449d88c112ce01940d883e9021a045c1c88351001d327e25c811b036206b40328131046a06cc15d82b10fda095c06a82d71b6e0a242bd83b11c71087e10984491b9e361449a893b11820b2c535896b12ee43e4083885f0f3e223c5f58bed188a2fbc5bc8add15fe2f9462d8c59174a237c10f8c9f09b216d44208065010a01b403c8da50c1a193432885bf0e7e1a643e486551c331dac3714da58d2e196c32c8e9c993f084c2248d85126a24ec46088df059629ac4bb90f910be1e7c4478be518b62e945f78b7915fe2b746e7896b020e087c4b38065153f0e5c1f481b092cf112449a893b118225ac86c82131b9e36141658a6b12ee43e4083885f0f3e223c5f78b7915ba2f9462d8c5915da327c0a5814512ce2f845a58a9e993f112449a893b118225ac86c857b14d643e442f82130f3e223c5f78b7915ba2bfc5a08be518b6316446f8dcf1c360b5c16c903704b6096412e81e903da2d145a38e81189a30d450f8b0b164628141a283ad08010c3e0d781ad021a36da10fc79f0a8a046c2d981ad0362156c098806505ae0b6412b81ed056245f40d98fdd046a1364052410790be1e7c4478beb17da31145f48c2317262ed45f78b7915ba2bfc5f28c5b17aa237c0718107097206b40d8813100ca29e41da823502120b5c2bd90d91a0a05a42da8d5f1f02242c2e0821e820f217c3cf888f17d62fb46228be318ce31945f78b7915ba2bfc5f28c5b18b2237c083830f09b216d4420806d202e29ec53f8c2117c22d245fc9037117226d42bc8a0514a521061da8235037202c2187c85f0f3e223c5f78b7915fe2b7408380e317ca316c62c90d90af6210403281ab072e0e540988c9f05b20b5c28681eb03da0c3a420c57b10be1e7c4478bef16f22b745f28c5b18b221040a5901714f630845a48a9fa06e1314546c1eb046521063cf888f17de2de456e8aff17ca316c62c8a7905ae386c0f6825b061f09747408a26820f038c3cf85450b6606b40d8855b0262019402982d704ae041c15b82b1046a009c3a484d9001e078c06b83151a3d0b2e22482cb061e2104540c58905ea14cc2bf8fc69083084c6e7830f059624d449d88c11b0a1124535896b12ee210407c8da50326)) (q (ReplayFast.packedGroup 6 0x433432c8657180e2adc6118bcd15f62b646368ab318b63164576903505a6084c6f788c3126e235432487810f6232b470d911913e2207453e829b144e28240db8f9314e927c6867882713e2331288cc8e32231446e776903505a606144af912d11aa235c88d806500fe331c326839109c2183c1af511b820e0b4c81a8eed225a15ec09f818511ae24dc461894908f203ec0c48ab3156e2ac462d8c2318ce2bb45968c5915b22cdc4b2840708120e7c88d91171e3e0cc475b511b8656084c896838f097233141da911b225620747bd8297144a289c12e900f06763a02895d1370f6232b441389f0a237239488cc8b9121e2fc46248c10a1bf0cc41968eb69e3315ec4ab8f191ed543665cd866ca19f16f488c85baa1731b9c7db8ea90c1e16041ae4b4597062e246268be117e629cc5a28b111172001c22e8347073e28344a68661123d40d6083847901f6084c81a8eeca0eb20448b0503592921e7c42f902917de2fa45bc8c2315762ed46588def12c623540a0818b0d8e019404090198bde193280bc81111293fb62f786e69f9b30845be447985a611e449c88df195624f408382131dda25246f7895f11ea23cc09f857b10da3f3407b90071fda02040c48e4715662adc55a839b18b6308c6208f9d165a31b45c8881b07aa3d944678f54a00f450c88e4fed81ee15ec09f8fd300ca06245598ab71562316c6118c67165a31b457d8b3712ca295c52a82d908123e744d9849f0faa07a41a2881b200d3f4e3268391204e17741944fcd90da15ec09f8837115e22cc3c0876b1df61c843f787f30f96042407186ab022619340328f0d0312136455b8ab11846319c6368ad915f62cdc52a8235076a0b5c70d8407018a35b2084c2b30d5e00d40844eed85a625fa72dc2b305761abc29a867305110f1e70a85350b020f1a23cccab020e084c3cf902908f225fc5f780f71bde2de455d8cb088f3084c3cf8cab1272041c8148bef17d22de46118b4115fe2aec5da897f1bde3bb44af43438dce3e247db867308f10b4e083821314d629844b5879f10be0d0c07d8811111e2f945f78c5b16f22bb45d28c5915761a6c34b82d31f320a5c14d8a2504b209740da81b9140a2a3c0c5808100ce394672d85d4951f050409c917f0cd90b4e07d879f10be20444478bef16f22aec63e8e7317ca316c5d2869b0b7e45847288a8f05a605040c580810c9a194c3b687c90c421d0c39e8009001a04a415d42d390be20448b080fb0f3e223c5f78b79157631f45478be518b62e9434b8e731ca2195434d8aff1f9a251c49382d30102062c09886e70dd23edc3b9834b0c3d2a3e2d78a8e85a703ec408879f10be223c5f28c5b174a1a5c32a869b0b7e193430586530f921c8444086e902621cf43a18beb17da31145f78b7915fe316416982b51306231c12b89e3143e290416b4fcd81f631f446188d70caa03ec1cb83910b5e0d2c1698081031604c437386e90ee6187a169c6550b7e217c32686530c161f2439087270e861cf444082bb056a1ba40668257026204a4169801103d207b42ea8b7b189229bc5dd865f800e197c38e4e518f3e217c4478e5117dd3e5e03281929ddf275c5294e73917e22ec4a3434394d6217c109879f12d629840838939195624cc46f834301ee20544478be517de2f8c62d8b7918ce2bb462c8b5917920a5c14d8a27144a096412e81b50372260c502900f1f2622e40f68bf717f21da46108be1169229fc81b8007098a15e402784a08687217c3cf83431ce636d40a0889317de2fa45bc8c2316822bfc55d8bb51dda1c342434eed8282217c2bd89571ce232c43628f1b01721f840798fa09ce71e7c040915b11262fbc5f48beb16f2308c5f68b1f17263114243890b09b218e471cc9eb06fa17bc70cc9af1dd9121e64e90d3072a0e4481385ab198a0ca421181230066121a6dac60d0c9a194434e85d90b131b8c3b587c88687217c3cf806506861622684ca27144a260c64fc985201d162642f85890166183454f8e1300a602a400585dd004e192464f883b0d4220ac70c8724993f326415d82b30cde14d41444a9f8dce1bac34e866f0c921dac440458980ca0b2c79e915b193a162486990cf0b6622942118cc5004e14ac514ce130561162664e8f891f6e11e62be83c28597027c786860d022619cc37386e301aa042441d86a710561c943b5864882130adc35782b30a8217640f1410788920b2c0838109150225dc162c2c5032904261658107126a36146e78449042628a44bb87131a1a1c0477290f90f3e242c04284d908f222545f28bef17d2454462d8b79184603b45ea8add172608cc11a86390c763f4c08485f51f2e344223cc5891dca151408d86810b0a15fc2c1850708f211ec5434a298596041c49a8d851b9e11241098a29032a2b0c64f8a9f0132259c617c8732339259e45788b112ce212254fc4490596041c0ca8ac31b0a24d449d8a9f04261e846e78a29103a230446f8c2e953f23040c28a9e993f084c22482cb020e065456187a11b9e361449a8a29103a24ec46088df14d625ac54f8c2f985e22520cac1af032a06c2617c21f09b22fac5f68c450b6a2fa46118b9317de2de456e8be518b631640328233046a06e4561890b1fa602c2561c08d1abe36e4007810d03592a7e0b3837b035a045c007861921dd28a62a2811b036206b40b28db90052) (ReplayFast.packedGroup 6 0x2ae60838cb7127232ac49e8a7d05a6084c8e4897f11ea2ae471f808310da05042bd903512ae06447238ab715620e746118c6718da2bec59b8baf14ae295479d8f1f08121b144d98a07065e19ac1008b9b186a2b2a71fc4f9071e220c23f85bc957324e48e4897f11e632dc46f8cab127a29f4169810704263bb455c87bf1c7e368635388b2957321b40a0857b206a470c6d08065112241443268bef0b7e2de489e8ab8a39332dc2bd8213127a29f44368107195624e40a082d314d625ac20b902911221e6c6d08eec882f255c20b4da1a38601a403289570af621b40a08801101a472436385ef1f06414452b8da1205147264ab857b02822ebc5dc8c6716f22f8c5a08aff20523c7c79d87851f09470e4ab857b10da05040c88dd71cee2adc55887850f2220046118c6715f62cdc79d8f1f08120cbc7c24eed89f20d3477688fb072932de6558939127a29f40a082d3020e084c4b0897f14d6217c65b879b20522fbc5bc8aff1576470c0418dd6a38713e464e838f072a220c18d847f00ca4034452818b0ab6038c07b82d704ae0ac265bc85f0282470c03291c7078e32dc2d591c50ca2193412386a70d560aea8e3c0f7102a39d47e54cb790be0f1c2d9855b0b0215f423281d10bce09540f3878105b232dc81451c390be05040c88dd71cee2adc3c087fd102a308c1e38afb238616ac8e2864920a21aac12182baa38b23ec30a8f890846035c0bd51c38b66156c2c0857d1e7611940f39164973331245cc51c18a3e0f0a8ded137232a3e528d7c81d15662adc62d8c2315da2e9462c8bcd052e0a6c34d8a2704b2097439b801f1f262bf472f85f90f1221ac8b7c1f70ed1456e3cd8894a27f020c07d879b032644c66ea90289ccb1e6c6eb4a7d94fa0b4c0838e65027e15ec89880fb235e25fc4a4818512be230c46b913f010606345598ab118b6319c5968b3712ca445c78f8407081211741cf83311d6944fe27c8cd10b760e3c255906ca263041c732857b027e29f41698213127232ac4af897f14d6217c3cd915b205201940418bef09f22de41cb8aff15760b6465881e701ee345c81f913e9ccb29f416981070426258c4bf8a6b14c21e6c8148be517de316c5bc8ba5157646f407d88111ce61a5c32a913109f246fc8e086e30dce05bc79b800f072e0e540198e3b1cca45ba8e0c61f0ee61dec3b686e9227605bc00751bf811e0d2c1ca51bd8426258c4bf8a6b14fa1e6c8148be918462e4c5f78b7915760b4c0838939195624cc8de8083121606440c9863b0c7204c407180f70b7e17bc37383430ce619bc3508355001e073c72d51bd89f232741c783951106121479b867302de1b9c374861711020af48ddc7210f8929f6169810714fa25ac0c28963126e235465590750f7e22c48bfc6db0c9129f60838a7d22fe46bc4bf51b9903a2acc55b8c5b18462bb45968afb052e0a6c88b83d505b2096412e82ff236f397c0fb8afca35f29ac530907590be41d28d6c81123533d0c44851a78f7e44dc45988b10fce1b7442487450c95467642f918f902245ca8bfc10714fa03ec169897f14d6298442f88111ce622445f28bef18b62de45968ba515761a6c34b85bf0caa45fc0c7813119b642e28bfc4f9069a0e5c1ca865311ae0d2c71d87ad042e345c242913f80660ca253ec2d3020e084c49e8939195625fc46f860d14d62a7c42f813114fa15ec77690351ee6019403a806920a219342df913d17fe22e45fc8be114fe001c05a839d02f20f4402e8b2b165a23f46338c5b135e2cdc6328be5187a294c200888f143a0da41b689e497ff260c180890707aa23445978c4117fd44f6034807501ce001c8148a7f17ca2f8462d8bf917fa22e4895c9830602241c4684f738c1a3dcc54f511b8602241c1e7837906560fcc47e89af14ad3dce7b98a7ca06b0e7c502894d14aa1c4420350078c9a19cc76d4f738af604c442f8e771bae06443fe8801102a20343c29051156e2ac438e8edb1c26308c6338bbf016a035457d8b37186a0adc73882d915c63854137848d073638d47c24eed89f20d347e983970ca219341a783510f5a177410b8329090a345a53ec17502de003c76d89ab8bba193223cc39f07a10b4e7768949206a041c23c80fb05a6084c4d580810f4229f40a0886d03162acc5588ab518b6319c6208ba5175e2e4486686c72002196c32b85f10bea3f7468887fd1eaa22bc4598f731d771dac39387ca94fb02044a480fb030a44b446188d7027e15ec6588e4715662adc5588ab5073e0e6c62d8c2318ce31045968ad9166e2e442048f2111722fcc5fb8c4d18422c2c5a48a7d222e3c7c22e4a7d86560e3c25c823303d607a41a249ab9dda24844a4810708f203ec109911b028221b44d5807f18fa3d147a38ab70cb2308c56c8c4314fa37bc46088df200d29f626c83b50bde230c46a86490f0208cc0f4908f13e129d64d889ea93e322e43038ebb17e526ae88d8eed124240d423c82d3020e084c4f88065198e33d466284ed0f621e946568a7507de22ec73989ab0a6e284c68e8a3c94eb37bc4b088d511ae19341c8834b0c4127c688d886d028211e477689211292041c07d818b156e2ac46118c6715f62cdc5d786c713e215ec1f78f3b0812237c0f581e903da181c1a28b8917c22c424f8c479223621b40a08eed1292041c07d818b1562319c5d786c70bde))) (q (q (ReplayFast.packedGroup 6 0x31946228841155206b407186970caa3b445ac900111fe3f6c3734ed197ca316c5d280e30d2e1954032810b03b636dc02c890b22a21b9a554c79f1022217c4478be518b631645f78b7915fe2b745f18c6718ca2fac5f68c4510822fa46118b93174a2bb403281311c362aa408190370d2e2d645128297168e031c48c87df200230d486c4aa98f3e204442f888f17de2de457f8add00ca04c470d805317ca316c5ea8c5917c6319c6328beb17da31144208be918462e4c5da8aa90af60b6416b81ed23ba0e264088388955304c40328d0502d2004404b900109b2242c2da8235076a27b44c28aa91f01210603280a5011a357c26c800f0b6a08cc11a83b503d63b440d681db211e2102768c0b50262056c0ae857b12ae0b5c7b28a55037235b22e3c5bd04860ac2084c2d30212477c768893911be32ac49e8107042615ec8f18a6b0b8e06bc0d8813101c61ab408e8119021e421445788b3001e21343da8f9502c6016c02e87cf12ae38fc4859035157212e472d8c67166e319478f8a570b723e4c5968c5b187a27b272dcb2b187616e459ac9b513d52ae62de8d17090207922e3d1df0af6274404a8d51121602d408781ad0262057406c895710da40d472d91e50ffa334c55c875318c6317c62b8b791846319c59a8b411802319478f84071e36102452a85b9065e281c07e83c91d02001c78c88d114f6171c6108ec2a3cb1abc45987b50bd5396e41b8e5aa3c70b4c08491df0af6084c49e8ed11956041c42f879b23c606bc0d880e3023a04640878815001e223c0b18be517c6255c62d8c6715da31646328297144e289452b825d140a3e4a8f1c79b10be477c2bd8d51021e06b4098815d206a255c59087fd102a396a590c88b17ca2fa45f18c5b1846319c62c8bb518ca1b1452b8a550fbe2c828f0cc67135e319452b51dfa30a04640878d0523a335440d75185836206b40ad8d509da324e405181b123c204640878615001d087617d803882130b4c109893d1272237c084810716b229ac8e8857b230a25244af886d02a2477c3d091d70ffa1ab46698ab9036206b43a98c6318ae3164032805303062de46338c5b016a2bd457f8add18ca30f470d82d705b2096c12e81e91d023b4414d81b9043a3d9448289ec9da303f41348007046a29ec2688ed0a3bf23cc6fe91e1011a357c007810f035a03648ef86a7112e3b8a8efd1df116547860d886ab0c99477e0468d5f0c8a003c08786aea22702947e94109a3a232ac169811d036206b40848a6b106e22bc4598e5b195a190c32287ef19310426169811d036206b4029813100ca084c49e91d10af632ac49c879f10be477c0528d5f222613640078949016a036406a81090ffa20ec415888f0e4a2fbc5f1875316f2319c5a08aff15ba319478f82d7046a35b452a51df90be1e7c08e81b1035a014c09880650af6396c3fe883b1056223c3e6872517ca2fbc5f48be30ea6316c5bc8c2318ce316457f8add176a319470d82d705b2079c8ed91dd82ba36dc00784d90022289c5548234a3b7217c2bd89570bd2295c36389af0bde1dfa72dc05323b2060c007802700560acc35787f71cb5476606c80d50d5e2b4c3a682b2a227014c098811d1abe003c0ae80d901aa255c08487fd10761a9c415888f0e4a2fbc88986110ede2de447e8b411c91474608382d312722584109893d11be47445ac8a6b2309475e45788b30ed61f2c8eac7211df5474e45786af0fde1a125acc79f10be20544478be517de2f8c5f58c5b16f2319c5f68c5915ba2d645e48c45144e28944c18985140e28148078f63117207b45f88bf70ed231246108c11169240dc2628579076a27ac250836d0c56243a8e8c11d078e06c40d6815b1a0a36dc01382bb056220ac144846108c615f428385b2a39f217c8b050bd926e37bc4bf4a8f81f6204c42f889117ca316c5d286970d362f8c6338bc917de2de455d8c5915da3e6414b829b144e289412c825d0e6e007c4c38a05151e3d8c72f884b15fa062c0fb80430ed117464f8860717062e246268be114e62c440038345036a174417f80229da73b4c584465f96922d2c6108be114f62f0c32f4c9f8f3631da0fcc57b027e237c0c48ab3156e2ad462d8c2318822cb462c8c6d15f62c642dc911b144e289416c81f9193d34be69790bc8b131a9c2c48648a39332741c7839511060c6c452458990761a842c4519181f606345598c5b2321411e27c85bd0a3a03ec86785810aae119c24091af0316019412a8d17208e1dc41a582168b9b17347c151ada19e0bd42be85351f8d3bb6842863a9ccb16042be82f508ca150c2de4acb828221747324ab999a61d4c6844a7d828221748d642d394fa2ae408380fb02820b4c4368acb19f63bb44bf89491242251c1f788c311aa235c8e491ad239a020c78ec18d1e8a3d1c55985f30be217d432d865718b634447968ba51e3947363df88b12302472e3b98648a39313e48e1c38f083616ea776cacb19f629f44368ab9020e03ec0a091ad14d52b2e53e886d1572041c07d814105a6084c45d8e7314c228c44bf8e3f129237bc4798acb196e020c485818d1e8a3d1c5598ab50be217d432d865718b631046888ba517221a6c31d87fd210932de3df88b3106244a2565c57b10da03ec0a0818f22c22adc558880b1026308c6338c6d15f62cdc5d78a571ce23c6c36289b32315) (ReplayFast.packedGroup 6 0x28c6408885f00ca02246a880a303b6242c3cd81ad230a222c098815d17ca2fbc4ab8c5b16f23fcc62c8b410be23c7c775496793a206bc4b381b08b470a6c16c821b1751025e1698097035e06c40848107155237d42d18cfb14623bde8da91789463168c67d809705a606bc0d88aa91af9168e16980970362041c08481af019a37d4096803114622aa41098e73103a210486c897f1242107c1f786e10dbe22bc45885a30c9937d61098a31012e0b4c0d781b11552042408381db02c247740b14c3b8f021e7c4594ad79ec63d9461f89ea95ab01e417f914e9463025c16981af03622aa40668109020e2b54096802f15ae28c41c84ad785a6025c0d88107021206bc0668ad5025a00bc0048aa91ce62b5a20cc5bb08320e32575c29705ae36a45754b458b760e34255835e93ef170c4fb8f9895af25fc668839109c20d7c20e4ad5812e0b4c0d781b112ce041a554c0e302120b4c083821314d629843cf885f1022223c5f28bef17c62fac62d8b7918ce2fb45768b2d174a31645a08c65188a2aa426c85b50b9e43640ed45cf9022217c098816102c615ec4ab847908123d9434d85cf1e312aa673980cd01c6259c0968297144a0024017825714060e441cb84a50b5616bc662835f082614c24b3c1db022a01741c8902711ae0ca2420cfc70b7611dc2ab84630a0d17460da829a87d317d431c42c18d363fa431d42af90ba34b204bc06502120b4c083821310820b043d082af19f6237c04b81030ba2242c6999155035a04c4029800f0022259c8d9886d07d2454444691d7147634747e387530ab63f745d68ba516f2316c57f8b8f1a160b6431d81e91fdd259e48584d902061e840b48ad70a8614dc8af914f08ca0bf424685b916562cb46338c5b182a2b5458b8b8f076a08cc1be81e9168a182431c45d1812e04240838103055e33ec46f821305821e84420806505a636dc4bf80b51292257c4b0886d02a20fa477c91d7147634742de8753097233147ee850d175a125c5d443e98ffa204c8eb4097855e33ec42082d3042644d42a48fc7012e3b446be40978a9236dc04b8cc509da042c29382b7056220f40f142af85822104032810905a6041c10982af020617dc1f48d3323ca45544bf81ad0dc222bc45885a38e7a259a1f4c109020e39cc42082d31b6e17440d680d107d225fc4908f81128e235c44491c3070a168c21043e985a636dc109810900ca210416081071ce60abc081881d0ba206b406980b5011617dc3d0912d0af625fc4a4818511ae2aa425c8cc50a1a2ea41f4884d1c9a22c43b6861e975308cc11a81eb03d206dc0da8cc8955316f42dd838f095614742c945f7903a1e8442f8b59111e26c447f8be517d22fac62d8c2317da2bb462c8b93188a0a5c8f3863904b6097426285f71ded174657b815a855f041c084821305821e84420806505a637d448585d101c6076c01d8aa912fe25244908c3b128e21b48eb88c30ffa20cc41382af0e4a3f1c3a9855b175235be788869697532ea45d28c2318b631b45c78f650b8218ea61dc213020e25fc4a480e3121613643d09137225a06142bd8ad711860abc457884d10ea1f2c3938f6518ca319c61d8a751cb52aa610982c11bea242c26c87a100ca042442f8811111e2f9462d8c5923cd17461608df51a66084c48587a11082019408482d3020e06b409880531552003c0088027212a21b40c191d70ffa20cc41387250ea642e470a848d1ade3bac7f98c5f0be6174285ccfc7056215f41445095835a04c448584d90f4244dc0b4857b15ae385429a848d21721ff441987cb0ea635bc7758c6318b22de462d8b1f168230f41be84070b6a425285cc2b3115e1fcc1444df5820e0424739884105a636dc04b810b035a341457bd08f02b917466118bb517262ea4362863b0d163f72160c84100ca04241698107042602940468d5f09b2003c05a8af701c6076c1608cfb11be25fc4a4895f12c221b40a8857b15ae150c29b85d08cbf197c22e42c185a6357c046800f15ee034406981db019a038c052884100ca042408382131ce6207486c91e5217215ec4bf8949030a23546fa82c1109a393432188b08583207426c82c11ef63f6c8f34df58f0237d48bf897ea3cb207486c84d910da479416091e718c631645bc8c5b15ea2b7461e8297076a08cc4f6825b04ba07ac74051e7944a289c5038a051f2627ac6238b7915ba0ed411981eb1dd50b0640e84d9120e24044bf894923ce318c62b8b7918ce2bd456e8c65052e0a6c11981b905823d928f3c81d144a289c50289851172403c5fb83b518420fa45a48579206d47963c08df51166478e3f388490e3e3bea85cc9632171436626c879f10be2d6444789b1120240c27bccf7913d52bde1698d5f011a003c05a8213014a136442080650212041c0d681311a0a05742bd895710da2b5c8f1810321b233ec2a1853711be1746232848d0b722cac5968b2f18ce316c6208af7166e2ebc56a8a8b05b2102420383b503d20e7c2e886c6a3c7084c42082d3014a357c682808d001e0574083810923bb3b4486cce73211f3e044bf4fdb98c6315c5bc8c67163e31941bf83011ec93e0649083ee95af2b5c2de4ed1a26a152456bcad71f8d2106032810905a6041c1098a6b14c225ac3cf881110be223c5f28bef17d22f8c5f58c5b16f2308c6338bed174a316457f8add1726)) (q (ReplayFast.packedGroup 6 0x1dfe48580850c7227ac11985ef135e079c3bf45f789460adc15d852708f611921c4c2af19f6237c49e8937012e25dc083821301f60e244448d310dfa1e84040814110da062c5598ab718b6308c5d28bcd0bee26fe7ee89b303da17c43b445f7956a31045c88ab118ce2ebc04080fb11be201c40c89bf0bee255c7a38fe30d123d524dfc0810f4213644858f06911303ec2e7881317de473c5bc8abb18fa17de4448c9d0a8614dc8684389855e24f408380fb012e25dc10985490b7a3f1c25c855b07122adc6118ad915f62fa42e78d310dfa20e43d08081028221b411a82d70366095c15a45cf8f3e40a21c4cc7d19622b5a19fc06503150abe109809712ee041c15785cf067e0e2438987010f36217c408888b17ca2f8c62d8c6715da2e9462c8bc9137e46b4081829b052e1a6c2fb8a2704b209742e085c5130e3e4c72f8afd0be245ba4dfc79b10be222c5f18c6718ca15ec0a8895714aa281459046e189f216f21c4c33f0b9e0abc109809712ee041c07d8389151e207437e81410bee29d427c89bf0dc129d607d881d0bee3f2c55991af18b62cb488b46e189f2411c2dd45f7940a19647654389867e173c157809712ee041c10991ad15ee04fc37e886d2322019404184f90b7a16ec1ca84ab1c290cfe2e782af0426025c4bb896d020e1c1c49c870b0de61e6c42f9029238e05048d6857b082d0abe109809712ee041c2e787a10dc22d14389870110be20441578be517d6316c5f68aed174a31141c4833f020617dc14d869b16b218bc1128a74867f2fa46118b9317de2de456e8be518b62f543d08ad7121602148a880ef0f42433c56b84b9121602141da8233046a18ec0f48269067d2d161098107012e173c37087a1010203ec5a2881d0bee3fac37e814110da062c5598ab7156a316c6118c4115da2e9462c8bcd17220a6c14b8697144a40040dc825d0cb2403c8538f6303da17e43b44b458426041c04b85cf0dc203ec04087a112ee2bdc37e814110da46440c590cf15662adc55a84b918b6308c6208ba515b22bec58c8b91076a08cc70d900103d23f7440288170e3a2ef46268b0b068e2b5c485837c95ef41d489f8ad7a19e22242708e148dc31c1c38586f301022b2a2e7c097020e1c146988d0d0df203ec53e45cd800e3e7c62745c78eda1932096c5430a6e119204bc10905a6041c2e385cd025a33ec04b8ef72179142e7b189ea883f22cc457841990e23e52124c97f11e6193204bc12d19f6237c2e68109020e171c081809705a6084c03289d11aa2028c48580b522f221b420c8249058217042e190bd02a2255c285424990da019408187fd1026201c45982490b7a16ec2a185371cca11940a88957091a3fcc2dc85f50be22cb46888c5b171e18ea20cc79b210a1e2458a87fd147620c47ee8fc71746156c7328c6702a24662096c5cd0212041c2e38103012e0b4c1098e73103a173c0d781b1026203340968009002200bc57b8419121625fc4a48921128e230c370886d236a107c2dd84b915ae33dc4c28fe51fe226c47bc8bb695af1e6c65046e19292242c098881d02d21b842bd89bf09720bd42868b15168a22c47ca87cf19ee261456b886b1d0226d478f89eb1e922cda56bd03515ad2d162bd885f235632d48ad4b158f021e6c458441989f22d1420c4af785a6173c0d88107021206bc06685c7025a00b4018802f0012084c73985cd012e2bdc58a8df50f5a18843264df58c9642347914b15836206bc066812d005a00c40088009026220740818169234e15ec4df885f09c62bac12c825d162a1e044478be517de316c5bc8aed165a316457f829b222e289c16c8985236d2c563258f230c16085a57bc4f91fcd173e2e38109103a084c0838e730b9a040c04b82d300ca02244e88d510146242c4bf89491242251c46185cf019a034457b886d1f022c5465082c10b8237d47b2855b0b76108427190c29beb0b042e08c6518da319c6118ff9176a3fc2650c781210a478c4584b158f3645448ad4af78212041c2e68213012e0b4c4e880a312fe24844a388c31292242c6a880b500ca171c40e810312c615ec57b89bf049222c44268b1500ca12e412488b110e221d439287271fb628945038a0515ad2c5648587950f123d946348c6518b6319c5968c59162a0f545138a2505fe27845038f7506f92bde032881d10be1e6c8ad82c117c617047fd45cf835a46141f7815c8b9b042408385c70206025c169821314d629844b5885f102217340d781b1019a04b400880312116223c5f28be318b6319c5768c5917920a6c14b8f99144e289412c825d130e26145028afd1cbe3d8c0fb87690bde17e432645cd80ca27446a880a312161e6c8ad8be922a2308c0ae8b93035a18e40698fec8b8f025c08482d3042617342e78937226a152417a8fc70a4e14a42e381af0362038c0ed803b00b62aa43fe883d105a20e415587251e461d4c8be885f0f021eb46b78ced11152aa651e8ca10569171e04481db0b8d173e04b85cd235a041c16981091ce6173c0d781b103b6423c0b14a318ffa20444b3c7bf1165173e0448d5103b62bdc0d645cd812e04241698107042629ac530885f1022259c51881af036204c407181db007605840b1805f0af6255c828888b17ca2fbc5f48be318b62de46118c67165a2e945a08bb518ca1a5c34d86c70b9e295c32b85c30b99) (q (ReplayFast.packedGroup 6 0x1b9c70982ba89330cb41be41f9855e025c4bd897908a6113c4b7843d020e084c49e8939195612642be81f900ca020c4dfcf7f1b42194a0fcc7ab027e07e43c087bf121606345598ab715622ad42bd895710da316c6118c67188240d47a28b2d18da2cdc58c8b910bde446c204863b1eca172478c41f9916622c43fe8cd3109a1dcc0fc47ab883e334c3d4877f90ea22c22bec0e301ee20dc45988af0f7e1ed46448f94893324cc49c893d055e025c229843d027e25ec227896f020e084c24c857d00ca020c3bf885d19622adc5588c2318ce2fa45d7889311221e0482887ab1002324c2f78bbf016a1b1c3608c35129e244e5cd866a8eff01a403a808300ca237c09f860d20a2197c328864d0dc61ee43d685bf0d4e1aac42687250f9e1fcc2bd90350efe223c5f28beb18b62fb45968c451112001c53d8a7f18422f845a48bf9122616d445c4889873a0f423bfd035102a203415b8e1517fe123445c8f630b722fe45958b2d17c2319c62d8a7f166e319461e800714a60e7450e840106d2279a2bec499042624f404b84531272237c21e813f089e041c0c48ab1156a319c6208baf163215f442e8acb0efe39dc3c2879110021c745de8bbf1786313461a8be117062e6c5fc9175073e0e7445c866b120e0c043608379009e181a2bec499012e114c21e857d027e44c40c4457598b62cb41e84499842624f404b84531272237c157843d027e25ec227896f020e03cc073849900ca020c034800714e629ec53f8c4d18422f845c18b4917822fe42ba885d0f56224c5f28bef17d22fac62d8b7918462fb45968b41176a311448985b5111222e4303894f0d8d244e267836f098632cc22e48898b6a22e41cf894f0d8e10143b1836d13d51eae3c287912116414438e85d90c221f3c39245758106019446f813f0c1a414432f864d0dc616fc426857b206a44f224cc107012e114c07380f3042624f421e813f089e126426784c30f5621743bf81911cee1e143c88ab1100215d23d5c09708a610f409f857d1bb2041c04b84530afa113c10984990986133c49e843d101a200407380f3027e06446eb8ab110b215d6633871d166e2f0c5e08be118422d2c53d845d000e0e6c2b78e348933025c229843d027e15d43bf84991bb11dfe42e8dd68933084c2ba893d012e113c3bf8c23188616d4400880d020e114c079893911be10f409f81911bae2ac455a885918ce310438e8a97166e2c645c88bc1093230844858b7d1d5d1dfe04b8453087a04fc715465f8d3a401a24cc45301ce03cc21e813f089e1c745de8bc3178231345f08c2117062d2c53d8605000e37e419783c905fa014471a84990ade11722bac09708a610f409f85751c2e15f6109879b127224f4157809712f6114c227896f1ee6041a2bac2130f221e14083809708a6039c079893d1272237c21e813f089e20040c8871d15662ac455a8bc31782316c6338c4117c2308462c8b3716322fe453d80071bf20cbc18083c9080a0df445c89dd12262882157c09708a610f409f897b12f2113c4b78107042601fc26c82af0efe24f467d80fb223a2acc55b8c5b18462cb45d28ad915f60ed42be89650aea08cc11a8ba903d607a40db81b9036a0e7432f8a908aeb136403f813f01f6447455b8c2315b20ed455a8c4116322bec5598c5b174a2cb446f87810f421e642ba911f0c1a192432885bf005602a434c805320f915d63fe88a9109a1eac2ba85b88f57222416c457d827e152441c89bf115e08d442681b30af91dfe157809708a6084c22784d900fe10f409f897b12f2041c3bf80fb223a2acc55b8ab518b6308c6208aed165a2e9456c8b1912ca445c1da8a75103a1eac1e883d505360e7417f81b9223e24045444a75876a26fc119823503d611745a18b4b18922f8455e8bc3145629d434d4a8fa26e46546564a75900a205c38e49bf8f021e8461d88b10ffa20cc413869b0e4a16fc8e5477f855e025c2298213089e136403f843d027e25ec4bc81071272237c3bf911d15662adc55a8c5b184631045968ad916ae2c642dc81eb0aea0cb4119837d13b21282444c1eb0b7115f615a82570af91dfe09f80f7106e30ec4578e2d109a2b6457d823504d215f62bd82d6855f084c04b844f08a60abc21e44ed876a3fd411942af8f3e44420d1c2fd06fd06660f6885905b1025e1578cfb11be24f449b809712ee25b4083821303320e242ad8e6503461c4c686870110be1e6c4ab815109da040c409889317ca2f8c62d8c67174a31947ee89b314ad13b61c48e650ab644d42a482f50a52149c20b91391551068e1578199012e25dc1c48e650ab633ec46f893d126e041c10980fb034604fc6588ab3156e2ac462d8c2318ce2e9457d8b37175e13b469886fd10da255c79d82d70d8e1024026849b04ba17c485388191f0913b640991ce87133f1c2dd853705e9068e8d685490b7a3f1c17a85290a4e2aa43fe91cf107106661578cfb11be24c449e8937012e25dc4b6810704260e243898d0d0e021e7c42f889317ca2f8c62d8c67174a2f240cc8103102626fa0ccd1350a9212e47e3877f0bee06640d1810b03b604542be8ed109da0d443e6c329072115f62be835521a91dfe2a48fc70ab61e7c42f889317d62fb46228be318ce31945f48c2317262ed45f78b7915ba2bfc2f4883d105a1f34392877f15ae05448ed81e705b1) (ReplayFast.packedGroup 6 0x2d2c6108be114f62f0c00385f90e392e4e504839b0ae2146a53fc79b1126375c5f4813b1846001c5c98a7314fe18e46268be117062fe430489b317ca2fac62d8bed182e311455d89e3130622e25ddc6190c2e2eec0b686d5001e1abc0e785e505662f0613b872497772eec35786e910f61c940e985e51d46003a5ddc6730da2003c0e782bb0b4e385410382f8975f16140bb8f88974b183432f86e70d5e05b40b98b458bba003a1a1c93912be32ac49e8097020e13e41a18b45174a2c645c84ba58426041c40a8d2f22b52e4627c85890226048c79b910b001d2d1607180f70b122c663508aed907620ac89387248b1316241a8834f1c2a211615d82b7039e09cc007458989f2434c44181d105750d0e306834d0cbe19347e986e70bba0d440fcc16d001d0016083800503f224e44af8933127a025c1098ad90c1a0d0c35086a70b121b8c324887b0e7a211256cc4d90f3e242c0c98ab7156a308c6208ad917d2310c58c8233112a34b44f5837d101a200442b89b500963e1a1a1c4d90f3e237c3068343102a2d142acc559026206245598ab718b6308c5768b2d18b22b64621829b0b72289411985b503722df60f9900e8ab31bac826887b10fa223c3928be50e4e316c2ac8b2d16b326d42dc4b458b0a05dc754904d0732223c84d83d0868736d43068b4309b21e7c46f834307ff0ffc0c48ab3156e316c6118b2d15b22cdc11a81b305752d0e3518e130dcd2cde70a848d0b710ffe09886eb209a1b9c43d887d0caa1a8c34e87250c921c9c3a182bb1c2a12342dc8b2b165a319c62d8c1518ca2f9461e8abb111e16d44008f6321c6279c1ff857d943a294a1a1c17706861a8c373400583f2084c3cf893912be237c49e8cab012e041c59b8193156e2ad46118c4117d22e446968895109a1f4442b8815101a1c745de8bc1189a30845c18b7d000a1ff42be40058f3e04c40b68173001e00445378ebd000a18222bec57d0d461ba259bcdb50c1a3c340b68aff8ce61b9a0fcc10701ce03cc07b893912be24cc655893d012e084c0fc8aff14de04c459b883b0d4220ac392887d0dd12cde07b80f301ce29bc071834314621c8453ac2770cde2b4a537c79f1bb220344008a749463242c3cf8b210c7217bc31d84d901ce03cc07b8131027628c4375800722b621f45378be90e4a3124611872716f62b2c2eb4b2189b21e7c5c88b9718822de455a8be7163e2b740c88d2d112a0df4119813b0fa2215c4068b1b865a3e1a1a1c58502ee435c1a14aff81ee039c07980e311be18342c48a9106852bde58d8b3d18322aec56588b91ed62fdc1ba8c2107920bf45a484010ae21172565cc011636260c4838301170a2342548c4d90f3e2a446ec8895026204ec5f28beb0dce001c62d8bed0caa29fc60b8c4517c216d45fc88b915770e7c4a68f4e952313643cf880d100228c46eb819110ae2acc55b871d18b6308c5dd8c5915b2310c62482350b6a2af40e6900f1513261c5104a31900220343cf813102764134003889314de29ec5f78beb189230845bc8bed157a2f0456e8c450e3a08d44d981cd07e7261c4f343438b0a05dc1e383430b660aec1a9847b0a0d07e607b81f90f3e0fcc3fe883b0d4220ac6ec87250262185c37343f387e603dc07380f301c61e7c46f8a891bb2456c098813b17de2fa42be800716f2308c43d887d14de29cc56e8b930e4a31246268727157a2dec5c18ebd14621822544c79f101a200453a8131027615f4003884d14de29ec4498c4918422fbc5f48abd16f62f045bc8c230e3a2b745c98ebd14631d945184a758f3e375c0c88857156e2ad438e8c2318822f045dd8ad9172230846248a7b16fa2af40038ebd009a28c6119822f09a207322bec6e90dd619cc33788fb0c32185c00790d30e4a077415d43f38b0a05dc165cc9d1f1107e61658db4812f025c227845312f225ec1f981f900ca020c7bf86510ca622cc45887730e8a0abe3f3872483f30abc1f9809708a6041c0fc80fb087a04fc4bd8979042615f449b8cfb11be225c0c68ab318b62e9451887810f7e1ea4551884d1de528c644b88b311621ff468e87530ee63f7465b4897883e3d4c4128f948afb0abc1f9809708a6041c0fc80fb087a04fc4bd8979089e25bc1098e730afa06345598c5b174a225c518886d1de528c6518907b2399225e0c68ab318b62e943c088b311621ff4426869b0b7e1cac8e687890b86320c4aa8f1c8afb107c2be87bf1f2a1ea444b87e90dd21b8c02f861e8afb03ec09f88b1226e213443a88710af61c940c4872723710fce04b8453020e07e407d843d027e25ec227896f042632c45598ab715622ad462d8c2318ce31045968ba517fa2fa45d78b1914ea01940418a89126e33ec46f857d10ba40a43c087850f22422c8288a911e5a16fc2f789070602234436383cf13c20fcc1bb4a899022225434d85bf211529d6083809708a607e407d843d19622adc6118be912f6113c1098a7514fa33ec46f902910ba03ec6588ab118ce2ebc5598c5b174a04fc3c0879b0f0a1e445488a8922c12a4634a86c10b7e17bc3244a89956a310458c8ab318b62ff43448f2d120e0c0446889e106fd29d6083809708a607e407d843d19622adc6118be91566316c5d2897b12de084c8ce893719f615f681487810f36183489490510c9216fc3a687450d361a5440986550a92))))) (q (q (q (ReplayFast.packedGroup 6 0x28144c189851172403c5fb8c21169240dc26281f30465092e04b800508a6044c3858d3f126624f40838213023a3a940d68eb10f3e04c40b28db909b200446af80270056048c3fe890b10b6255c7f985f111162fbc5f48beb16f2308c5f68b1f16822ed45658c4506fa3c6c78f86c513da3a0433286631ed5048e15986af04ee25a2089c70b1a7e24e40b3895f035a04640878b430c32003a002c213127a24cc49c8097020e00144b6897712f61c1437983430c36216c1ff824b0d690016109893d1272025c002811312de25ac4b088f111ea216c0a186b50596048c70a88151ced048e27185830ab1044e002893d022610f40a18123102a4172091c00510b6084c49e8939000a044c227843d02862a4409187fd0d4e2f342be87530cbd048e089843d000a255c1098097127a24e4499844f12f2050c54888df1956041c09185ad1c2a169453b848d040e038c1928753139228c41958b3712262cf45a5491391be15f43d685bf1e6606cc489432581c60bc459e8b308247084c04b893d127224cc0a18a911956041c55d871f0e46269c50a8af70b6e15fc2c1846503a20aec245812306492bde04b8933020e0bd413a91589577255c0a188df15ee038c8a1818c956f273447e4a9190b61c32089c005127a041c08980f7102a064c55b8c2310b62d6a30dc2cb1c2a138c2c185ba85973f1c2de857f05e9044e08382cb000a084c49e8933195624e404b897f10b60ffc08987fd0d4e20ac5e68a150ea6186c0a1865f0afb18442be461b841216141e385b305ea09d4639824f0a62377c3b9841311f9044e42d83ff11be2a440a1861b01c6044c0918a7707820c945fa800e8c37186c55d85af0b4e38541038b3d05e22d2e17c824f0ed60a7c7994b3da3b22eec0be86af0012014c2f5873f04a52aee15b8abb04ee09cc342461b90b6050c4ab861b11be2e442d785a71c2a12341038a7716621d4c2be87ad139216fc79988fd03660cac4898b379002281c7758c6318ae31845bc8c6717da2c7c5a08c6517d61014527888b079227641bc4b3185e22eec35785bf0bb21c943e78277122629ee0d982b294ef06348a98b369227050c42d80f301ce29dc4d98913101a1e444458cc11dd5244e489871d18462efc5e18b5316ce30d45f08ae3169609ac5c98e8108ba133c17e847494ef039c07989570286216c53d8a7711162f945f48c5b1846316448987171dd529de4ab885b101a244c6118c6d1886293c8718a09140a287426789e308ba241c75a491392ae2ed459e8a770d8e1b1400385ff065e1c742028bbf073e30d44894a7b8f0a1e440c88ab3156e316c6118bfd18da44ac8078a4e94ef29ec6108b4914ee30d45cd895716622ed459e86c51e3619ac22e8bf9873e2f0617e83cc977725a43f7917097230adc57b82730f5a2c8676d8c928c3717bc47b88fb1e8a038c58c82bb056e2bdc0e782730c36003a58cc5af0b4e156470a4af785760adc0e98bc0952316141e385b305ea09d415a82b7039e08e4089824f14ff05c400743ff8e1a04c40a185851d523e241a98dab04ea09cc1e142cb800a084c49e8cab1272025c083885b04960b2c07b88151cea062a165c24b10b61ad427c8b910ffa1a9c5e6875304120b2c1ff857d0cbf1e6c4458be5082e316c2bb8c591dd515f63d6864887ff23ec3b6916511050b2e2c291c8849704c40a18585059500166558939127a025c083821312be001421e844f07fe092c1a1860d0cbe2eec37386a717f1092e58c83ff164215f41258bba8afb1a8c089812319061b9a125cb210afa1b9c3718abb026205b40b9884d05ca0bac2d68e150496003a2bec8df152238542d2848d040e1954485879b0afa29fc09886d71d56095c57b4a7f81ce03cc485904d14fd2a463398a91057621f40e786eb190705cc0074c3d8d562d0c3264b2191ee23ec30686190c2e2f345188a9115762b66089906495770aec35781d3039e17aa548cbcd0d4619bc15d8a6f83a61c92518c5ad1c2a16942acc207096d0ffe46f8abb07fe205407b84d90f3e15621ffcb1915760ffc56c80f301ce29bc0988a3110f61baa1ffcabb11be36d45a184d90f3e0ffc07980e715212aee3cf85ef0c1a242c5908638868703dc40a8c9e800b041c00283431272257c109893d1266025c4bf8abb0ffa1a843539127179a03dc64f860d0dce2fe6326816d1db52f3641d882b0e492aee5e68abb102a327c3068bbb974a197c37386ab19312aee55d86a30226048c0078173165b18643734abb979a237c5d28bbb17f215f437386e302da05cc172800f0bf3073c159457d8caa19cc337857d026205cc0c6800f1566073c62d82bb165a2cda2bec90b0f361bac826887d0e4a1c9c0e982bb0566385459b8257091a2cac5968c6718b62d8c60a8c6515662c5c5c78be5187a2e4c55d818d0c7218ec4458135100215f42fc845d099e30ee17e914e8afb242c2e582ff1ec60de44f183f90af92fe62c28177078e3aa437382b701be09d41e14bcd91be038c07b8ba50f36242c5dd8bcd026205dc0b68173001e073c15d82b31c2a095c172848d0dc6195457bc0e701e6375c0c88dd90fa2215c559880d0e3a2bdc62d8bc3099e2d945f08b9323052f3648580e701e603dc07188df0dd64134373887b10fa195439281d3057629fc1e34af795ee308c5b38c4317263a044f645f99692) (ReplayFast.packedGroup 6 0x40b45b78d67213236fc7578eb51a6a3b9427681ed1366300c783c62b0ed134d640490a28daf1c2c6ee8ed1106e34d40d88c09035a1b5c69986ef0d5d3bde6c28b2d1ded3c0604481ae9df314cc7b18fbd19b12cb649c895f16593bde49e884d1a6a1c2c768886510d63b92779c9ed1f2627aa772d04916e2362c5b78d6721323abc75a8ecb0e393b460d881ad012a309a765c4d71d8e2a0c03784ec9d8f06d403d82349d6b0e7407583d09d5f261440d8a269a6b3774385811d106e06c460481ad115e34a45b8910d205a24e44b58d349bbb377404b4ea184b2344a74ac1ed0be226cc5aa4ddd927a377408e8e8b8ada217c40a8e759b3a2242596c70b165a24e2732c81510be41245b78b75197242646ca829b052e223c12e879d0f061e3c719cce1157a0ffc1ea44d189a238b60db82349bbb1c2c6ee81ac8bd7185c2f58721110138ae28c826e9c3729b44bf4e1789a6167a707c0090016060a6eec13110be1c2c49e8d85021215b46ee8e0f1a0a255c8248b6d16ea36a46d78e5d1ae2365477082d908121b1c3628a571126127402585f10fc21e743c78f849c1f002c0d88d511b6e1e74703c4d3207937762b6813110be05746138169002241245b78b6d16ea42646d48d951dc236846ee8df99aa206c26eec2d90f3a06640f4888f1b470b1c40688011d8536861ce80b907a1366e625808d0d6724e435586b29b070bfc1ea47cda04e1f326b2c70b181d356e1cf8e9c965b1a8c08c8c4b184e2cb269ac15d00ca1bbc6db86af1216135436a8d2f86fa38644f54d298ad213ba685c4d709aa274469f495592aa10220adc1b1035a056c6db4cf98f5222c265bc39b073e3ada65acfcd1d9d328e38f87210e7e3bec4554ca1973e2c9a64dca8319132e843354c6797e218045f64c5b916622bc3f78d0e989b015c86d4c15993a0e42377c05318291a7e377860f0d3d312e08c810f001d31262998c371381310616b82d904b2096c0f58cc8986b01940d84c3388120df48868b3a984f058c0ae800e984733345418cd914161c72610c85f1121306e39a85d68ce31bbc37186eb0ce63c343384c198326064407380f302720b1a60bcadd1a952fee4598bfb11613056015800e981f06b40d8816302ba30366af800e981306b40d8815d1b6d301e07881b50312136c14d4aa784b62a9a602d1831d9e14cc6f88809140e260c50f4aa794122a9a601c78d180326cc4f54bfd8a663b0c66c8307058d2fee43a8cd28d3f1b9c337869f0f5a192a46ec03711b92fde02e83948ce31b5436b8671193619323d6c7b90f5a1c92338c05d0c1e19c43b7c5db0c9919c633786711182194432688fd0bb21dbc39240a18b7602847e3499f863a267c2454bf38f6e41825f0cfa514c12f0e4798bf69723135c5e14b6b821a2e425adc2a316b52d865b58b60958b2dac5624b0996d62c22594cb6b16512b465b58ad08a672f842994b9f97c22e7a5c4cbe117112dfe5f08b7e959f2f845674b9d98422e725c3cc21170d2c166108b04964b30845924b0f98422c3a5f8cc351e012d3e61a8b4e88bb30d422e4bed986a38ca5ebcc3518652f5661a8c26960730d45814b0d986a2c325b2cc4d16c92d1e6268b46800f31340034b79989a312a5b1cc4916c5032e5bc80ca80472de40114af596f22bd23f2cbed0fc901465f6805097572fb45d54bb797da2eda579cbed15e52f3e6118bce96d3308c5b44a8b98462a2a5e2cc4117892d566208b549537310454d4a9798822a5a0c0cc410301247e62d891e91a3316c4684b5798b62d5a39dcc5b0e75146e62d851a88eb316c23a4a9398b62a4a5e4cc6717912efe6338bbe96a3319c5a84a9d98ce2a72539cc6714e5247e60b891e979f306448f4bcb9836247a5e4cc15123d23be60688ee978f303c4774bc5981223ba5dfcc0711dd23465fe88d0977b300c4684b69980223425b3cc0511a122e65fd88b896cb2fcc45c4b6397e222e23f2cbd70fc92d5e5ea87e48ed32f3c3b44b5597961da25a8cbc90ed11cee5e3873a8e3b2f1438e4b4f977e1c725a3cbbd0e39146e5b2851a954f2da428d4aa596ce146a54ecb630a3512865ab84a095372d542504475969e11d254bcb5108e911765a3845c81972a9c0654a93954a032a028ca9d00a12a2e54d805094e72a5c02840239526008a0c0ca8b0045001e539800682ff0604006817e98ff0fe48824c6589ae3e8a62cc8bb23912fde8e2860c97eb1c8c6c14beb8f3e366a5e1c0811f612eee37c8e94976b01ac7634b9392ae3eca5c8c4371f912d6e14f8e8a96a7342c0b24b4b8f02328a561cac303292d262168c7e968710fc6d14b418106440259ec0fb1f712cde42f8d5a966334347034b1f8f36421257bc1411ac92b7683490e495af15ac6944acb827e3d5a55dc85b1c41212e3cf884a9523135c69a4a8f94c6225a3d5c6f10f5529de37b8a8e946310d456b421f8886087a187c443061d1906217864093f710bc4fd4227844e43124e4c6f91c11269e52d8cf8888311047724969823a1bd2489c70512fd1ad62198ddc8ccb10e4837465f88623fda2acc10b1d45138e1478e0e87ff00747ef43258efa3a82125c5851d51044e37386e910fa187a002c24b012e0014229870b1a7e0d0c089893911be24f4192821286873a940878d50864b216c40a879f111a2f945f78c5b16f2316456e8a25144e)) (q (ReplayFast.packedGroup 6 0x24f27a7c0fd0ba1383649c8a27144a237c5028a091cd622e446588c50c7517ee2fd8d8497af0e5c18b8db88bf706642fd81990e1604641a1879d0ad62f5c26990410b3e059c8d28b6f16da2dc45ba8a591ace36bc6c58d951b3604740d64d9b810a1e7411a8233102a200c76381b70372223c42b85331d8628945218a09230607bc78f832d058e03042014bd78e1604641a1879d127a39a45ba8d9517ae047440a888f10b62cb25ebc70b02323ac25e8c52b078506660cc870b023234fc032800496870464087870b1b6e34fa54bc50507290d0e1a18d3e9007200c856480f8372203c14d41998e16066449e893914da35f20ccc70b0232342c3cd893d127241044af8e1a82331c2c08c8d9b03311b5e5e887a28333046454b80970e16066453287bd122646947838d85129233d443681510dae3b94051419982321c2c0cc8f1093572004851419982321c2c5a1870b0ada217c54b81191356303c0d881ad15ee255c7078065011a029400784d3016a167c5b68b711b5236bc6b88d8b1dc206642048f1f14ae096c12e88eb18921e4c5d449ab8e1615b442f8119152e24f46c289391cd22db45b88da91b5e35c46c589ab00ca02340528d5f001e134c05a8bd702a2255c7a88ee103323c7c78d8a071ada383411a4bd792721c2c613860d12be2a7a4d5ce6916da35c46d48b6f2132237c2b6885f035604c44d58ee103320b644ab8f510a3236840f58a57140e09bc4e08bd715c52a5e04b8119153a2a5a6b2c9511fc12a5e38581191e22046454b8a9d8e16366a54bc1190e162d0c3858119153a3d3c49e8a9700ca135c2b6859b16e2362c1da8d5f011a003c05a8b6d1cba2dbc6b38d851a6a3abc5a78b9b1aca21b40a88957206a19ac3624a978e1606ac26b81190ada166c5b68e5d152e1e04098870b127226ac328886d12ae30162f786c6952f1c2c08c8a9d1e9e06ac26b856d0b362dc46c58b6d1ae236bc6d48b6f1ace4264098870b1b0a24e469a8eaf11be3ad44d5886d12ae0b6481a8a571e363d943b381eb1f262ea4602830b04362a5a4d5cc270c1a26aa7a7c837181e06c40d6808d0146357c0c180d901aa1abc15982b70bb23d2624081e2953b2a7404b4f1d9412295254ec119153a3c1c536893c9e333d8c48d83d09e2306c40d68d5f1a093c1e4898cab1bdd1dbe3b781849d970e7c5084b43814606c254ec09716862a7274ac95702a215ec42f904916da36a46d78d711dc20b6420384091e363d4452b87e30ece012c1cf849b142208045688c549bbb09bc3038b8715c92d0e4ab81510e1615ec42f8119127a361449c8cab14da237c489859d11e623d45b78b6d16e2444c84c8d671b5236bc6b884d51e3e3b8416c84071e363d4452b85b90fc61d9c740826907923bac54b880d16992a7608c811e851f1774613411f927a24e4536895f122504666ee811f023229945a14119812e047c385828f023a04646258d051e023a54596828e8b930e8c54e428f8e16377408f9185051e172474ac93d10da15b426b87a10b362dbc5b68b711ace36a46c58e951d5e34d438e8ecb1da3051c276c25905ad0a3e6c2870b023e05a40d580651bba3b443d084d70b9215b42cd8b711b163b1c26b856d0b362dc46c58235037208cc0f584d1076a2dbc6b38b6d127a34d4775853309da0a3c8c18a0907422a722e4c70b106e056c8ef81b1035a34cc3778d0502d21abc01389330d0a1fdc159411f812e37742e48a650e163c4408e8119021e047c6258f070f8242946a88f01105e016c1298f2309ee0792783c70b1e0d3c466c28ddd0b921c2c53291a512ae0544436857b1e2242940d88cd313a2390c3a98b6d1b5236bc6b882d908123c7c52b804b066208044e08ad118713c466ee85c90dae1c2c5328f07a34a255c77bc15110da3b962bd893d1272390c46f8b6f16da32e484c8d671b5235c475a8d3505b2295c0f4876703d627046248c310372206c00380fd05351b5e3858a65234a20dc0d881ad1166014c65590028b9b21c468745c98b92025a2d1caeb04b609645b78b6d16e232e46d48d8b0b45172636b895702a221b42bd870b0b921e043d087890f2a17340d881af01c60474625805b209200ec7918b6f16da06cc65c8da91b5e35c414882d908123d443f1849b1f0917364ab815110da15ec03289d1121613546948c3316da0cbc1968da91ae20b5c16c8f510fc63e122e4c6d712ae0544436857b1dee038c08e811f1896412401d8b6f16da2dcc84c8da91b5e35c416b82d9080e3c6c2048f511fc2295c3f182590ece0e7c24d85cd1f0a0804564800716ca1724482830d199e2da22e6d04916e2362c26b8ee51d8e17345084ef78dae37743858d8512ae05442bd8ef7036201944e8890b09aa34a45b68b711b5e44341bf82ff0602452a77bc95702a221b42bd84d70b3e2db45b88da91b5e35c46c582d705b2101c78d84091ea23f843f181e903d60e7477b8ec7175233340428b1106893bde26b859f16da36a416b8257106e3e84159807b0366319236bc70b1da21e8436b4ed19da204646258c271e011b5e36b8d848baf135c2cd8b711b163a348168ec713da27ac6018985130626c473c894d0bad1b5e59686d69dcb41245b78cb920363b92647cf0707691b5e49e870b1da21b5c77b8f108baf33645bf8b890bae323a788c57b09ae167c5b88d8b1d8e) (ReplayFast.packedGroup 6 0x442c449904b22b5442e5f28bef213236fc7ac859d0b42063c26584bf026e0b1c8888ecea097205488587fd10aa419454180b5026e003c0c781cf1ba60aec1598b7304ea16848258550a2631e6c88980e701e6216c4498dd717ca2fbc5f4813d1ace36fc7568a83199a16742d08b81099612fc8c18513144a44ae40685351d79446e4278855101a14d48328ec315063f3409e8ebd1d8a0642889c79b193e064c8108ab31ba642645b98be90b42224c26584bf10aa419473591118a1e0f42872c10f07860424379893d1f7b1e6c888806b00ee439444a8bef1b7e3fe47de8fb0a1cb43940738a83199a41947d888551f5143964008143031e3fe46e98bef16e6224c42a90e4a223050c6eb8dd903221f4442a8dd316e64392882c4e7040e345a872c80d21b714cc7d849158d8e1b0448a8c9a9ee7095468b8771042d0f0e04b810f0786020400243c3878616140878109000a020c27c89770b750f0e08781090de60f0c3cd80f70286063c6e98be91ee5434e2d982b104ea0bd26d1c98721b5197607380f3150514d62f885f51b450f0e04b81090de61e6c087853501060f0c42d8d2d17de2fa46bf84971d5a3b221e1c65d0b0a043c29a80831216440408486f30f36186c4b8885b1126375c5f78be9026204f409b8d7f1eb23ab48698ea91f12064c800827304ea0f0c19580f312220de47fbca83060222e232ec10f0a6a020c48581090de61e6c0a1819115622ad46e98daf1b164434746902d17d23b2431c85f121c914d688081090de61e6c087865d0b0a4414518897110b6224c5f78497200602047fb85350b6605ac70a8541001e38ec441831f071d400e2c284f90b66385471d8f89072a05ac79b465d821e042437991010cba03cc073905d0f36050c7ef8065010201ac27c839510b6255c195889317ca2fbc5f48d67152a3a5c202839f200d19763cd9111146225c442d889317de125c7ac865d09f202047fb465d8b0a16cc70a8e3b20061972888c79b0286063c6e98be91f093d0e42e81411e86224a885c171040a023c1a5903f00c63e9c17c877305e144162c28ff512e228c2764c90b09b218ec11a837f170a1cdc00f82fd1d9144063528108a1cb242c0a1879b213e216c4ab8b9311163c7c40090651d0239ac86dc4cf13d9386e1cf8df08213043c70d810921b3020c00250d59aae3852869c24f0412081c5e68e15056d4346104887d05f1433e102800ea18b21ec43e8724a173082417c50ad849e09d415182f50b65427e530909b87120b2c2c1812c821304246c2509583ce093a847c1e5001205f2846c987210b28245028eb68a6b16cc70a8e3b08423e2449585349fef12e42d78cc5046a09d40d982b08a6b16cc70a85351c7610841ca8f3d0785042670d8109021e24f449c80051956019404084f9072e0bec3cd8ff70b1203dc40a909ea0fb426c44a458989f20e541a78e150b1216cc5e6857f041240fc2324ff781c642747fb507b84e63cda83ac963175d0fbe45e88bb07dd419640688010e3941863a187c49fef1e6c8ad8893102a213442d8ad902e613e404782051fee345a82eca611de9411e4068801206f215c38e500797da2e6c42d89570d8a26ac33550039c762d0245acead0c711aee041890b0f362dc45b98b75221a3a348168dd31b2a0dfc31c863b1cf6224c010875d0d7622d27fdcfcd1d853fe66df8f591f62063c09a8ccc9fef0a7477e4ff5869605c47c44fed90ae21445a64e1b821e386c49c8961220e257a7f2c27508c93f7e42d915c9fb72e0c7144fc985f2149c77e4fbd81ce33327dccecf160a0c4270dce1b12793ece09a80e7073a45d40c74fb18b3a1684247855d0996460a45ac0071cb22e0c5bd8609116a26c460d89e29f4b001c5854fa38b6a27b466c8b7f18353dd60e884649e3317c475941099a16042275dc3190309396e6278a109a7f04c40c74d0b8f361dbe7339028823333f45b9410f8e160464087876e9687295478c8a568edf34fc0468d5f189636e40d641998c1e1dba087c1190e1606640878a6507f70bbc66987a7068721dc45842ef916622bc4398d0e821f06646c2870b023234fc1a18b4314d60bbc0b28585035a16ec7e3810f189611dc6db80570a0e3e242108463197e0f0a177c199168629ac385811906861e846c28d3f00ca0bbc08e810f1b6e136449e86ad108222cc457855b1d76242c071870b12721ab4596915f11be22bc4ab8e5b109a3fea177c199168629ac385811906861e846c28d3f00ca0fec0d6893d1d6204c46dc81670dde242c26c8011004e255c68588410ab60bbc61988af065a1ff466987531dd633dc6318983152a452a685c8371266048a5a1c70b02320d0c3d08d851a7e01946858f7502ca06b46258b430076242c2d08b711b164434816823306fa27ac601849b13623e7e1018347161e2b327bac56b0e16046468583430f4234fc2cf8b6f16e242648168f7501c6043c6db890b13d626d47bcc9b10b713dd65b8902d16da36bc2b5870b0232342c0d6893d1d6204c46dc81670b6a00442fdc957229506660cc82131b0a1c2c08c83430f3a3de408e8f750bf53e1642d88928bf73de4625811d021e038c38581190bf605941a1879d127a0d2c6db8815204e0e4444a8fa705f62f94210909907320f4a7bcc70b023217ec0b281ac9eeb134c2d08b751b2a3dce44a8f57902a))) (q (q (ReplayFast.packedGroup 6 0x32ce6d08a83058e22e45728301196609ba712cda1031225941ea803f04de005c7124e198812386452b4e5381ee20541e883d50536289c1cf8471119a1ce472951cd826204fc87ed0c50dd5401e2ce8b71221a362c5b78d6709a608cc11a8b1b1506393c38e4d41969e07045f64589821e0424382893d127232ac08f90fd122629b400282d30b112fe66a0865319261aac3538273056d1626032814310b6470c4ab88df2392063c07180e701e62fe42c480671a5a33345f7841716222a542bb8345080a0e7c8e64bf981e6039c0a1885b00d22a0c16391cb17ca2fa420b90991ace3a5c2b88577200e2fe476750fd821e24f408f814310b6470c4ab8cab23b615ac87e8fb3206a39a40798b6d16e647346d78dd3081201040c851db927223d4479896b19560424382810f000a0b4c032861b00fe3f4a08fc93902121c14087811f12be183400282d300ca36d432686ab0d4e2e928ecc409239f442457d51cd90b62a0c8e58be517d2359c74b90069a831eb44158277056a07441238d40a3972244449878520c947265588dd31cba2fa436388930bde41428e1c0f72385471e120823d0ca54716406888e96370bfc0dd8b1b06e9066638280910331470e40a91a8851721f414551b98f3e31da084c1091b0946de2ae859ca36704c40a08fa71d513a267d38e88a35f159c2cf51ad826205047d38f88a35720544488bef1b7e3d648c88193234f03c4666519d940a293a084c1091279466656c8844a32316842ce84c7097644fe2b091829eef03dc7a041ff897227e2084c109227e043c0ff808310b63ddc8acc7830f1e2f044488be517de359c6df8e0d21461c725e0c80120ca3b0c75e8e0d01ce03cc5b982c71ba63a12084c1090de645644b1913f021e07fc04189391266237c8c88b7f0f061e3c60e8891100241945e08ec31c1a05dc6c88c18983b2f945f78d671b7e26ac706871c9783020c400906519c2309475e80e701e638345b78b6d16e22dcc84c8d671ae244346e98bc115060644023919497832d1c6188c1d12c631244ac855b0ac23aa47358399178125666a28a0512b2295a8cac45709760df4484900f13262882706c59d1c1a168275ed0211e8238362b38561098e39aa5bfc0831126375c5f28bef17d2359c6df8f591d5a16742d081930ace158426380e701e638348c18ecf058e20345bf80491d794646426885f02ee413437488fb22ff19cc8764e2d899a38b28bece1d1741456608781ff010644fc8ac893d0106050c0c88dd316e63df42ce84c709761574735917d1bae39dc3c19064a2fb215442790650e3a1e3c6ec515d91222f945f78cb91b7e0a6c2d0846b22f907fe0ff80650212043c04084ff072a457464e8938a2fb16742d0848f0ac237da8bacfa702d63aa28b0c2f7049e082443f515d927a44fc08781ff00ee01ac7348b6f16ea359c6ca8fb313563d5e54190470f061e3c38e41ff821e44fc0ff80f703263d048108ab31ba632e45f4848f0ac23d5c448889505361d54428878f08d62d320ffd15d22ea44fc0ff879d1eee24f2895c56122c13dde895810e9bdb230c6f741ff927a45748ba810f227e07fc33bc1410ada37b20ffd15d021213fc8df8ad922ea44fc08781ff22561e0446d82731eee05ac33b88c09eef3274441866516c3074415848db9e6e003c0e782548cef0ef433b827301c107fe8ae810909fe46fc56c9175227e043c45d912b0f021e0c3c781ff071e2b741ca831d13fa3cdc7d3816b04e6093c6ef8207139d07fe27f91bf10b60cac71d8f77032239dc5588dd30ffa41945b98ad116c216742d0848f03fe137c233846504ea0acc0e7800f016a05ac46d85f514e53dde42d8131027a04dc46d889117ca2fbc6b38dbf1eb216742d08193091e15840798ccd1506460c38e846d1eed236e45d84ff0ffa4194541801101e6003c81082731d46156c127823704120e5c4e788db13f944ae42d88931bae2f945f78be9027a04dc6b38dbf1eb23ab42ce85a10326123c2b080f31cb233345bd9183225645e62368a26a2eb043c89f810912c624e44998c9d22ea1e743b7817721da3e2479e90271f4d45d637989631272327465584ff237e31641ca888315b23cdc230845f0cca19cc2c69127179a21128b7c29b11222254397846b0eaa213c5a651618992460a8aec109021e44fc8ac81430322374c5b98ab11ae239742b5885b12ae3d447ef859f1cee1b1c52b87d50f061e3c2f984951891456608781090de646942b58a591cd240845b98b7501ce03cc6e98d95032204ec8a1ca83058e411c3c1878f20ca3b0c4288890a08f224c8238894a27f084c084c1091b0944f67e68ebca2732b3c1005137800e33345649183040228244d98a52a26312fc88dc5630b3d444e7d28346a2230dfc885d10d156914d65848b8089cb282451143c3801e3cdc18b839682130424379879b021e0f0c29a885d1e86139444980e701e601ac5f782c71b7e4392880c4bf0aca167a872c5a10b3a132c25f904b8abe3b3a29ac10f078604243798535127a135c040879b2226168407380f316ea3654449911b22b514d629a893c9cdf003c0e78d168a6b439408783c322020424379879b22620194041806b00ee412c0738187058e14d444a8be517de359c6df859d0b42132c25f8e6f1d9d14d654188010a6a419442a889317d23a5c48a504b8f36) (ReplayFast.packedGroup 6 0x32ac09189131e0e252447888f311ea15ac734814316da36a46d78407073205ec5b486111fa6038c07b8f0d106e15f4771919f15761a740bf82d704ae03822beccad0c8a19d4357417b8f7a37046b48bf308fa458a091d20d127a32ac49989392412043c084870714ca25ac2be833f01c603dc41b8bff193a245485f868500ca3f4c1c887cd0c2a00cc00585dd21da05ec091468596e2362c5b68da916de359c07b883701e6039c07186851576324c83485d90bba3b7c2b682d905ae09a43eb87cd243e0d3285fc4b91e6a0d341ca50698d5e194c9008f0c992720dc0a091ad1dbe41a480690be97ff03dc41b80f301ce038c2b58e690286255c5b68da91b5e39746b8840708120e7c1958bff195a1efc34287cf00ce019464d8fd30bde1b0a5ffc14312ae15ac2048837157638647a885ef140e1b2432a8c9b0d5e012c2ec8f5d1dbd1a165b88d8b16da36a43df84d70d090cfe3088c9d122a2dbc5b990991ba60f441ea839905f63edc1c88131067d24562ce85a10ab612e462c46118ad639a40a1895716de2db45b990991b5e374c1ea840903120bec1958065072115f646f8fd516de2db484c8e5d16d215f40328f7f00d201d43288c930ca617bc30888fb016a16fc2ec86a70e4a33343e78bff030e2aec48a4bff87a22ffc1cc8cd91f6e252c48e813102d621b4364457d96d23f545b98dd316e244346c58b6d1b522dbc6b384d50326038c07b80e701e620dc2be85d90d0a2aec76f81410ada0b6416b82690fae487490fc3b503d607a411a8eeb15061ca438e521d84ae0acc15b81d10aa2143428f851d04de108c571832b2432486e17e83748faf281c3eb8a24a4332fb4700845c9dbf30bc455468581c61e0465687bf046a06cc13482b304ee21b40a08ede8afb20dc35792170afa194c08f86850fde22aa90bc781195a1efc11a87f714f5484e1198277242548565028a5496d3255c5b44fa59f4a0d12909c1e71df92da67ea8b731ba62dc48868b6d1b5e13542b58143172610242038f1f065e0e748ef921300ca3dfc03a836d0ca6452c2df898316d1484e0c4837f01e6241c8a55209a4120424383893912d6183461e92110c92228c90752118bb21a74371914190ea4502907c6490d5e19bc656520d82121c1c0878a6b05a6482a4dfc065137d3d9e2bd886d028606245588ab51b5236bc6b8910d1e762e4c2048f1f080e295c3b3804b073a477c1bf84cf09b23d9a905cdfd10ee21cc6698cad11654826489895f127148167ea8b7316ea374c6ca8c89239621548328bc3240932269038c8900d201d4541520781ce04dc0c75205a396213c38e51fd81ce0e941e84c898326064407380f3027a2a0a5e1c791112907c667081f11cb10426084893c8bd33aa4255835c8b131ff485944878caa1afa084c1091b09047e005800d0151042608487050b123c1c087811f14ce121c42d91fd127224cc65585e919122f0c2ee9045193a1f32822c07f2089322642d8065208a3274786809f114a02d42ad859d20422dbc5b98b7501e6359c6e98d95135606444488893027a3222822c85b09a632642d080e701e62dbc5ba8a171ace365409e89ab1122224c644c2c7101a1e1c7614bc38c9a194c47d878113ea224c1ca8bc197de134c82245e98f8645742be86ab0d4e1a7490285e900ca3b6c05a834d142f06446e98b731562397442d8e77100220346eb8bc10eae1b1c3608e0d129632222f4c7c30afa176464990c70c2223ec392827b240e17a45e187fb0a52285a903c00d02d63a8c42292071f6d480e73b8069240548160988141240a3b6c04882731d462114070920783a2147c2a8520582821f0c64990c71d4623ec0e891aca40722445f28bef2132359c6df8a27144a38348c88a05117233340798cce8afb15f43248653179a185447d8edb15b21abc900c0df01b23eda8aec85b01ee20548e1889122ba04f409b8bef17f236fc03a91ff999a464264cc4d300fe3d025fcc85b235604f48e144878e0a0f1e4b189390c1a3e6c37186e702ea05bc00785dd1e261f9c64c411f82121c142c48f0714da043c08f91fd127224cc655800505a60f1c0328bf900fe121a8fec1090b1225ac783411f823e216c08781090b123c1c53680f7102a22445f28bef17c62f9c65c8d671eb240b414d8f991272001469a8a251d5e289c46f8015141228144c38f93201e2d8c6f8884b157a3b3c0e584c503e631f4601911916a147ee0329018a3f33d8c4f251f7909a217c0bb86e8a3eb3bf417c8527050d16262c48d84a3e7216c8f8c56b1ce946765c586068bff17fc4d9919d1935146e504851a9aef0d346bb51ef9ba606228f6cf8b046947ae2bd8a568e23452c3888f64a3d30dfc1be83011ed5479e0e38c6e84c737c466c8ec304c633328f2c9871d6d478e6de8abd0395477e17f82fd1991477617f8ccc8b13043c0848589127a24e410988df0ad616745b78b6d16ea32e484c8d671b5e39746b88d951356394c659885b0286255c36388931122102452b87630e5212746244cb3842624f42b5859d16e6374c5b8910d16da36bc6d48b6f213224e446f870512be18345f991cd1f361b8c42690c5206a2b2c16c8da11c4a03cc8ee90c9196547768ed81e9069a431a8edc2c7199a2b94588826f08b60e6c1a2840099673684659832f1c6a38041cd83c904de0dd457184c708b9)) (q (ReplayFast.packedGroup 6 0x48f622a8d848333066449e4499898612628a2ce991ad61ebc1048d61133645120ccc109089e43640cc51e1a3c2370291dc7bb0f5e431439282771df948de817888a833306641094b1b8122431a0ccc09703311a7e7918d93042d0666084844f0892038c91d8ad9007606640a1818f156a374c6c5910d17d21a7c3cf807f09b234b444a823504662154427880d20ca3e1c58d8ac508ae073234fd23b15b21c1404886b283330424227923b15b205cc91b809103321a7a91dc109089248c40a191c390b6470a91cc0cd02f948de03f8004a46b40b44f552318e0a48c40845233a13211e2918c93912de30f63068c3ca45f25e4084522d961e0d1a915ca0512962952914c09102e2081491282f10f5a3e9c13b922783a20ad2912cf2305e2488e0e88fa693ff27fc7ea5221a03604cc6654c018f12300290fc9850f2a27b290ecfa7049d48360419020a41317c44d986c714ae2edc63751d38286255c2b5859d16da2dcc6d78d711ba610242038d6514ae06241ce89b500e63e9248ac915230546961a28b0b1d5e2d1a2ebc10908a2242c2b587a10bad142e680850aa3433d948a4c95319b1450e0dc81b5058e0cfa1f8c3cb07e20dda85fc90720d70c044684deb85e21dac17c4db380ee0b1a6becefd109a223c3c0879d1e4531fe2b58e6920422dcc5ba806b00ee374c6ca818f026a450a5ffcb0106212da64a68dea9597278c544cc3f14a529d68a488928e77261439d4915873a333246ec10f080104260848d84884b020c21248098f7e0d34328469d89aa198e0418f408c233cdc1a5831907210cfe3b08ec310121f7414b42d3a3423e5215ecef11c2a3c2a0c3c7070d3a15f2091cd23115d043e84c8b38821304243838123021e35f449c410f8246198c16981090e0e043c0c38065127224cc655897f12be23d430883910f9a038c07b800b006e20dc8e9418782460b4c0848707021e24e44bf8bdd12bd048e331810f05a6048c084870714ca297c49c8cab12d60af40328187193a24545a08391072a409c3e68b6f05f611940179099079a0f541cc80f7084620dc28e85f6830f01dc035808100ca237c2b58e6916de2db45b890991b5236bc72e902d067e038c07b8187106e23744ab8409080e0cac1cf8b410722409c3e686e50066119413a82b291bb469453a433f92ca0f541e882fb073a0e7c1cb8ccd058e336425c890513060c2c4f289b51d9d0af64b58cab126624e4169810914be2994331810f02461c1c15e833f17ba038c07b8c9d122a20dc5b98dd3032246b4332900d05750af65658c9d122a2ffc5b78b7116e615b484c8d671b16374c63f8b9101c603dc07380f3057a135c3d083b518ca08cc0f581e91dd60b1c3998ac11d8607345038a88857b2ffc46e88ab10ea21c439281d3057a0aec15985210aa1237644f8f950f6a2da4337816f0d5e3cdc46e8390972306241e8813107323eda565c8df0ad639a45b78b6d16e2359c6d48d8b217e038c07b80e701e641ac09f91a509ae1e845c88db3046609a40f581e915963bac16388650e663b0a8d2c837234a22ac426887510e22b2c39282572403074c15951a5906e227c7ca87b50cde1ba43718ad301aa18640bc506b906e39a45b8902d1b162db46d7856b1a4622ac3c08a7509ae2e4411981b303ce0aec15982750aa2117c233906b0b160cac17c8131081210044a6839b22fe340445c517f950607bc7354a759a4620dc4558f950f6a29d285fce6916e6374c5b8902d16de426446f8ec903120f541e88673026204fc09d813505f60e7c69186eb0c3223ec0078391071e004479b84b9199a1e8466c8d01920a3402834c1411fa715b4783caab031d3b8e0078f37063e0e5a764ce6916e6374c0c48e3f826204fc69186e89bd70e7c502891e8c8b3bf417c85270c89324e1c88397094a0d7a331c93d0246043c04182d302121c1c33191a5127225fc4b08bdd828637ac7344913836600e2331c2d30246043c04181090e0e299448584d51faa2dbc5b88b731ace44346e9837f060224e4499896b11be244c6448f4117ba22e407b83c9140a252c5108a25123e2614331881e9227237c485808309aa3f545b8910d06fa0cac1bf830105fe2dcc6e9902d1d1a2db46b88daf16de359c4898bff18fe15b4649818901c627546978e390b7e1abc33986d521d927563c087890f2a403c4558a21109a275271cc90b1c7218da649c32b026204cc02390ed1f6e3e2466683b916221634246834698ff20dc44d80f7203a2da25ffcd2302ee2da2489c37f06020bf41be8331065a42144894b69a2fe1ba2489c37f06020bfc2b589130312452c073894d23d1244e1bf82ff06fa04d41f883fd18fe47a432a891e8dcb050c436857b0d8a1b1c2048f3b05ae1f8406385f30bea126c3358345150a2e8234ecf9510464682342ca051449191677e86e5050d0b4e0848a6b02461c1c087897f129224f449c821319560b4c4af896111ea050c2be878102fe38fc7788f0b01023854835819101ee220c897855715662ad425c85212132362c11983d503ce0bec127839100a63cf40be417f8286020c0c88ab315622ad46b38daf1b1644347468f1f02fd15f6535870714e222cc43b8cd282ff242c3c086390be217d40bd88af0ed621cc7ca872509b23b2439382331a6a3e1a0bdc7fd1dd5048e904810f241a0424383893d1272) (q (ReplayFast.packedGroup 6 0x7cc6de45eb810a457c5be85b88bcb1bd44b485e50ce635440d48131184e0b5c0e78257056517964b486f50d5e17940d486e70dd202542f545e58d5e04c461382d70bca095c569496992d2354433982731d46074c56946f590be415465989688d4b2054352888f10be415437a8cb38ce63542147c60d1f361abc14786e68cd3042449e867108a6112c2b5845109aa16645b78b712132359c81689ab1966242c3cd8c01243e3bcc7618b6908f22e7405e8668996724e449e86710de618348e986f3021225bc49e86711272183482b84530ad6114426a903c98ff2054757888f1f3228943c2900e8ce319c46c289390426237c7348b6f16e62dd465c90991ace374c6ca8e53135632cc63f8fb301e62eec7ab46719b0a19c43cd90d918fe3ecc73480f316e62dd46e98d95208e2a0c5ddc06b02760642338c93911be04244b78d8515da1bcc306925b0ad611543388e69109a2dbc5b68b7316ea42646b38da91b5e374c6ca89ab20a2223c40a880d177604fc73882d91b42389407991db03ee012c38e84011c3a14541374bbb821225bc49c86f3023a2eec6da8ba4a0a341e4828525b821225bc49c86f3023a113c002809700fe2e9235dc56b0d752bb6576810908a61ff4379896f0d4241548f8524186020dfa87ec2731df930360468c0c95db24f43fe86f3021243f49118d851272084c4b786a118fe47c407b885f15d9488e3798109127225bc35086a722c143f63798109127225bc35086a722c21e6c87e90d98212436422751618c1a1b8c6aa8648a1fb15ac9204bf984063e1c56481bb000d19d65cf8cd88c2b18548228b1a8c27003405a80d90cea037c06e8c790c2601940548bf9142e0504911458990b61ff42c488910972134c5f7915d1b7e3d645e6882b0b3a481c2ad856d0412432c6b08a17054204c48b04c198e4a1d4c92d880d100241947618e0d16e6374c0c88c19026243f292dc8911cee2fbc0988dbf0dd616742b6887ca14303dc85052599e2a44ea92bc79d1ab9495686286e8916b22d45f45253839e36e2928cbef1b7e39a2927c90306fd41ae484906a984315ac40a859d0d4a2dd46a88d9518421bd2926c1cf1e451a962b5859d16ea36545b88d8b16da36bc5b78d670d49492e42f813f1ced49266b182b0a4473a8c9119160a48f1e7c76d9050a48b217c0bb904c95ff05bc57f46bb89aa109427781350d75490e07b8f069f533ea473452418ffa3722918cdb9040a3bf2906c95710b615ac0a186c520b341645dc51d38f3e028c82851cd8286473228dc5710736146a8d2ca09140e2d3285fc983217d3c762bb832d18653bde2b88f1c9ccb0dfc1be832f23bd2d662f8878b0c712cb612d856f05ad1ab623c901b1d651aa64ab856b09aa2d642cc8b15115e2dbc5b68b710ffa334c65c90991ace35c48168f990ea611e490f8ef910c2206a351c5f31e8904964d889b5068d047691781250e0e1ab435182131b0a0424354843f023a2cb44ab83fb1dee4292354d22f024a1c1c35182130d5a1aa40718e649fe728145104e6587f642942b680812041366e4cc8c2e8d531a8c09287bd0e0e48bc6fe88b319a61aa43b982289a5f01dc6664c3d89ae3d02351c93d024a1c1c91780e30212361435686a308a610fc2288b2d115e255c5ac46a39a5e30f491781250e0e49046c28d9b1272237c35186ad01c6042445788b3109a348c43888750f0215b47ca87250b3a020426b872716de2dc47649099221a3a34816843907a20f5471c8d0112160bfc7d189171cf134be61e922f024a1c1c92086ad1272038c084844f087a025c041890b0afa061c457878109b221346918957028606347f98ab50bde44348168d2e987b490461e86ad1b0a0494383922f01c6042445788b3109a1efc6568873012e05042b6859d16da2dcc6d48dd31eba44740c4803f1cc92d662b584d50b322dbc84c8b6d1ae2213452b8fe116b139968e984389b37038c084869d087235f60a18c4b8ad63c1a56cc2fd099e0dfa020c1430ad611547348b6f16da2dcc6b38daf1ae2374c2048a5514ae3f840c48a07136a26cc02091a490373d9452a8a571fc2206c50489b511720a6c0e18e6a953b15ac04087a118ca135c7638233031206e419f86b3827604d41634125824a24f21aac78120f90496092811d102a04242298c4b089606842288197087e038c2b58e6916de2db45b88b751972359c6d78d8b1b2a0a5c14d825703660d547328d7d040a1a962698d9a86ab2a74092c93d0212049421e843324622b6421c80e3248224e41aa86a5010648340c9855b0ada2acc0b8909919b610aa352c6a5024a4904084843d24622b642198439187a1acc8228090a48325bc0845231a48248c40848125086610f421c80e31932457449e5241a46204240928433087a10e4902893ca4630424092843d0872038c4b18c3d127a428604181931ba62fa45598cb9102a48347a0889511220a5c2478511098e1e0c3c787dd169930f63798c3c8d570a7468b41998f761c92092c199024a038c63f893c824b066408487050d56049456c845501261aca355c19901c604249188143031e2acc6e98cb92132359c5b986ab2482111449e893911be168426b8e528d5748c40a181090332038c0c78dd317d21c146c28455069a24f435588152142194a620c2d903d2310261ecc3d127149060cc923f8212) (ReplayFast.packedGroup 6 0x3dc0c480811bf91bce084817f000a20dc3838cd3245e1bd426b85a116e6374c2be86f308651bd643b8cf88de703dc63e46a1a45e1bcc9118005106e0424222843919a621dc0bf88350ffa1c1c7348b6f1ace3e6437a8949000a334c38389390d42449a37ac0f71cd22dbc84c847916e6374c5b88d8b16da35c465c856b10362a7467c46f3800a334c43b87070afa258c0bb86a10dd115f691f817e83f339340c3c17303f105fe04b8109087a061c4ab844f000a29ac2248707241615f40bf893c830f061c0028a6b0e0e097e04b8122830f04242248005106e03dc21e844f14d61c1c12f89570de6242c0418f67021211240028837106a03dc21e825f0286113c3838a6b0de6020c0c68ab3213211e455a902d1d1a242c3fe857d030e1e0426c8c070c7640047d146f38286255c41a8cd30ea620dc07b87fd241626fc436857b0d923d9c0c49035120e24045588cd91b5236bc56782d91e3e1916147820084bf001441a8cd30ea60424224883701ee208c3fe843d089e29ac38387ab10ea01fc26c86c9241615f458a890b0ee21db47bd86450262301c88e8ab3156a32e484c910d205a0a5c23c91e904be142a364c07f01ee15ec09f8c07223a2acc5588cb92132359c6d7829b1f3206e48a589530d591aee0d481cf184d1a961be837f06620c0466c46738e7211cc72f4669803e2bf232ec563065a102230cc2070259185e42a884f0bfd185678a8f328c27082477e45ff8f1e14ca2ecc2051d55171e05187c30ca516262e38652890f36e405181a8878f135c0e28d2c83e309cc76d8f22800b24f40848005087e10f42198439078e020c0f8885b22b2216c4498dd714ea2fbc09e813701e636fc8ff41f182120014219843d087210fc1e390a1010607c4917811d0de6258c24389390bb2214442b885f248a16242f7879d09a6495c64c85a1101a03cc5b88ec31d1a44f22ecc1f1000a24e446f8109087210fc1e38083087a10cc5bf87830f1e3074448880120ca3b0c2998e0d1d7a307c6158c3716de2db45b88b7301ce03cc6b38d71221a374c5418191008e465462489590ac2460c263921a8b1347dc922866f0ce6185c30c88f7001e1c940e787bb056637042a8c2751e29121e00289630de60424219843d087210fc1e390a101062f34415883b12721a8430b91f718310f1e0f88109000a10fc21e84330872047438283c7127224cc46f8615208a162442d87c3164202d424381410ada1dbc8348a1724061674079806916da2a0c6d490650eb63d72243d15d108a05ac8ae800b0c263a8c13981d101c20ee42a843c78e0a07c400283c683e30424002843d086610fc21c8fd516e22dcc5ba8e8d1ba636540f8879b12161a7473d865d208d07c60848005087a10e421f84331faa2dd46ca8b71205a44346c58b6f1ace426490289630de6135408e8939244626ac46f860d15fe49149238c7f111e16d4406848700fe08cc11a81f106ea0f54025849b01ce03cc88941f185fe0bf40e68abd16c647f40f844878c1a2bfc5d28a9f1db605d45a2864c800b001449e44178146431a147c14f065e10220cdc19b249a36e2002c109000a114c22584170ad61144147895710b648bc7348b6d16e22dd46b8910d1b2a3d4452b8a07135e121c8f88893101a1e043c189391b82237c25c8c49201e0cb4484830106ed121e147895710b6042400284530ad6112c7348b6d1ae2295c4d78e5d082e1144385922f023a17fc49c896f0cd21e046e08d6908fa458c5f985d90bde121c357466991be216c7348b6d1ae23d445028a0712ae15ac52b8b751b2a2dc46c58e5d1b5e36a44478815101a19a478f8409080e3864624832f073a17bc3b386c905b2195464d86af002218fc6dc81a88cd304c43348d5f035119c623e89ac8cd304c40a881a900ca0234051800f09a608d40d985588bff105c147895710b6042400284530ad639a45b68d7114ae26bc5ba8d95245e1ff444787811b8235a423e874722c5105e084800508a615ac228828f12ae216c20b879b0bd724f42e9c90b09aa16645b8902d0b6a487c73c441782120014228844b08a60a3c49e84d50ad6255c42d859916de2db45b88b751ae244348168d951ea2295c5038a051f26105c52b89b313da1e447618f651f9a0c04468837f0032174a20bc4d5120e27648e28e78800b24f41478005220e00142b5828f0286255c42d81090e0a24e44b7841717ba39a4449806516da1e043288e5d1809001600282128bcb26b46a54005851e042400285e51f7a1aec22245e5889e1e6c0418fde800b0a3c0a1885b0212361449c896f000a15ac8f989db241a105c81a880d1002039c449866b0f0a2b7a002c93911be042414781431b0a1c144ab844f000a0194034807510b647249038c890bca2e2c5f48be31d2e35c436286c70c0e1c6c2ff45e59912472a28dd0d505610a3e917811d02121bcc576893d0ce2114c2258451127232ac4b78669051e15ac7348b6d1b52146c3ce85e5102a47c482a86731841146e7348b751b2a2dc46c58b6d1b522dbc84c88df0ad61a942f2808509a608cc11a851b10be07a40f581ed23e216e4832826900362a0c0a28ee08a3706cc0f384d316de359c4d58b6d1ae242642b5816705660aec12b82750a36154422f8467090611dc2c589f91a9635ac17c89af0f8e213452987270bd6006c0e68abd19c2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x176c0a0856d0bba134c03f8e30883f175c2e881090286255c2b585db10da177420f80811c8e06445588da91b5e3974362891d247a1b9220fc0050e0e0104532841f0bd71ef445945dd800a1c1c0208a65083e42922edc0050e0e0104532841f05dd175e02082128ba3107c2e6c0050082299438388af0b9a22ca20fc005106e04242e8843301ee20d421e843901d6334c3a987fd0bae134c2d08b6f16e632e46b38dd3052e0a6c88e80bf027a107a2ebc1090ba210f40028835106e10cc07b8707008229940758cd30ea61ff437a814110da15b47218aeb16de2dcc12e8cb91ace374c14d8189002a1eaa2e9c07f01ee15ec0c48f9d1e0a0e6c55345d1800a20dc2e880eb12ae050c0208cd30f4e1ff4532870702120fec458857b10da08a40408d4f1c8e2acc5588dd3197236a472e8b731e760b5c362859d03d2097412c891d08923d3c64d4229800a334c3ba877300821e9c417883514ca1c1c1148f2b1b82176c33845d181d600144118cd30082299438385d10ba61e9c45887751a4d174e25c84ff09fa020c7be45d1800a01045328dfd0082001466987a7105e20d453287070ee61dd41148f2b1b82176c27b89ac883f38146894265919a289a0bfc0f10ba105ee34288b881d700140208cd30f4e1c1c5328bfa808305ec917817f000a1c1c02080eb163e04242288453087e15ac4ab857d0bd505ee0bf8109008211440028707245e03ac20f8085163e242c22984d5087e112c49e856b0b322dc4886902d13d626c41bf82ff02f622bc4268d230ba618dc4a68fa282f703ac917893d000a1c1c020841f02fe0424229843f0afa175a075d22f02120104228817f08a610fc22580050e0e1ff441a883719a6208c3a9817b121613542b589570b322dbc5b68b711ace36bc8168f99051e487c73c884d10da218413280850f421aa4075900682f70014084804108a61c1c917882319a621d4132817f08a202143a988351216135421f856b0b322dbc5b88d67221a12640bd42659f2a22c20bfc0050e0e0474917817f12ce099445788b3195a1ec43f787f30d5e0adc15985dd1e9109960848041087e112c2298451000a1c1c917817f127a3f545b790991d6a2db472e8daf1ace24e446f86f304ca05442b489570bf634d44368ed5051e40d407e8c9a84cb09943d888b28bf705fc3798109008210fc0a8895710da1b120bfd22f02120104229843f000a1ff441a882f04ca41245b78b6d1972359c6d78f990d4e05fa20cc0eb04b20a5a0bfd223021210fc002882f04ca0544229856919a6112c41b87fd08a21c1c0bf8f4f0bf509966178dfc82ff1e940518dfd0ee6192a020c10904ca10e440f8041000a1c1c0bf922f08321a8408e891f1266256445788b30e7e3e546558ae89267135c0408f7c923f0014383811d0d5e25640408bdc84cb1064020817f021209940bf8041000a1c1c91786a1123e16fc4994959915e22cc3f78f949267020c4858fd516e23a34776491f82fe0104041890b09aa106400287070d420474357893d127219547ea88df1e822dbc5b88b73221a40b46e9837f1802487c64483010792403c45c883b9296247a40fc41902fe042440f8439088a050c07b8c4a9057374c5b98e68903f36140bf8041010613547bb42658866050c2b58424808304240bf8419000a1c1c91782650872111402086a11036259c399c4d70ad2050c4ab886d0b3e2db46d48daf1ae23d7416b8f1b0812101c7a88d6503d207ac1ce87e3068a09bc6c48b108083099449e8109087210644ab844501ee0014383817f245e1a84020857d909a22ba132c57d021205fc20c80050e0e48bc21986a10e66206c4b3807f028213542b6886d09de2db45b88b731b5235c46c5910d1ba63d7416b8d65076a44740f481eb01e6039c1348a83000e08d45858799068e1c741ba826523bd206e8cf880d915e20063d88c2e8e6704240bf857d08660014383922f0d421ccc4b347c780b6003a399c0f719311c2e6668567227d17263b0820288331a840bf80050e0e04242e48439088a1bcc917893d024604fc2b4904916de2db45b88b731ace36a46c58dd30e16106426b87a10102062407980e7046a0ed4119826903d207ac16b82c717b61ccc7754419915e10645fd473390ca1ccc40f470b82fe1a842e4922f02121114002870708721c2c091470591f60e4a379c10912de1c122e4c6a102fe001438381090afa10cc4b186f30e0a020c49e89391faa2dbc5b68b711ace4434746902d121613541bf82fd05fe0c0490f8d7111be15b4600900f13aa288471c89eb1f46306c4da8b7b19c236f43eb85c88c6f1e8448584d51faa2dc46c5910d1d1a40b41da8233046a0dfc31b921f03d2007423781cd0c122e1c5604705800a1c1c08e89390c1a484490746f382121a8400287071a4625e445746a182fe001408488370d421bcc0a087c708721c1422247c78d421bcc0a0800519a61d4c0bf8837106a1ff40848fd516de2dcc6e9857d086603dc88e89ff00ea359c65c901b05361eae3398a268de71a84002817f106e04243798439088a1c2e09f87058ad2490a379d2230d420014669875302fe20dc41a810909aa3f545b78b7119724434816857d086603dc485808306fe487c4ff82ff02724882350d22f02fe001441b8cd30e0e042443b86a10dea135c2d08b731ba61bcc21c84450286) (ReplayFast.packedGroup 6 0x371448a8d850fce214c2b58d570896069c6dc81cf1a2e36ee15882071ac5361625c8277122a36142af907d07993616225811b0566494c0d34d578abe0f345958b331b5e365420184011116213435e88530e023a4248ac43f02ca38dc0ed82050bce4872087c0050ffa204c4088c7f1bfa1c9413b8d85122a43146ab80e303b6057c10285e7049e156c7d389570abe100c08783ce9aaf1ff46c282b3056e073c68d8db9040e069c127843f0ab6255c2af8d570805245642982b3056e073c68d8db9040e3bf2429c1db022a48c22afc39b1229046669387fd09720194042807d00e212ec263808309aa214c63f8dfd0e4a1f3c6e2836906de0014405855f01c6076c08d8e050e02058c0d7843f0ad236ec8c1839b0b3a04641e54dbb999a14cc0a2839d10b236ea702c85d213a224a2afc00518fe37f439287cf1b8a381442e889317de2fa46df8e970b3a15a42af843f2306069c66685330262196c2f886c09c0b1c040d881a9087e04c46138569039e0acc12b8dc31dc137163c18dc49bfb074c3dd82549b8b1e043c7825304aa1c740e881cf150639ac05a850d001e082c2324db58a2a03146644d858236153c15b4d778802355e59c90990799349e2b6885f1ce93466733889499f315a40a882d699b7289465eccfd18bd31fe3d7825304aa08341078c7e90a700144098853000a204c79884b91a32392a429ccbd10263cc466d855f23060a5465c8be510a5336e7988caa90a72254448875510a614ca65ecf310f1e32f444a4cb38f06224a658caf316e932ae14a8c9b9972361a63fc1d1039e316e232800f0a1a02d46644c21923a19b465083ae97f7217c814878511221ffc38e4bdda00a109a1f8c0e31a3614f415182a90a92153c1f88bdd17f6364c7998065180a081a5fdcd1b0a7a0a8c15485490a9e0fc45ee854d01c61e045fd82070ede3e548348871183f1bf45514c1d9eb236fc0c9818f21ca01ac03b8c1b82660b1a60ccdbf20912fee0718d1700ca384c5fd8c05180f422477e4c058ada40825fdce1300ca1e0407181931ba62dcc3b7824f1cd23e9a5eec0e309723c5425284a709ce128c5ee813117e7372c0c74bdd81c6093c5ee828d0b2e2dcc6e98cb097bb038c5ee8bf301a2003c0128f230f021a743b787be97e710ac834896297bb00240068bdb825200121f8cd1b091a153c2a482a9054614f4085811503b635441058d1709723c5425284e709462f6c1f88bd19a0a2f4421f8cbf238210821f8c03b01c62fcc1468063049e16645b78b71213244345ee8151028a183c48583f112ca477a5f9c0e3026236e45eec5690b322dbc5b690991b5e466c2044bdb81c625245e889530ad616645b785b9a13216e25e8cd05087e3e225d2d09919b52dfe2c2843b0b752df61048241168b34744564a19947a248c50c4b2184ea0ad458cc1cf04721c441274b15817e333257fc9b5098627aa576c0cf005a003a3bac4b311f21dd44e74ae99a460bda56fc49b00963da2569c2331e42126c0258f3e954f13f42db4a9f8eea1df417c4a9d8f6e26646a54a7f8f6e26646b443b988c61184006816b077245d48618420942f2fb4557495989b225624ecc60f001d27563bd82149397249c4a249bf80ce01cc66649698842430c125495980fe1e7c0c982331b162ad24a2c0db17a124f607c89448d43136403f86a106f91eae03f81908dbb298c7e346a1963a3c140c945dd8ada13ba2d5cf0519c9146e3cc81cc8083353473989cb01f61ff4020885b12ae050c350888b0f0246043a288d5225217b40048620808339cc4238d4d0ffa01043cf893d1129010628d80410b561ba4890834d09f235dc5fb88db06be160c3d540418fce43143d687450e92010432986490bba1a9c15886dd0b6608f4856451b8fd2249439287ad0d061d2402080d30a3516ae37186e92242017c76d800f06b6073c58c89590f5616ac1748d1692b3073c020865300620ac249ec0fb0ffa2f945f78ceb1eb21a5c2e5818f0caa1cf4098925492731f9c43f4933897213e448589ea923f1fa434148759216020c31d483790a2215c2994835a0da0e3a417c73d0f89208e104924c903f01d40348b6f16e62dd465c8dd31b2a0a5c0c78891112a02fc42888570f22332a3d5c7ad0fce1fb48b886a7048216ca388c16b14fd1c1e0b690fc8de703e40c78193026a04ec541801505351b960669239001204a2354cf650e2231c403a8f8e8d4f38541568d568d432f945f78be919d63d6474b869b031a1b1c2df91fa8ce33714621463780ea0bfc888818c8bf7371425045eb911640bc2da45dd8b560bb479945db893239922ebc60f0b9b024c32845cb81f6339434d8065083f16fc32943fba1d20ac2114c39f1171047670a85b28213130c19689b5153503ae43d90c50db61eb42ef864880830a9415382a104ea434c17a82df1e6500162e58cab000a1c1c0208a65083e0fec084843f045205444ab80eb0afa112c229811d115e22cc62d90a50f66343c7728ae88b970014383804114ca03ac2f542298b9a03ae00288370212107c2298707008229941fd8cd30ea620d421f856908a2112c11480eb1c86255c0a8886d16de2db481a8da91b5e35c416b828f1e3e102452b825d04b20cc44e08c4918622d9400385cb131641aa114c005008229941148dfc8ba3134c1bf441f821217442eb841f0872)) (q (ReplayFast.packedGroup 6 0x9747194c5b812e43542b684ef16ea365442f908d18b6224a86cd0d91b9d441e30690ff926a24ec46050fd80da2a0a86cc09714da43560028a591a77204442f8d3b2139434e85a85d4a15b445c6678992a14b460c8ef8ccd02020f52850c44b1ecd42767218096a11b025c002908d14b22044693508d800a025c26a856d10be167c5b68b7316ea36a46e98d9520fa2244814880b0ffe1e14761871d18360b640c78191007e03a4541508781d2333283ec07501ea064a832c07f06dd2a362608a8c9d6f0df41ba88c905fa3ada705c0c50a2a382a57ec88d0e561a6a2bcc4491391082e1638a83159a2e84832820083eb072c76c820b1582306c16c82d704b2096c57e81f703e9082e2bc820a983704e460d46d7968e1b5a0fac1cb1cbe2af4560825d1b7a15e416a82d703ea306a836c7170b8238a2832cf1f12ae19b282bc79b10e941462e2863aa08f04e4822c06b031540c669a869b0536289c2e28672a05f12140f24c2181923082803c85d11213fbe12d82969fbf114c3c0879f0f36028c68681b1035e1f1e12a8253019a00b43e34fbd91722f3e502865912962f3a7d1c1af035a02340ed4f9d981e076c0468163035d3e6e70a848d1ed13e3e0d6810b23a1316e3cf8c5a9ed33e64512908d144d329e5f28be31ace35c44d58ca698b71e6c0518d0d0362316c0d74cc99022204c2a44c5b8f3634340ed805f23a530d6409888e8b271e7c8188d2c8ae713f42dd453f82a2452a267c2970a7e0a6a261c13301d2062a1b7c13f03210da66a6882e841715cc8c1410f89720194042807d00e2020c1b7810f0b260da40028a6108a6299c40884c30f36133c7a4888b17ca2fa45f18cb9213233ac6b38e971ae23da461a87011992316c7bd8a091446275c529855b0ae616cc10586169ef736f47678abd058e196c07686930b8218940e586c1017e0a6261ac08300e201f40328c35035e038c0b28d05022a3cc414b4f69800a2ae47ab8f678e020faa7abc9571dee3b3c16381490cb61b127a4c85f10b61c04154c167035d082e66a8117021a0aa4105800e98b710ec2a2811b0b66069c71b85811a0a058462d4f3f8f0643fa30cc5b70c320be2776c7e90dd13af68ec82d898b7073c7b94b5f8caa038255cc55f079914fe2358f3089bb3fbc34d43698b260214041810f06d20dbc038807d00ca12e400284530b7a16ec2ad851d1d7a1c0426e8d1704a60aa43a184810f02069c89784650262217c2c089571c1e102455c8b3f226a3654408888a89bb12e42de806503ce14fc62d84670902150c2a08255102a040c3c083d5165e2ccc5d586970d3635bc853865b0c4a21546668b5516be12544db84dc9d7b021404185bb0b7a019461a81af0552316c25682e900b612047b942a99a2e094c3a18481005a07941544593810a020c08780650972164c68b82530e8629ac3898453186a16f40168ab90551164e08784b90b2629ac042823b0106019475e871308a616ec17481ae9d7b020c04280650e26114c2dd81af095a016c7b94709902e332a29fc4470b7a14fc62d4593810a020c0878065097209542c981d50e12114c62d42af91660abc4584c5b8b7a16ec28e84ad08c91c260878a6a8b270214041810f00ca12e412a807100fa164c6dc8c5b090229ac3844c5b840a003c10384b9225e119413f82f7185e1d3c62d8a6920fd316e26184cf18b50abe3bb82ae8e13114c2de4593810a043c03284b904aa1c24230845f0902020c2c94e0d94d631fe38988b08b2729ac2de85b70b2610ea384c08500ca020c087870909720954041871308a629ac61a82ab11651c2625c825503ca1d243898a6b11650a463c485f113662d42087c08300e201f40428065097212ec26a84c7021e1f04129825503ce06cc63f8ebd03ae076462d829114b63a62148cf310ada390c7068cab16de04c440e8cb90e120a44772c0e30351316e103820518b50a16007828504093af604280650f82020c73882529cf708243924e718f8200143898a651c0a39c445887e710912d1652d8b449ce31f0452d90a5210e22c2729c56d0ad60592706cdc305a131fe04280830972043c03284d50f8201f403884bb098e31fc6fe8725104e38163898a65116533261ea83cd144a03bc28b8cc89b6b1e0c42a889295db02fc6a349158f06225230bc4311c6d0f1608683c48233081416e800f022e069a087c119098e135425d836906de020c038807d010a019425c810f122a185c5768d9d04ae22543c08255036632aa576c257000a131c25d84b91b6a22543c0825304aa081416e8aed034e06a421f844b0e02040c7064db5800a2f945f78cb91b7e0a5c07691fe8c2f0194042807d00e2020c1b78369097613542638119122a12e408780051c0a156c6da844b058a1c0471c855d23063b64666865b0c2e03b47258be48c2f224430b88949c9732e4675829b0d2617040e54e3982ca38dc127810d022e433a6dac55b000a040c59b889117ca32e484c82971b6a0f2a718c16705ed38362af855d07962ccc5798d9522dd3816032808500fa01c4041836f06d212ec26a84c70232245425c810f000a38340818e050abe0f2c84c8e2596de39a2702c43f02ca38140d74e1994b23a62706c44b058a38166c287009b8b345c12987430f5e1c926c2c59d1aaf2dd46ca885b1121245625c810f18fe37f439287cf04ee) (ReplayFast.packedGroup 6 0x21c44578a770ffa1fa408186e90b42065c5b78cb921320a6c1ea81b30439097e37c82c312fe00ac30690ff195a21c431e8643000a03ec2f4825f089e10f43f48f7f1c7e06242da8ab28bd3001407d8cad10e21efc3de86f909ae16845b785b5997242641ea82fb0b690fce00280fb046208d401f807f087211e41ce8ef3199a23241f945b581f6002c4578a770ffa04ac489829a858700ac30690ff195a1f3c3df87bd0c7a190c3c086f919f600145358f35114625e416188710f9e1e04008800901f616845b78b6d16e22dcc84c8d671b52362c8168dd307a20f541cc82fb067616d47bf911d172204c42f445b581f61f3c008800b072e0e4471d850508ce11dc23d803902560ad412b82770fee15b4374813103120b5c168806710d607ac77588171d861c7416383a11cd50cee2bc8c92858706bc7ce81b10262394c0b48167103a038c08b90490b462dbc5b8886b197242646b3829708f23abc7758f9905863d8c356833b153515e62da911708f20f444b283d51de60e744808373117245fc11943f3960e336418889b107e50afe5358f35000a20742d08b6f16e22dcc65c8d8b1ba60a5c119818904ae0afc0f381311df900ae00586f90056372c38687bd195a21c42bc90f70dc619e43f488c104be178c32680651e1a357c09880051276354e07d89fe8af31c3437c802b195a21c43df87bd226647ec6e5878100160024002894912c606144ad88c30bc619340328f0d1abe136467d85790ad613bc5b78b7116e632e46c58dd3046a08cc6a98827242e0acc726817904ed15e643880110016002437c800514d622bc53b891f0fda03e4726813102f206245588ab51b5e362c11981e71d56156c8a585789aa715ac07c81b9031239e409d813522850ae63fb82b88e1b1be46e5802b0f02002c002870d030a178c3268065013a3c346af8d5323b204c40c88dd317d2405c67d51d9800a1e0400589290e461c843e48937102235741094d53909a001467d918f12751c3637c802b0e1a357c8ec864d0dd643dc2f08d528e1b1be4899800b000a1c34902c6e721ee480e4928682a26700d4013864c8e1b1be48fd8dcb00561e0438686e324061934032800519f6249440888c1226624ea901c6f923f61c343718dcb0bc6249446051fb804a00c432651d98df200ac6e5800b1abe05a40b3864d012e15a401b84e308a225fc82991fa8e1b04c46e586f90056004400580090e1a3b6c86387ad10f6025c0bc856d17f610e44bf905394da33ea386c131109a1be401587810016414c3268f0d232a431438687b6a0a704c43b5800b00121be401b85e1218a1c943e4809723f605e43f987e7086615b492182b29b971be4015800b0012001445f895f1b9619342df80370bc200d401891d920a61c9490190f7240a1b8c862809702f215b42718c14a40b04c400288bf0caa247c3fb82b3000a204c07c8693204a2eb287bd0f70dd5480e37c8dcb0c9a00c40d891d90df2372c32680311d2247f604b856d09c611428fdc97f12fa27d47f351d98df2372c3268031006a16fc4af88bf0056002c00287bd0f7e32b443886e30caa247c3fb825f09ae47640d8800508960acc4578103239147663df87bd0df2097c26b8cad10e2001415980f9115e47260028a5f0b4220748e48b6e982b10e460a51c999d61a626e5c95f117e1be4015878100160014032809d1e1a357c013802523921ef465684d910e21bac3718131123e1fdc12f82b301f2372c0c4425f94d6097a8e4c00523921ff4408881323b2476c2a782baa3b703ec64c51d990261ff466482baa393001444a8bef1eb235748e2cce5020d466e26985a0a32b1dbc04b516f8ad2138a899cce501f62acc6e98ceb17d244ca015c651005619228acc60d0dd544fe8168b70a27b353c893c6f90d69370e04b8005224e0b62271c0971b86001404b801110be138c77082d9224e44f42ce825710be00440028b6f16ea33ac6ca889311221e043fe88130bf207a43ce82c71a1a357c06380b90ca616fc34a45f98012076c2fc513d8b3a2dd46ca889311221d6c40587ff1d85449e6ce889311221d6c40587ff1d862aac888c18f032203a403482c697f7001404b885f09de2dcc5ba8dd31b2a063c0c8889301d201a43c88a8317f5138e27180971b3a217c0058009000a2a6444988910f021ff440587ff1026073c8888d5103b60aec6c98d1aa2231e04008800b1836050476187831db643f637c9110a1ab073c00580091aa2076c7b982bb0562118c3f68288a11b076c0d444e390be025c00284d30b3e2dd46ca8a99012e134c846859f16ea365486a809709a6167c5b88d8b16ea365442f8011000a0b5405f889311221e4c3c387ff09c61c7487e822ca1ab004486a51118ca243663068cfaa1ab07b4022885f000a34b444988910f261ffc76182c7183624dc0a28d0d1bde10fc848508d812e134c42f879d207938f60f581ed1f5a38f2719d1a51449316e03883e8986b0d4c75483b108c925f6846809721aa13542b6885f09de2dbc5b68b75197242646d48daf1ae2365462d843f089625f461a8e3311261e043cf879b23a61aee051860f0c161a7c0ed86ba9c67217c04b856d208233e47a8815112ae1e443c287e31c16101a62dc09721aa15b42778b751b2a2dbc84c8cb921b2316c61ac85f000a204c61a81030f3e1e443c2829b052e))) (q (q (ReplayFast.packedGroup 6 0x5e41ad81970056183400486f90ca61edc01786c912fe324c1c8839702ee12944fa8a6d2006092c2c289cb1b551b2600288110d911ede0058f0d0df2194c3c08179000a204444581e10d9310e48f8844e83c31be44bf800502f220440cb835b0c7a03ec5f28ceb0d2e19540058f0d0ca600ac30681e100163c340bb86e9218a07743db803914da0c7c72a824a83c303ec0058f0d102200240f08c928c7b1144758435b832e05e4015860d0016002437c8005012e217c2b684e31e1a0d6c0ed845119d2324c01b865319f61e044088d9e86b7002c0bc80970ada217c2718f0d0056183437c800501f646543c086530b7e33ec4088cef15310cee2b4813f1e0d01460f4806d065e052c028419782f200ac30686f9032e357c19d91fd0c790cee37c81971abe059c6d0802b0c16183435686530f0205e41ad8005020627fc19d86c9087e34ec7348cb1101d1b260028103102625fc3648cfa9a77065c6af86f90056182c30681670d5a194c0bc835b13fe0cec63c87cf1b421e040028103102610fc7348b6f16ea32e484c8d95052e325c447433b82ce36843c0800502061f24393833b1a7610fa2bcc9ab0af10cee26b8011001206ac4bf802f19f625244b181851cd215ac4618e7916de2dc4428833a93ff1be40cb8d5f02ce3684015860b0c1a1ab4329835b02f227fc8298c789b43114c0d74d3b8206204c7348b6f16ea32e484c8d95052e223c4018c9790ae1c7470e8b919d6a259413849ff8f02001408188130e421f2452c8a6713ea27fc364c963030a39a446186c893ff001443d81671abe040c409800b0df21ba433c88c111861b24734843f0356168401784d31fcd1b265b78b751972359c6ca880f0536289c44788371856455a356c6f90bc617840c288c10e4a431433c86e886b7065c6af8005020605e4409802b0c1a004400486f906aa1ab421f845106b61b240b38e91006200bc32985c7192e1e043d685a10f9e21ec5b78b7116ea32e484c8d95052e0a6c44782571dfa0bdc0f3855b205a215c08486731ef2279a364c1970d5a114421f81790df2357c8b783548d5b05e437c81971abe00ac30682a90c7b00240d781b10dbe05a4017897f12fa324a1aac09708a60aa20cbc179000a002c0cb8edb0256040c409802b0c1a182c00486f906aa18f42f080350ba61a7c86241978056183467d8179000a040c4098011032e1ab442690c511221c9c5f28cb919d6359c14b869b0d2e28944d590b5018e24642ea866d17322dea356c02b0c16183400281791026040c2e9800b02561be41aa80651e1a46e464c821286ab07841aa45d38df200142df85e30bc21a6c0c288c10e4a2eb433c8f591a7e1ba21aac65300721e040d98cba83c30bec01b83d506aa194a0cbcd3b000905e6015860d00161be4002817912c6061446185e30d5a065c2bd8b91027e27fc6d08653230e1ec46e58cfb103a0784364886b0ba5372e883802a9b43001407c813f1292004400580651e1a06245588daf229643fa4ffc9ff02f10cee84c8d8b205a0cea5c8c1790df2357c01586df1721065e37c817900561b7c0cb8d5f172325bc0d741978df2002c0bc81850bc61ab40cb89ff92d629da489c70d1156209c39246ad9db61efc32941978056183487f802b0c1618340bc8185032e29943de88d3064335a46a5821d8952273a0cbc6f90056182c306817912c6061436d819719f6002c002812b03c201fc40e87250f9e03e42f186df002213643568a6b14e2048c32187ed043a0bdc190912e8d5b207407c8e691aa62dbc09d813519724264163829712ca2b94138421d8ca600e43c081b323da0a6a0f0c179030a178c015860d00160014786831f21fe04ac01c896f03c211ec1cb4197800a03e40bc81850bc6230c01586db12c62524305801100161be439387b10ca629c4786809909a615ac2cb8b6f16da42646758d671b5e452c09d81351cb22fb45bd8b9b0baa065c52f8d1d1151065e40e84790d3234d4336417980561834305800b0df2001467d8197043a05e439287270bc2194c032809d1e1a026407d86ad1a4629c4269870d103a244c53285a113fe2dbc15f8cb92132359c3c6829707a234d438e8515017e38741384913800a25fc22a817724061ba2386c83311551ab637c86530132097c04b4179832e1be44388a7110e21f3c10e81970df200ac306860b0016002400281791db6194c2df85e3006a00c446089110cf21ba434f8f2f058605dc3fe8255116203e425c85a116de32e414b90ff0b422dbc84c8965239236842f4c2710b6b45f43364105820a2dba0bcc02b0c1a05e487f42c3904e09dc1594179843a002c0bc8f0d04bf476c0024179843a1be4015860d19f61c840cb80110ca616fc2f18037118219e40bc8edf10e21ba40bb800501f61f3c3fe88270ad616747648b6f00ce32e484c829712ca3ad480a417990e219e43748011001600240bc88b110e219e437481311222001407d87cf14ca3cd42b6859f16de2db45b88b73197242646758d671b5240b46e983d107aa44740c48439072e0e4471d89230a0a119c12f87fb04ae0b5c168886b044607ac7798eeb1192205c769831084bf1f3c3fe88270d323fbc610421d832e1be4015860b1abe194c2f080310e4a21c445889790361065e37c802b0c1a0014321863d0f7a1efc65690ff058625fc12f845309ae) (ReplayFast.packedGroup 6 0x6b22bcc005102225f4081857914ce134c2d08b6f197242646b382971356289c5c890b7215918fe321863f0ea115e608188110f3e13644478be517de2f9c65c90991ace125c8168f4f0af11b464be816d0df225ac08f86e70c1a33ec020887b109a0c84002881122e62a6403f8be517de1eb42e5cceb1eb2172a08fc97d008221ec0b68979064200ac37c80050da219f4069811f0ad61b543d684870ca203ec83846d589a6167c5b98dd3035a03ec63e411f92f20014530894711aa1934324811f0f5901064be816d001a25ac4bc832100561be400291210dd619f433d80dd01a6182c30688c10e4a33ec46a88d30efe299c77e86d50f5a121c3298041133b08dc3a846d58daa085246cc07f23711dfe5368e6918f22dcc3298dd30efe047e08f81ac8eff0194672848686430c84083474d89b60a5a190c3210df203ac70486db92d603621f1c00f07af3b6c85d40d98df238246e78a6d01b10c8688386f901d638245338a650ad60c84269859f16ea36540028a5907ae1e0480b43d78df203ac7048a6714ca15ac19084d30b3e2dd46ca8005127606148948721126a3244426842886431be40758e0914ca25f45338a59058a441c4b5874c81d734ec1eb83e3030a257c4b980eb06421b6c7b643218f861be432488d920fe3cac275877f139d03ae1f1897312be061422483d71a761f0c2b5844b0df2001407589971ad2352c25c84eb0b3e273c5b9860b1ba63952075c3d71a761f0c224844b000a0f8c4b9895f030a15ac01586f91d920c840758b1b2192431c324800f204623646a5823d0e0d0c8646187c30c1e182c36986db001e3a8c4ce83209d473a8c3924ec9800a204409f885f24962a6403a8bef1d7e370a751c0b5102215ac1408ea301f2211c2ce90230ff62dbc5ba807500d2280c65c8d671b2a0b1c511829b112a30a4396847313253a8e8748ed28e9b001440887c300561be458d90c90c92003c05a816d0dd61b9c82690c501a639dc3a68745027646ac75143e388920f5c69d87c30ad6112c01586f9000a373c87f897912760f8c06c88110c1a2c6c86486492252003c925874b0e9a1d146a58ea309723f426e5c16d20752fee5ba8d950de743e444a43d78892135469d844b00561be4002856b1b9613bc5b98b751ba6365483e8bfb0de60f5c3c090171b9d0f5e2b583d70ca2192472a8edb0bda1d343a281111d450f5e307800f21d23bb41398ec907ae194c158874d0bd91bce2b584ef16ea36545b98dd316de32e4409889113ea214442b87910de61c72776c1111d9209cc32985df192a19ec7694bfb827e2fea769c16d218a038489082f7076e32c42c54ec980ca0dbc13983d7056e0ac411b8749218a1c1a1ebc16d04e6358c1eb86d501c13956328864900ca3b6c2ef8f5b06de431407180f904e61c1c6ddc2371b75372e4b780d89abf357c002487190e2209c4554d9f9a4622c269dc96f1a7536664d9876114ad34ee69d80d980561be400290ff1276183406c8cad1abf194404c912881b31c8443890f70bda1b8c06c90dd0c9934ee22580050892134c03f856b0b3e3d6c5b98b7501ea03a46e98d95032204ec16390e71aba22443c9878719d32144761435b85ba4922015c02b0c1a0d6c87f4cb18db61b7c35646d58da21b5435645a9801243a4831854f056e0aec13b81dd0e490d6e015860d0df2065c1ad85a903c233ea63ac4d70b3d1ab677e84ad05ed174e227905c8b5300246af81db1d2107860f08179000a204400880fb0b52174c03f8c7d0f261e1c8b98ab3213233ac34d86970fb23b0c7e68b9d0baa22dc180866d01920f3a2e9c5a90f02001407d817910220d6c015860d0c16002c37c8edb0ba516a62d481e1000a03ec0bc881106b6065c015860d0c16002c37c86c91db6073c3568c750ba7194c2f090c50ba531d6002881101f61b2437c87c30f5a21ec63a91710482081c857811c98eb001440880fb0d921eb413b87c30ab627d430d85a7056a25ac02049f59b3213ba356c35b032e002c76d802b0c1a182c00486f912c605dc35686530f5a21ec13b86e91dfa0bdc49284ad06ba43b22d4c1e1000a03ec0bc881106b600ac306860b00161be42d4843d02ee1ab464c8edb0ca61e0485787c28b5307840bc84550b521e044fa89ff8f3e084a4fac19706b600ac306860b00161be476d81cf13e916a60cb835b03c2115400280fb02f22044015860d0c16002c37c86c91db6073c2d489f58ca6364c92680310d5a38544e5c2dd056116a60bc80051022272c6758be5111621340cb81e101f61b240e7800b1db60d6c22a86f90f5a25bc13b89790f6e44bc2d285a90bce0ad41748eec9397065c0bc80051022078407d86c900163b6c1ad84550df21a6c34b85bf0caa194c3d6887b12de1ba44bc87b7225e0ba42d485e68f6f45c4120820722d91b2663a8c7c83c305e4015860d0016002437c8f0d0f6e194c3c081e112c6061418f8c93139611420f0c00b1e1a1be43db86530f0205e4002881106b6065c015860d00121b2442681e101c6076c01789cb192605dc37486550d2e33ac5f2889483c3002c78686f90f6e194c3c08179000a20441ad863d1396078444a49cb800a03ec4088439089e22545f28bef21323d646df83d1031e0fd42ce47b7800a05e4408835b0056183430586f90bc200c4862863d01f6174a364c00b1e1a)) (q (ReplayFast.packedGroup 6 0x374c5b98f4305ae09641638ac121320a6c26e871703ea0ffc6bc83d5127d13768388005008604fc0c78ab3156236a42bd82d719d601ac26e4f43800a21ac4368a8f09ba0a5a370ca6b089e1b8279ac94d22913aee4a68cd89bbb1a6c0024ca1819232826ebc409129a19b2547c6fd000a20742ce8a8e9b87170c34a4d7994ca29ac265859e9aa70c2c23891f89a0f0bec1c74c138992165a53dc13f0322374c5b989db8af6167404b490d8fc62952399cb651826243236dcccd164d1b4e53291aa802b005404343f3903a2892168c81d1ed1086e40e829a84170cc47b588b900ea2b647354043812e04fc02190711fa503668388005027e217c40991a8808715ec09f80971e0e0364021800501f60c8206cc04301b2001442f857b027e255c10d80751b862bec6d48dd31d2e2f8c0c790cd0d1a2242021c0d9012e010c37c82d120d205e68e480048087036404b800510be15ec09f804302f2082c07a80e901f63dc452c90f91532492c5f78ebf1b7e0b642cf803f0442021a105c33b012d05e606c8043012e15ec09f8f07000a03ec7b884450db5010e04b800510be15ec09f895702f2082c4ed90cd0d8e03d4074868d24962fac021808682f30b4452c817885a3025c002857b102236120bcc179012e001416887810f863d0c07d8d0682f3025c002885f027e492c6eb88110f02296416840d99a62036404b817914ca1ef4168c95710da15ec09f82d100ca19442f790590d8d0b464ab886d0af604fc0c88f25156212e48f041799a6205e404b80d912ae21b4002857b027e082c86686c70cb6195c2f7880918ea1ccc5b68b731b5235c46e982d119be0642168c95710da15ec09f8a5f1e6a3c940398ef71f41082e4ab886d000a15ec09f8bb91d2e3d6475f8a951b7e31b40c8818f05b210248808d6501ea03a401f8fa482f303644ab886d1a6200142bd821b00ca3dfc105817914d622cc45888271df61dcc328420b9a622994105421b827e0dbc7238ab11f1a36a46d78e5d05ae0b641478409219a1b1c28a83310cae1d946ee420b8f7a019403f90c712ce22c441387731df505e64ab886d000a15ec09f84ef09aa41945b68f251b5236bc72e8d7100d201d416b82d9080e43348be80c5123a195c10540d98af604fc8ca8a7714ca03642778b731ba6086c8ca8d31000a04fc0bc832101f6354c88e806507c6088e328800d23a9086e0028f7f1f760c8206cca7714ca465469880050af604fc0bc91d91e6a31d45b88b731b16374c06c821b0f0232b43d888a30446193446a85ec844701947868189046a09ec0718a7a843734c4002865100ca3eec49d8d5e81b315ec8ca8a7714ca34c48ec8c7516e6374c5b68daf1e6a05e452f8005027e183c305800f016a086c03281891f76038c222809901b21c944a486df0da609ec6bc84068437183c306857b18ea2dc48168d8b16da36a45b78d672132001409f8ebb01f63eec4b283d107aa01cc03382fb17da324c57182d103d607b410d82231dd620141f94ebb8c1e183422280d91d76324a8ecc7bf069a202430791d58c16450a832d06509a638ba8e4c0fb1b9d3eee07d8fbaa35724fc07589c8a32b29ac53b518f84a609540e981cf0e4a0834007517d936621ac52b516f936a12444f5516d83a60aea8a1c87114de1a7a873c1d304a90b4616890e705b144ce0dc81b71699444e3a78d4aa1df1c7c8ea50e790ca09ba86ec9af14a1388645591410e4e1ec47108f64a177097443282d6a02b26cc80a4ca1923a0eb4650866c9f1b02ec0628f8d031d0a2629580db051142de5db86c6a15f17d42f99112a0e303e400250538762108a550c4c90b41284e509872487c30e541f08392810f3964550808684a3085c128504d930a289a81dc1e905b1405643581ed14ae479c16c40b19d5e02c2801cb251d9d2e260f48fa48c0b0c5c01d80aa80a322e466c8a8317121814028466f8cde1aba092d10d205a0df409289e49fa326c45e34f798802102448b83ac9edb233418948e391c6010c74e4f19898e1682776c13900d239da76bc9971ad124f607b893c9da723b40278ed69cbf1cdc00f8e5e9d93135426987c09d4717cc78c4e7b8bbe193a69dc2f705f209dc73d4cdb8f0a222a58dc2df20c60ad24ecca0919b62592191c00b064604ac01c495b8dd21bac33e89d88cf3431437486eb0cf21cfe30587248da3324c0308390877f431417681d91e65047e43d867b05021ba4070895b077d0106020897912c600ac4be81870df21cfc58d8fb71d5212ac08f860f0da1047e375811f21892c6e39f89630df2001458d802b12fa061c4938e55001e0ecc06f8b3d0dce1ba4306887b19f6230440888d50ca61e0436487ac8e7f258c37c8b1b005625f40c380050e7e249c69d8e55801a183c8774d3b800a1be4015897d12c62c6c39f8065030e003c1d980df0dce47dc306918f19f51cfe032818704963edc75480570ab612ac7d3800f01521cfc1ae860d0dd643dc86282ed0f5a07647998649097211dc3a28f5b01f217da58dc963005625f40c386f9087e06bc606808d035a1cfe06880d322ea3edc373845f0da318341ae457990221a6a08fc6510e7e1932020c97d00561be4002896b0082003c3078173240901064b5897912fa0c8437c800d02da010442690c50e4e047c373860d19f61b4436a85790eff028c15446d583b6) (q (ReplayFast.packedGroup 6 0x317c36cc599097e3da2357c08101061fe418f86af081a1ea436c87c08ff329ac27c912f0de3113c2dd46d9800a348c37e8aa3103a03e4179806b00ee3fe45d686d90262312a36cd0a90dd1103600280f90dfa0bcc691808100ca3c8c12a8a71115612e43fe85a1081a2dbc71f86cf99d642a2357c00501f2348c04080830a5213e411c8eab1dfa156c0988f068cdf03e40c745299a46020403286b10a5241345568bf3039e081c102800f19061192294c06501021ac469185291f2a1ed411d81e51d563bf401a802d0ab644bc0988f0701f21bc4669866e8a53019404086b1063e348c0418253040a14a439281e500661bf445587e90dc61c1430f4383a2922dba18fc08100ca0e0c358831f1f2a1c9412a85298e921bf4797431f80ca020404183830db21fe43588d230e420c7c12b82830fda1fdc23282071a2e06cc0f28009006a00b43658529103a03e437e8e4d0262376c14a45298de21aba18fc0650102020c1c186d90d62348c18f8eab1dfa156c89781310d9e25ac78388af01f2334a18fc72100ca020404183830db20c7c12a81e50106020403282550066081410382f30a521b461af83928a5323d41c9431f80ca02041c186b1040a1b2c103808305e6348c29487e9114239340c3895f06be061418f83928d9723cc30f45298102081c232820500ca020c1798d231906003c29487fb0d9622bc0c2895f12e60c7c36845299a4614a417b86cf12d622ba641c16d0cf6320c17b46d98d62348c8268aad04ee2fcc103820508ca1b64242823b04ee348c79788db0d96372c641c5290ff52fce68b87071dfa073c6414aad9f2a439c39246d98a4614743fd86d905ed229e5318ee68ff3020469180650706307c358c2090f52094a1c1cd230106020403284b909ce13e4232838302621b643678187081a1ac40d98247039e3cbc3fe85a116de32e4838829a8d633c8c3d48f9505063aac2ad85290a3a1fec2428cd301f23c1a206c4b91a4608241208f2f1226334c07c8bf28707348c0408fc9048208e41798081010613e469180651e4608241c182f70a3a1034242d04d0569103627c8209097216845b790990dfa3cbc6cf8cd301f206144af89730da20bec1ea83188707082425c825704ea16845b78cb90dfa3cbc3fe8cd301f20a5a179cd230102020c0328177081a3e9c86882f905ee081c102846505e614ac141800f1f2a1c940eb825512c63aa41c1842a881b05dc69180810106019427986b11a2e179c77e82f904a606cc240848504ae156c2c2840d0f523e543fb87ed0ff20a0437488a70de2207465546b19a4605dc04080650106082410291fb23fa1ed42798aad001e0c6c9018d3b23da393437886ed0d6208ec8fc812b11aa00e2556c08100ca020c6918209040a47ec8fe823b1f2a13cc0bb806b00ee02d4140800705ee2ab42ad858502ae480c18a847f063a1ac437488a124860ad2901d1ed081a1bb28fec4f302ee09544d1848503b247b439286ed0502103417b51fb8102082404184f300ca47ec12a89a303b219ec39251fb81020814104808309e605dc69180651f2a19ec3fb800f05ee0c6c8f6840d0dfa1baa8fcc42d072d103620d840d0719268e12a825303aa433a453c4f302ee348c4d181d504761214244800f05f228f41a588a7071a103437449a389e605dc68b8205001e0c6c24589a30d621bb48f6c61f193a0e4a7f2cfa705f20bdc1038fe49b67063c0c9803d1b65479e0e881d31f4e431469d51e18fa61f8414951db8272019c0c54cff99fe0f528eac8b9136a39aa8e4c3af165222e28decd15110546ae098842083331ebc0cc48598f0a216444951a9902a32a44ee8a26a29332e414d514380ca41e453a5101869a0e5a85bc435023a38ec1ea82fb071927c63ef8a1e87af03d403a818c84471efc37b822313e20f5c8a149f18dee27c2111c6f70f7e088a82cd14313e3182c32848ed91da013c4f8427984f20ac2217c545085e16ca826c82710661c92398c6950d2e1cc42ea4fd3940a2942351c0830d453eee2fa826283030bfc2e281809f1b03ec83480969e6b1cd42ea46758cea19b253dc5c50b82452c2998f3481b31bf451790908087010c06c808314f53d0e26385969e771e0445844dda0e203d47d040d98af604fc06c809710be137250dccfb11f22b7226ec0050b3a3c1c5ba80fb1b2a10a206cc0d9008629ec040857b027e1374547886d12ae286c0c78ab11b5236bc16b8f3b018a101a50dc95710da03640218a7b00d6020403b80050af604fc07480fb1e762bec6d48dd31d2e44245b68a1b0d8e10242cb85f309223e9279dc04300d601dc1638ae5159a255c4368081000a15ec09f8f3b05ae3d0c137871b0cae0804866849b20722ee27a1c45b0a2a080420385f11af342dc59f4a8f8dfa46f226ec04300d6020403b80050af604fc5328a5f14d63c1c2ce80e901f62dbc5b682c71ace36a46d78d7109ba21ac4328ec3102e413226ec2c715ca2b346668b270af60b5c16c81f51ef209bc24d871b040107d622d8459226d03660218a7b00d6020403b857b027e41c406c818f15662ac46e98cb919d636a46d78e5d16e63d0c16b82d904b2333458881f512ae1b1c20485f309360d120fac043027e41c40c78dd316e6036453d80810af62a3c06c804314f601ac03b813f20e2063c5588da90af602045598cb919d6) (ReplayFast.packedGroup 6 0xede4bb834f24960edc805851d1b9e11942a99066876f156c1a78005076e036c2328207095e3bf46e08d55048a0acc4098d84a497118422f858a8907112c1628713023202546dc9103041a354404482170766492c7d3848312da43fc4bb8fb711f227e2241c3610906197a925cea9084225c486184b3096237ac6e05067840e09cc8038efd01c212bc3f781991b81401e1038273049d3c9e17c8ea90842081c861420f9e660ac41598d63041e413271cc1d3185d379e77e81d321891d9e3c788368a771b2c7264475865e3de21dcc6590d290836225820c864f296c7a942798a7209e2106c217023202546a880891e2a13dc275820d047a04341db900b1a6e1484128832707d6054427e85690972358c2cb8b6d1ae239746d78da916de14ec28680b5000a419c4ab90bb191a253c8f584090ece446c23a8c38864f13f410b8119012a35440448f1509ee13ac106823d1a6e148412885690972358c2cb8b751b2a14ec00291030e26207480342519b72093a106c3b7086234141068d37064e197a106c87921863aa208cc21704a212e478a84fd000a112c881820d1bce492c409885b11222f9465c92530c2e161c1dc8e3901c6095c14181191e4d494e2b58e02a49714e408d8275034e494c1584de784a213f4106910310ba15b46e780051022379a106d1030896094427b87c10e2629947028545058a22c408d8117078a1f9c877820d0e49440e22582170e02382416290cf92fa2992805cd1f064f235c1934f678862461480581ae841b1c7c10681e51e453c9e14981991e4d314637d8e908efb15a42cf44479be23142128c77d088e085c4be8e0910ba1df422382511ccf025c00288131cce2242704c44b0e023822738c961139d330e1ef8fb6991b15a40a882d88efb09443e0825304aa38143a48e70888f111c3e08253040a0f142a2c44b0e2606c2223c2510a8a36e4223877d2495111e2a28db9088e345c3bec2051986003a223cdcf03661df442d845f08c215146dc8251102a330c00789a3040a1e046f584471116038c6464cc3821a112c0d349cb8e4a076412a477d84a215146dc89cb249608143be800e9397094400288130a8a36e4230845f1396003c4d182050f02066468b887b036648c417c8257088e038c6618292888f185c0d3858b088d272e2a28db90efb043438081a88a8b045c30b825108963d9c1a7800509c7204c8f9434f94ce2a0213dc1d51a2d02e614d8295017209c2128c44b04a2046c0d38217039e095468b87c104f6358c10385450ada138a13dc1cf21aa272a128c11b034e36e404b8d05184e06c42b4871321f2361210bc44313a213fc1ca8397062e0c6418a8251023637f40d381b11b72341402e8217001e094c6e2827b0f5e25dc3be834f21fd1df66b1835f056e23e483189ad13f1094622189d109fe0e5c18a831704a236e40d3924b021a433a1a8ca650e263342128c9d109fe110c1ca92550e3e1eec1a8877d13fa1d3c881825086a313fc1a88394a4ab274427f8443072a0e5c18b83150632079410b8d1686a30d4487f477d91f243fa10bc0610962085c3be87af13fa37044d68a58a497345c12987bb03c9492614d8297018e344a923c8e90ec63aca91fd0631a3628f291ec1b7053522d645a8892a45f1e5c0dc82349b1f134c042919b0f1607b46c7522386220f52910c169086e06ba47dc8fb072130262268c089c37102420383311c35486e39c829aa42329545a1920f84ba1f5414b520d868e481654288b8a407213472651fd873210828fdc1e7046147e6269919b1b1a08d26b9ca251ae6293a8f6c301079903f617f80fd19fe3d3a8c6cb4f13722fc28a4d0f70dd2183c30687f3001e230449380e0987f30fc52b4f739a2e3dcc258838ca23f10dc2f2c9d1034d12d627f8dfd18f6094c6e0877d096a273c45d85e48403127c100511b86620cb44e0447596520eb4203840302960cc41968a83189239ac0df8303131e131c23a510f89760cb42cf910f06ed44162558358a1cf054436250b387aa463434d50a9932a14cc6154ff9902242ca7dcc37108d23ee2773c337223d33c66df8bac95fb204c678829b15e232e47eb8be515f933c6397873719e1376e3ff86570d2d253e32c894f0d89371e2b18597092210226bbc4bb2235354e14d829704e2351c57181c3169d1fde0408ce51d8a18e2206c2fd0819142e1bc840305fe157a206c4cd1c5a371c1bf42f38102020c17987f8863f11a46a942f38a160c7c179808100ca10343fb4cab97961ac47ca872504aa094c0eb8207050a09fc2324bcb8d6209dc55647f78d62348c00286fd15462f2c7ca82770fee03e471f8c4a97971ac412a88ab12261d243f68848881b142c18f8d230102020c273846504ea0a0c7ca80050dfa10344558d9f0e92212452f46af805e0e5a285cd2301020194357850b04121ea477e8529a49a061a285c6af05e6020404186fd1a4601ac03b89130a16091c294450b8dfa348c4898f95209a2a3c5328a5f0ff2019415a82c30a16147488284648a17038c3e787810ad6001403282f722e204c40b98187040e0904874802f08ca143429187fb0caa0e4c195835f11be32ac40b8ddb175a311c6e186950c5e35dc285839f140a25345e54d77897e132c767855f160a0c446bb4ddba31236fc1e88599097e132c2af4cab8d2e23ce5d68fd71b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bca1b7c44b1a1a2b0a050c44b012e028209fc10706de16a4019813f000a03e42338cdf0cde13247a0466f8892028689780a08b5316a4109413f8036010c09f45a9806616a466f801b09923f047ce893e8b530dbc04b413f817604fc1b7c36f1b9d130e5ba8d9516e6374c00287930f0e1e74075814320e6064407a80e900ce0b1c87c8ec30853213c448436f8066132400d8005102216845b98b751ba6365444a88910f261e1c3ce80eb1efa41cc427807300ce03a466540eb939203ac222413f806602ec264801b19be468c7be86fc8177112443440338036119c0028119006604fc22484c308520dbc5478dcf0086468c69880bb115a30bc0e9809909ba0c166c984648177020c0a184c70ffa15ac4ab859916de2db45b98d671b5e374c2038409031a0f5c05d86851ed624242e1898d060a23421b7c429003600cc09f84490986131c08c800501f216845b98dd320e61b4c3d3808306dd10a6019813f08923c6408c80330852006c0028dcf16e6374c83e808303221acc5ba8d9516de359c408889511221e0c3c787db1d8510a62148033027e3c64224442996e62dd46e98d950852001408c801b00660c840a1813f08923ee442a884f1d86202c3378dce8987131c08c87c30106130c3be8d9106dd130e08c87c10f020014261814321f23762261c1190f821ebc3c084c30262061c6ec8811102616a2261c19910f604643e087bb0f02353c5f788950ffa2044409854f04ee48ec11d82b4827f046400d8033000a2f4c26384c30f0206643e187c10f76020c87c8dd9112a04c40a1813f17de21ec6a7cf591b7e064c2cf80f90ab634ea5e9c0971501130e08c801b0066001426384c321f215ac929859f10b6215c4288b7316ea27246e98d95010641f444a819113871e3c3d1c6b31d8519be26385a116de2dcc5ba8d671ba636547dc8891112a2f4c42a87a30b231cb451344c38066131c261801b0232010c3d381430ad600142cf8b730b22374c33747a78dfa367a2c8c119008625b48d144c38232006c019846712fe084c87f8dcf098e130c78a85911ad226048b18005008615ac2cc8b6f1ace289c87c881d013213722c8c8df0066131c08c801b135e270c47b80430ad616645b68b731ae2374c2c8853904ea1e9c6a7848503a630d26a7c4c70ad616645ba8d9516e6374c5b78d67000a43e49299017032241f45138a2510ae1cb409d8135131a308a61ad04d185e22b23d3c083219234c430ec9571d05164600280f9204641cc86444dd8a7209d40e98f230562081487444c39b9e43fc10980051b82352c4e2898122c615ac23287210e9e16645b78d67144e43e440e809904f2463a019c1190036119c002844509fe010c540856b21fe373c0198dc11a9623e48b1838f072a1d1c3a783e700ca3cdc81190048067006c222811900862a042b587810f8243e46e4401b88ce10cc2c8801b127e1ad469887130c3a00cc10990ff1b9e327483284c30f8213fc6a583950132458a261c0810992050422c80050846156c436859b16de2db45b98d671b52374c16b84c303161f5c26e461d8036119c0198352882738ec23243539f4e10cc7448ff521fe05ac64e800f08460c5c1d89030806725b435a401b8d6a25b400d85910d6a34c40418433225a119c002893b042643fc6e784c7135200cc6a78d911e3100ce7d3833302e243a40194333986a3e22019c17102d6003c01983b1082611944e288fd0c3a1c7c3d3833280673e9c211835308ca358c13a8d1f00660ac22c8cd5720ce16440028467010643e410984c70b423d0492b8b7316ea03e46e98d9503222244098884d10be3f926abd0670866272487c8213098e355c2d050678d6a25b4833507589fe4402833c433000a084c87c90ff1b9e32744fd842320cb0ec41ed9031995e0e3a4fdc4670ab63e9c42f8a9917ca2fbc6b38dbf22f2166a2c8c4331c12046400d89fb10b6132435a8d0d0f3a224c5f78dbf12da43fc2cd8c9d20b504be40e9030825704ac005812e8b1f163c231859094f7170c53d442fa16e10ba15fc2bf14bd40be45192169f373e6c2a44fcb90ce4822661c43319853ee61eb911097ef014c5fb418180fa06027cec56920c91846006861099471d146514be197c200121a8c45106a13b9607d8ee481d703ac219429190ce0a42084c577021139d642d92449ccf1e6c8e9457d90b615f2727c85b23ed38fe0a18e3e981f050c8d6499f828646ca464d0711f9509e608882788f8f23247dc477f82ee479a381ce130f8d1a9e37d8f9c8cbf1bec3bf45f7801248c2289c2a70d4d138e21e907489071c0c905443789ea267a0adc43702b50ede37d8c0e86c334dc2fb434f806640ba10bc52f21d5006e704800502321ad46868713010a1e741098dcf21fe43e4269889517ca2fbc5f48ceb1ace125c6df8ead046a08cc1068da71c9e006a076d17f1171006e46f801b1326289a00dcc25185630b45b18ed90cb21a5c348801b145603b42cd8a250a2645fa106c5c3121218ea08cc20d22060d3c10b8119012a354422590cf076e1ad4389885d1cce0ecc68290ff12da3aa47db84ab11f2358c4fc83610cbd0ede2259103041a0edc3e087131b8225fc4788f80876f0d3c04b85692206217487c8e74869f04648818005089608346a8810d012a085c1628db9069e1c4c24183b709c6154e1398dbb049d) (ReplayFast.packedGroup 6 0x82443e86e5049d284e3728129049e03441048a130a612bf617b8eab0412418c15a82b7039e033409446cf8262050c17b90d1218a418c0e982b486af1e143c885328527204c08380fb0a5615fc286829300220d5c73d84f9089e16cc2dd851f14ce1b3c4e6885b11222bf45f28cb919d6359c14d82970d2e376c51380c704e2261c5718abf039527360bb896304951b3e40980fb1f66212c672818f026200f435982f71506021c572884d23961e6c5f290b71ace1f5c1384357820e14ac2bf8537213e248c2bf853714c216dc25c843d089e002c0048ed3032e41cc0be8dd305ee2fa46e642938afe1b3c29b8a610b6e12e484f843d089e248c083881301f614ac28684631da60a4c0c79073026243441278205139a0d5c67d896f0c1a23f2149c8131566374c65c909919d62fa488b869b0d2e224444a884d0fb21e143c882f7169e397c0c38ae30526196c13846cf820e04ac40980fb0a5615fc73d84f9089e16cc28f86cf0262470c0c346cf85ee093c42682051122003c5f286cf01c1212e5598ab51ba632e484c8d67205a2fa414d83d523521a147578d3519520c7c00e884a9cf7041c295857f1cf6084a79dcd2b04e13c9e5598dd3197242646b38be905360a5c1ea8a27195222443ee82ff0f0a19ca73dc81301f6394488b83d505fe33bc5598dd31972359c5f4829b1a6a212c6544cef81f60f5418082ff07a2204c0c9818f00d2020c09880c105ee2a0c4268b8123962bf42ea8cee9ca3204c5998cfd1e0a2bcc6ca8c5f20fa0a6c6548d35144e11cc4254a15917a2852537c2b705621f9c6a68a6e9b9339745d14bcd8cae196c665492394ba2a9a3a7c209179a3722366c923142914be32986cd0c9d14ae295844904ea425c13a80f708c209fc14190671e4e13f429585b109f21eb476d85210a5e095c2bf843d0e9e1c941048f2303660a4c5788dd3031e41cc09890d08e9f001407b87ad1db6095c39385e1050a003c791803b03661d243a78293147a2bc45798dd31fae31847cc8fb320fa394434d45e18e3e001400481d70bc20c8c45d8e7b0c42065a793c7ad1db63f0479d82530e4a075c142452b8afe09d429585211f8e16cc27c84fd20e2095c864829715e232e46e98be50326063c44a889100ea04c43c88785109a0be410290311e4d419e13a85210afe419c2d98fc709f213f4041879b219222545f78f5920e2064a769c0830f36242c44a8be91d5a18e45f3902d13d61d8c5f78d7f193e37641be80e501e2050c76950c9902a2982833d067089d42de07b889517ca32e414b50678afe09d429090b70106419a85bc5b7154e13e484b8083193e03dc224509790260012833c00514ce112440980fb193d40c63598ce89f833b6c3d682549f3b014c0be4f3b8e3e08248a34ee788922a02749c7b5106222b25faca63185e21cc844883111662fd417a8cdf9432337c2db42af8dde01940028a6b1d2608f411f82af0de216ec5388099087a21340a18957031a3d147a38ab31562196c84c8daf12ca445c78f8ed50c024292749c6ef14d61bd400280651d56093c617908902621c9c04c88b3233e1ff468e87491e6612e427c84fd031a2acc5588ab5213233ac6b38daf221a40b41e886971a6a03243a88edb02d6255c6f2c5691da91d4634d890b18023444773837c8ddf34c46f28eab049e30bc84488990dde13e437846ef80a6384c098800500ca077c056817d0dde075c0c6843d0ea20acc559909f1302359c40e8a269bcb29ac11e897b0b751b6e36d83ae8de329ac3784cab88ca09fc1418f371955372610382051c2a46626cfccb9213233ac14c84791d6a1a5c2dac5b5172136463368d5786222c0c5cd4b5f96be1a5a6a7cd4f14d634c44594d4f9a6213e412a8749185e29c25fac53714c615fc5fa4cbb985e20c45318549197615fc13a8fc7056a1d0c8914cbb8a9230bc418887314c6286465d8cdf934a44ba65dca63185e20c4439854914321d048924bf592f63f1a5e9c5490b6d2c4e75582f901aa0a1a550cfef052e0a6c12e913290d31bdc4544217856a41dc10b47af846208d401f82028efb0f2434d46d387361574203466f8412081c10290631a36076c4224573932e352a2b4c33112020df20c1c6590d2d04fe2298097225e15ca057c4c70ad1028605082131a1a06dc00d800502062a845b78cb921320a6c40987bd222e029422890b0814306dc00d800502060284409879d1975028600d8005020602bc09f80a10306114c22884c90ad3168417e90968307060c06c413f815e1c4c21f813f0707417c848413f836e006c0028103103a0a6c5778af115e6362c7eb8c6122f2289c4c7912d0d361a5c2e2865b0cae2c4c116862d046102be38989a70143001440e81b70036040c10984c90706168200dc467006604fc22580a10e261b4c00d866f2346087c0ca81b7010a02648fc8c2f1e75006e09f80a10da6006c704803308ce02bc0c1c569042502be36987131c12112c343811b0362383c0298099015e060c0f180d504f20acc2328caf17ea41322b4c4c90af621b40a8895708ae166c5b68b711b5239746b88d8b191a0b5c85d8a5703d207b412c85688da71c4c22585a98f7a24ec6798d5e8ad31b1c2f989c1189230c43cb8ec7000d0286233813f0142006c2d48569006613246f28e928b5300cc233813f014213241b7879d038a)) (q (ReplayFast.packedGroup 6 0x1e9c231840b19aa0fd407b813f0afe120c27887491e66095417586ef116113c6231840b19aa0fd407b813f0afe22b445982eb0dde094a241c72708c6102c66a83f5025a04c409f84b909f213f424181b30e9222cc07b80051a622074041818d15662ad465c8ceb1ace443481682990d2e34d406387508907118c2058cd509f20fd407b8131027e120c0c6806501063c8c1758d311161120e231840b19aa13e427e84b90e4e1c7c1fa80f7027e2acc55a8ceb221a40b424188ad11621ff466986970cae34c432d80830ea1120e231840b19aa0fd407b813f0afe0bac1578f22881704fc2bf84f1185e348c84482eb0bb617ac2db84f908163c8c157805307ea04fc07b80f90c82120c0ef817c881704fc2788c2f21120bac2ed857f0bd616dc27c8bf5154e12e41658d230e4e21cc426813107ea075c3a488b30816003c01d817112ae0014698844901f2242c04186371e8e3f647a245eb827e29aa2edc1591b7235440eb8f2289e304fc2bf8eab09e229ac29745b183be3e72297c5b7048222b2278c4f10afe3aac10485d902620fd409f850d19a614bc07c85b114d616dc55384b909f2090445887a71a62112421e890b010605f40c680b5156a44342ed45b1827e15fc2d8452f827e15fc0ac8d510a5e16c65358fc68a5f067c29785b7048222c2297c5b111460952278c57f1d5604fc11c8a6b0b6d102e06b86cc87eb04fc2bf84631c2a09d41498c7305ee08248268485056e08e411d8702852730bc43b81d3090904fe2bf8463052604fc70a827507ea36e412882f7040a19bc0ed8a6f0e9d0fd608a84f0827f0a4c2bf850d08c20fd40028453027e204c84f85b3097213e4205852f10b6222c5f28be71ace40b42f5836f121624cc60089ed136a26ac74045eb8526114c84f8461027e15fc1fa85b3081600144098fc70a5e216c4458be5213213e425c85eb1ace14342918a268a5f15fc1fa829308a616cc38083550c0209fc0b391d08a47001408183d10732204c42d888b17ca2fa45f18d671d2e35c4297440b8f021e6c0518d0d035e3a946dc802d0062471c79143f58a420a4c2bf840b049e0fd40b2440b852615fc29084530bf616ec300835509f2102c28f852308c604b466a82050d9e05944b443558e020d52367c4530b76090411c82050c0220543678be50e7a1e6c7a4888a8e7b34340d78ea51b7200c41248df48d9f090411c8209000a211c0818453102a42646758d6708f21a6c34b8ddb1d5e3e6432a8f290e4a1fec42682eb1ec606bc686879b246e24ca1fac57f0526148422985fb0b76180427c846319aa0014081812d0816205428682511d56093c426816707ea3c8c0168ea51a1a1e6c485888b22a22f945f3807119d640b46b790a7136e24ca1fac84d09f212e440a8781111617ac5f28be917c642646b38e971ae20fd45134601812a08f412845fb88c604b4002884719aa040c14984530816205428f85210afe14342d78fdf166e222c5f28be917c642646758d671d2e35c434d8a270b7e26042fd81671c621c0412790c5035e08fc4ce45fb9f32289c297c00508a60fd40b2896b04950fd608183d11d5e34d44ab8b430aee0fd474082d10a5717f4363440b8526118409fca67027d0f060e7871085270014083852b0afe143423182931c2a1b3c3b982f71d5617640f38209081605dc6e581870022073c15882b51c2600c401783c10c0212e427e82410da217ec041852e8da3242c01545fb8bf6419c6a643c188c6385427c88db0e7a1c943f58531078222fc368440b8a5615fc3b98eab0412176417b846305263854083840b09f216cc21a86e502fa0adc15880d703a614c43f58724881714ac2bf87731d56118c1498e15081608e4300c5b312f216da205c52b0afe1dcc75582090bb20bdc23182931c2a0ac415a92390c02090439e85b30e4a102c3f585308c030a4c29584631c2a0ac4083857f0ee60bdc06681290062004470982b51d5608240f381310d9e204407d8703097213f442d8a131b9206345598ab1156a374c675910d17d21a6c34b8cdb170a3cb45e683370c0229ca6e4c85b102203ec03480831da61e145e68dc90bde193a769c85b1022222c2f58be517ce33ac81681831bb636944808ef29427216c40880fb0e4e1c643c8872511161fac5f28bef17ce14c484c8ceb1eb240b41cc8183031a3bcc1b983ce8ee71b3c23182931c2a041c295857f14de1dcc49182b51272284a6e4c6971b921b026a6c0fb216d284e2bf810708c60a4c70a86cf102221342958a6f0ee6248c8b38a131a9a04a47699172a16f0df456c8e6506fe04d4180818d21be2acc3308b68a0cf03ec58b8b1d21323c1488b818d20631acc76745fb865a26d42bb85fb09313b4e041802a9cf7445c65eccbd144d37367e690df1be217544d889530d362eac4774d4d81a21b363668530995333ac6b3869b143e260c2ea4afda1be0df2509c4f9089e16ca491c1d3039e1c9409487f101a214c23b9ca6f04121dac43e8d4d049e0ad43728b190e051b3e23182931c2a041c07d852b0afe14344918afd109a174c84f8a61087a16dc3678ca903a6073c1238243218a284c15b87fd20c61d4c3b989571b9a2acc5588dd319d639746b88be903061b1c362888b0cae1e6c3c8853318a6193c50885ed149e230c9234dcd831a020c4bd865099532bf415882b520c6) (ReplayFast.packedGroup 6 0x22545f78f59032641cc0419160833f44bc84d85a503b2082c229817d033e20a410980f90ffa1c8c2c280a705ea0a0c12a8d170f0220bc10282e9112a2fbc7ac907308920a04168428381f2029c032827b193e3b6c0b6828188921be4095811e833f0764390872302fa029c17a819f05be0a047998d1705ba3b6a0cfc0a705ea067c1428254833f05f484d912f0b4a07643908723014e0bd4142819f1a2e0814174828305bb1f1410942838f0205f484d8453225e16940ec820b0b0a0014224881301f204ac44a8bef1eb241cc14182d1832e003a142c17d2136114c89785a503b2082c390858500ca084c1428edb000a1124409812b04f643140b68282841709dc0e8882d0569076684d85a5225e029c17a81d903a20b2c799820b0f590b2e1048b1a8417029c17a817d225e426c2d281d9050e074422987810332082c16590630eda418c3a9883f0ffa019489784670b4a16142ad8449089e03ec0ef802505620b8c168813b031a2ac455a8dd31b5e3a345f488751116214453d42d1921603ec3fe82dd1eb246246bf82d1031a25344a983fd07ee04d41bc8ce705fe3a7216ec90b172e2fbc62388750c72083444585c110b6214476190a9170e278c4d8860885a3242c07d87fd1eb235fc54a818d0932050c09a892912ea1bb432a891f12220b442e285c30abe3dac20142d1a0ae3fa43494025804a04a2165c17d014e0bd484d85a5225e076414381d108a60aec8028025000a04a4224429982860632143c1d10bce095410482df03321eb441782b483b3426c229817d03b206643d682850106113a142c005102603e464f41d9a136169489780a705ea0a1439281d9134a09542458029070e424c224428582fa426c2d2912f014e0bd438f82091e66122450c8843000909ee42d81431ced082e3b58d5519be1c920d2c2e904f636e20cfc2ed0fe20a120beca6302fa06946178713033d06960be8a63014e0bd439087b5106222cc66f812d0b06081c1c481a504a505f653180a705ea05f461788731a46422441888b3053232ec66f812d0b06081c129913b0dde0a1c006820b014e0bd40be8a63185e21cc4188cdf025a160c2278388853320c4071893d0a9245b2142cd17091228f2141c67b01c224b43fd42399e6e08fc1408efc83af1efc1a68d4e833f1bd468e88ae82fb298c0be844f1de905f65318e93014e0bd40cf817d025a15242a18583040e2c4c1c48eab0e460a0460f843d211e075a0bec19f14c6029c17a85b7059644bc2c2817d03ae075488a86b10dea014c105c0ad1a61075e2ca8f331a2e307c2d887be833f298c05382f5027e44bc2a182cb02fa3bf488a87230d62165437a8d3103be0a1c0e8417d94c644bc2a182cb041234744bd88ae827f029c17a8618814f15fc09f817d014e298c453853717ea2df417c40a7827e29ac0cf817d07ea04fc2bf846303ae13f43e08aa70a42335457482f701ee30bc88982550dde029c45941d7827e11843fc857f02fa082c290824f040a079c09f82f7211230bc0cf8ae908c633541fa80f7064616b428f850d000a0abc21e881d025609540a181d705ca2d7c007420b864610f42bf817d0416093c12b819f027e0a0c6918c2f0e4e21342db84f909720c8c1fa850d0286255c002844901f2207411c8c631eb22bd48c48a9507ae0a6488b8f1f23c508e640e80f912ae050c1f98f99144e281435489870aee3b3c8d282d112021a8c2fe86371b99082e0cf813f0506348c439857f0b6e13e4191817d07ea079c102823d04720b84142844912ae050c2bf850d01ee0014172881d0d2e060c32d82dd07320f445958b2f19fa36bc886810918be10141688f9911ca082a16ec4610a62285416e4285887a0c8a141c57f0b6e13e4191819f02fa0fd409f850d05f20bdc29781e7041208f411c825704fe0a0c3fe8cd31dce0a1439280f902560044393874500720bec1ea8b2f166633f45798c5f0532289c4c391e3021210f2191c13f0afe0c8c27e8a690b750c8e0cf817d07ea04fc2bf850d08c611842f58fc7150216ec290851f01ee12e427c8ae905ee093c617908903ce081411e823912d2050c1728005103a04ac34b869b0caa16fc070800f0bc200e4041890b05f6453a16ec81d05b90b9607b8bad174e3d648c48109031a0f5475a806923bd0b7609580f70d2e1a6c32a85bf01c20c8c007419f827e29ac0be857f05ba093c290819e85bb04fc0be857f08a616ec11e8713035d067e22982ca82fb04fc0cf828305ca3e54706813f14d6067c172813f05063e54456852105960b7413f83f508c21e9c21e8f9d02fa3c8c004874903c9067e098813f0afe118c2058cd5025a067c8448eab03ce090424185eb0b7600141fa881d027e1f0407b87bf0f0211843fc843d1efe242c0c682c115662ad42e290991ace3a3408483d1222e18e42af82d10c063baa241c19f0afe04fc8448eab048229ac22985ba833f04fc241819f185e0bac2ed419f8906102c09f857f09e229ac458819f0b7513c609f85af18fd120e231840b19aa04c41fa813f0afe143423080f7090630bc2ec8eab04121c943e785eb115a22c43fe8cd30f4e0abc3fc8d31010606345598ab519724264675910d205a0f4434d86970b820324278825509721d4427e44f1923a03240d981e50532002c1388ae5164a2e741d7817d0cd9120e09f8a6b027e))) (q (q (ReplayFast.packedGroup 6 0x78211fc23f0e0e3cda157c227089e186c0d2800501ee084c07d881113b2029c17a840b00ca3cdc04d834d20f202d4139916b030e07542ad912f077e169c23381d105620abc069885105ba26142e0869b058233ac47f8389070e17bc4b88e4c85bb215c4288837169e2d1c8c18b9b17060b7409d8339031a2acc5588ceb1b5e375c34b42dd9a221a6c7f48e28855f204407d888b17ca2fbc5f18ceb1eb235c434d8fff031a17142e0813b199a08a64f791a083ab029c17a9007023905f600280fb04aa094c2058209040e04ac425846520e607540be89a30df2061c08f4227855e0ba411481a5000a03dc10980a705ea089c4268a9922e62f945f7806521323d64129840b05da0b84677422781ee0694002821305d20abc11480a705ea0ff43c2879107ee03ec4ec82271122214442d88371d86120c5598ab51e4e426420591171db6460c16e87068907063c83e86b2844f03ec5f28bef197242646758f59222e1a5c0c7819320fa04ec09a86b300ca089c76191e108150ff607b81a5000a084c17482af07ee08a41fe86f9202e2f942e58bee8817095412981d10803081c23243fd81f6050c4ab885b11162f945f78be917c642647ac8a951d2e35c488b818d07ae3c7c0348f5687ef1e6c1fb42af834a001407b80fb05d227641148a6b0f4e050c4ab82af116234c4041818d15662ac484c8ceb1b5e397488b869b0d2e3ffc78f85c10cae3fc48c188670a650abe53587a7000a069407d80f70426029c17a884d185e1c9c1fe8d3111661d24799825505da0b8415743fd81061a8c4fb8f471ebe3d12174c229000a03dc408881d14d6467c4bd861a8453001407b82290ffa204440e90891f2a29ac13b87b70c3644bc2d292268453069400280fb01ee084c4ec822914d60ba44c38e7a85d31efc002878101f63dfc48582c10b8217147ca87cf211210045cb8bad0c721a5c2f7865505d2063409881430dfa3932174c90b000a2acc55a910d0932460c8f185330be20ba45474229800a03ec4ec878107fa3d648c49117203e01d4034818f081604d4483837312022a0c11483ce8817405c0c78be70d6640b457f8ece83c3431437c8005081607840c386e91caa19ec007440b8df219e4015818687fb00143c08bef202d0fde07d89d91216020c16085c507ee2acc58b818d09322b6481843f781f6020c48582c10b8a170c4ec909919d6445c34b83f708022fbc445885107f910067ac8d7f031a126481843fd8b82020c4858857106e34448c1813b0932442c0c643f781f604d41ce8661031a437c5588dd31b5e2fa42008405149a222a1fac72323750e265598b8f17ca0634319888b027604d44424387902202d406686ed0bde0d545598b8f17ca0634319888b027622121aacceb1ace1a5c7ff8a1f123219d21a7c7c1064722b471c8f3285d3040c6cf41a5834a084a16ec1e702110b4e8268844850b3664084424b85a622ca0d2c0a705ea114c125912f0b0a0a143898ea505ba384c0d242dda25e029c17a8a6b08a616f424087131d4a36848e880cf05ba301c79942dd85da08fc458424b88a6029c17a85bb14d60a1416e824b1a190b760b2845305ba029c17a85b301ee368475282c523a202244e8855701a2117c4b4424b814e0bd422985bb14d60a140b28fdf000a16cc66482dd01ee1c044b8885b04963e24445832b17ca2f8c6b38f9905d2079c14880b112a226c42f988ff177d0ba61278deb01b6354412942e593a20e5c68b82530e860d3a142c0a705ea3f7c229800501ee041c14282dd0ab60b440b387011f1d0b46408885b11162f945f18d671ae20b4216ec0a705ea16cc08e851316b6081c2fc825085a3255c4088e83136626d4775428581ee00144088453050a25244ab816706aa197c3808d5101123a940698e7302250a1608180a705ea0b742dd855b042603dc05382f51fbe0b444268f4910b60a140518d510112059c380820905d10b7653380a705ba081c2328467040a0824172884d1e92216c0518d5102ce1c04174cea501a614ec82a42e5814e0bd407b8fdf020627644458be517c642646758d671ae20f5434d8eaf1a6a3e645138f650042148c2bb91e31b3d0b7607b80a705ea0b742d985570902345c79980951aa236e41288deb019e1c040d642dd8206156c16e8a6685c737a45c842dd81ee029c17a8fdf050a0b464458be52466329a142c84d1e92216c6a881670e023bf40678ea481ef298407b4283923228420ecc1cf04ee09420cfc72323e905f63d689ca827f3ccc129913b03a60744007872508ca2a7c62640f782fa029c17a909b08a6067c5e985b7025a150c2a3820701ee076439091470f020014409813f109a1fcc446824f17de04c4812413f82fa029c17a819f17a60014409909b08a616dc2a380f7025a081c09f8eab050304c412b874d031d076684d8453014e0bd40cf8bd30b6e151c07b812d040e05f458981d9199200120ecc84d03b21e043b5888d0e4a2fbc3a18f591f2e345a0eccf3304a606cc032829b09b6064a0cfc21302fa076484d85a5225e067c2448281147a1fd43f881d508a6082c3908585000a113c67d896f126e25ec40980f9050617b4845889517de3d640c990730106061c30686ec850344bc0cf81d502fa426c22985a503b2082c39085850ffa20a43f480f9089e084c67d896f126e25ec14185ed2116) (ReplayFast.packedGroup 6 0x33ec4ad884d1ff10786115800513fe1e4c3c3806700e603ec2d08b6f16e62dd484c8ceb1ba636540c785db0ffe1c740f08a828bb7224434b85d981861f6466545cb801a05644a043ed902603e41f645bd8b6e039c07986b3058e019c0c845b78326063c03986b28423204c10885b190b62a621fec1a306fe0ff41be45af826e35bc4028d108b5b467c40d87a52099169e7558efd1a6e28a22c0cfa720a611921ebc9510fa63d8c47f85f30a662d3c6298b9b0cd61a34344856f0c6a2e5c5c68ead1eb235fc6b88bbf1886160414c83d70b4b04f40c643d78a662c445e6834109aa0f5c1bf89e50d6e0c0c8548ea7149d16063e9845b0ace12fc52889e5143a0a0a2b7c06b00ee2f322a3c0050d12196c75187890a8e18cc318855711fe33622a3c753014e3d8c002868d0cb610e45c68ead0522310c0f3854714be06744108fa717b207545f88c3511fe074c60084b91e65151e7568c43171a0a446b88b971eb2219c2a386b912a233640c6855780d634ba2a3c7891b32438c2b08567099636cc76745438f120a447e145418d7e2ec45d98ceb0d2a34443c48b54869f1964502834f0f1217c44d98b5518d6293a1a7ca051a221a545d18fd71ae22f2462f8f65074628842b38e8085db3d147a386591d450bae21c8a6509fe1f041a78dc1115a082410382eb05da1dd47388f88841f083c29bc005096b03ec6be420f8286001410780f91895083e25a853709fe083c8748205011e094c3c087c10de614ee6ea90728a6f12d404090088a5f06cc11644b581c6083c0a180810322374c5f484b514ca2dcc5588d71000a03d4074801b0a5e1e043cb878b12ae15ac2cf84b9097a37048d290dc8a5f1114295c143010206446e98b73156a3a345588daf12ae15ac204859f0656124479084b9072a0e3c3028fa4896b1e74379420f888a050c00284ff041e43e44ab856b04f6216c0328a99072a2fbc1959038841f13fc2228a650f8241fc6e084b51e6e023c04c827309fa083c1c7900d063226b2291c4530d4d144e08080ef1999122e3c987870a65113632a9202876f113405286fb076e122a27ec4b311f20d7a1dbc6fb076e00bc60443b78012029422686fb076e48840188c930c1a193227cc9271a3d13c62c08421094a16ea26dc3b70df60dec08b8c0d0917309c0d741e38c1e085206bc6c50d7e23a40a7860681ab035406b82b70562347c419831503c512062b78cd6834713340d144018cae218c36243fd8602437a1fdc1151c1e06a2053c097014d0fde48c87df1d6503fe36386c50bea17c432b8d111ade18ec07f879517990efe8c28f67021a35421c4c5c3217d0e1e3c8880b11150da61d68b2918a90ce651e88d315510c6e84c8cb905360f540d982fb09150bd60c7819300ea306a174c1390266333210bc217247d0b761cc91aa85a73e2406b842285a30bfc7fb4287852204f4665423984a6268c200416d9f2a422479b816d0471089e07291a683c303041e841d5a11245c47ca41a59f2a1ea413b848480a73ccc17c8eab0e06014c14f82a1108905f6104820505a504fe8448f950f5245c413b823b090904be5c38608814f029c08340f7840a0b7c1fd40a7814e0bd40be8585087a16cc0f0806501ee385409f820702d605c473740f7834a04bc0f08065000a03dc05382f502fa10f45708a6b102216142d980fb0426212c2ab8e51031e117c24083d10262345c1cc820512d104be00280f7014e0bd40be843d15c229ac40885850b66069407d821303aa155c2338481025e1e0480b8be5197233ac6b3829b052e1a6c34b8eaf1a6a0fcc00f81cb018e282479d412f908e204412a8f331e6e0d340f3816b22b62f945f18cb919d6359c14b869b0d2e04bc12b8f290522431417b41d582fa10f42c280a705ea089c2058f3702d60752113c17d087a029c17a85850b66385471d84e3040e2b845358deb02d63cdc14341e1800a03dc05382f502fa10f45708a6b102216142d981a501f6084c0f08e15040e04fc098817702d605c40c6885b001e374c89d8be9190104fe0be843d014e0bd42c285b31c2a081c00280f715c229ac40881a501f6084c12782f9200e09dc14f884d1f8204fc3cd8deb111627345d28be483c3212c0c941d782620be20bec1a5000a03ec07b8213014e0bd4113844f02fa1b8453586f103ae1fe430d855b08ce07845598f9720850abe09d904483c303ec40e89f7213233ac6b38eb507aa11e434d86971d5e34d4010831116022e645b18e5919c219b44a9813b1f9505f60d2800501f603dc10980a705ea20440f0884b1f66063c0c9813b00ca08fc5f2901722b61e040be423f997233ac6b3829b0d363abc51384730cd1078600280f71022089c2278213055e1e0411f888b17ca2fa46b38e9703c2091479b834d04e60b741b485410569078600280f7042620441578781044e08fc4458be91d2e2f946b3844f0c36029c17a828705ba117c81f811d05da156c16881e085bb002c00280f71022084c05382f5225e11942d981d5091a3e6c09881871dd6254c2954287889e029c17a82870bce345c89781cf0b66003c14f8bf7049d08fe227861b014e0bd4426885b047e078414385e71a2e2fcc897829f0b650a1e2278213014e0bd4103820508ca385408e800f050e0c6c1fa8fe683c3084c0d280f7014e0bd46e5912f0b4e0a1c39083f512d6)) (q (ReplayFast.packedGroup 6 0x1f4434946a39d4618cc36186350f163cb4472856b08111a667d38b208d0728dc68d84eb138a27e233ecf8d000919e63e08e04830304040c04675997233ac14b86930fc209c2335ca5511ce294a334c4bb0b3d199e37c802b07c5190640880fb031e00f42618bad17de15e434b8a99202e1cac00c87550bb1130e01e91891b7e0f541e885a10b3a11a400b80c10e15122e03d905084cf1c644ca8c2516c639646de8a0b0cce099c5ab41178b3e380c5b687d51ab1035e2b58e82811b035c08b808d13fe1e7c3c08a5910b6122c6a58dc1135e130c269861b12ae15ac0a1817914ae43ec0c7461b8872286c6e744c393fe045c3cf8a59000a035c046861b0ad618dc2cf80fb0985186e3cf811714b21e042458dc11b9e33ec30d88f90872305a245c9ff000a035c08b808d0f3e12e46e78cfb126e03ec30d863709ea37bc21c8c9d181e063c5598dd319d62dcc6ed848b071518de2b58e2f20e5186e06b825f13fd1826004831711f6324a06bc005011a216c4ff81170f3a1e4c3c3860911221ffc2458b4718a62e0c30d86370ad6255c598836f0b3e2dbc5b690991cba35c452b8a5501ae1a344b282828c6f27fc30d856b011a255c42d86091122204c08b879d0f261e1c0a88b311b9e167c5b68da91b5e397467c8f1b23161b1230dc1170f3a1e7c30cca591a1a10fc85e460993fe045c3ce8bef1b7e2cc42d0422b9a1a10fc7d14117811a27fc00288110c1208ac30c91f3022d1866046800513fe16c45f78f591b7e11341c585cd0c0b03d4843422b811a216c3c087870f261e744ff808d0c12181400288111ff208ac8b94605800a20440528d0d08a2194c2df885b23e21812304c9ff000a02345e085b08c0f0ecc4b58ea88c0b20442d88be517de33ac6b38ebf0af21a4451280e3020628240d5918b1ca62d4a301c34b01260e52300cb4921fd17f687f85fb89ea2d2208bc79d1a1a045a2fcc4c9097a39aa2f5ce3b1ac5176e1e28b6b06960f642104117861e341408b815a8b9b11340c9818f00e6140609b8ccc889b019c74243bd99d6359c34888cb143d0e2e173859d225616821aecea91f12395c1ae84b3094a230446989fc808f011c1be42b98d06247c15c421da20e1942046c79d011a441c10e879d0f3e00ac00780b5000a02340758a5910221be43c087930f0e19242df838b077a113454c884d10be061c4b586ea889b2f946758690877b00ac37c86551a861f3c49d81850bda1b9c371871f1102061a1c5c79d0df21e7c3c086490b7e001404680eb14b220440158a0507161a4432a81f9146622420fcc84d10be07e21c5ca051022404a10ec08d0f3a1e0430786f9034217320f0c0f51505068602080ea814332e484c8ceb052e3d3c1ea869b0d2e233c2ea87e11ff502363c0879d000a023428083bd0142078410e40a1877a1e743c0879f13fe001404685010c1e113440886f901c6076c0508653071606848cd897f16de061465c8d67118626ac14d8a270bf6455a050c79f077a1e043ce89ff000a02343c985010c1e076c050844d10221be407185bf0bd611448cd8b6f197242646758d67052e0f5434c8a2706021f842fd8992877b1e043ce8005011a00ac280860f001e033437c8041077a194c2df85db08a206ba2edc79d0f020014046844d1022038c0f08f0f03250ef63ce80410f0227fc002808d00561404307800f01a611340718065014a40841de856b12c5140622686f90ca219247098e7311aa23040c289250dcd113601586f921b2194470986f919f624c44af8e551f7e1b9a1c5c0a50ca50b9e25e91ae811b176c00289ff0f3a1e7c3c086f900560b9c32886490b7e17f41c584d30c022eb4280810301f6309c04688111ff21134348408d8f3e1e743c086f90ca219242f5843f011a30340158c27000a27fc2fc884d0dd6061442f8ed7064a1c1a300c6f91eb236fc672859f0bd615ac21f45018f3a1be43c086490b7e00142bc89370f3a1be43cf87810c9216fc00289ff2252061438f87210e9629fc54e8cfb126232444e285010d363eac409923e87171be432886490b7e17f40528ce501f62acc675857919f624dc4af912921220e2c54e45fd94b2010440880a519ca03ec78742e78f3a1e7c01586f90bb600144ff87930f0e1e04307860b0c1a003c10e8a590082204417385fd077a25cc4b186df23e239a44288b731d86374c2de80a5035517f632a867b192a194c0528ce501f63c5c55943bd800a20444ff879d00561be43c987870c0217f451284c9097a4692173c6f9030a230433e82e723e2213442f912085cf19f40c2802b0df210e40b783bd12b645240708ea911020b9a300cc6318c236fc6ca8e691c9e224210ec79d0056183c007860d0df200144ff878121b2204410e8185118225fc33e85fd09a63ebc2288981191633922fecff90b4221345b986e91ba604c40c88c26843b1e043cf88d31a9635a43ce860d0c1608722fdc48b185517e6598802b0ca219242b580a50b3e2db46b885f91332265c2f645f994b2352c6b48501135e12a423284770bf2280c52945f98c9228f449b8745225117ae4bf88d50309179e0808d828bb701943ce87810bb6183c37c86508bc320442d08cf10d35176e1158065000a27fc3ce87930f0e1e040f086fb005619443298c27001e18340d580b508a201b403c8a830e3a1f3c64a81851182) (q (ReplayFast.packedGroup 6 0x39747b4868d0d8524b6002868b0d1e1b0c7758d67176124965b9892523dd24ae2b08a49148a39ac4c389e7205a31745104925800a2dbc5b88d671d1a3da43478632923318e45cb8ead1b7e310c2cd8a4913d523ee21688e51f4e43fc4b688f9982a3274473c3db0845239618a88d1982a43fa467c57714a1232e52589ea86d30da45084447888e28423e2cc0d0f8922364d891d4879f42641e74885876a2b6c601487b9442261c188487993ca28fc51046db84b6096436d4869a036338c69a486385ea3b0a425c6e722921cfa423c34b193a1882207c40f083a0e42421c5611cd51b7e63d86de907f0b8479144e79ac614e4273840a906b037c0b58fb69063132c2d0482f82ea010c0b948299bf61672410d0710675205604684d320811fee38b82028ff3023470347eb902a36123edce5d0d811dbe046876e8fb3134c3ab47d389721d5e2b6885f207915962b2859d1e32412a394c7570e521b5a3e8c4b91eed03ce03980f303250d6e92681cf040e0d6a3e2c161035d1eee71e8a5688871c8c39087cb10e1002622184b909ae27442598009062e073c7b947b783d201bc2fa8a8a8f5b020426b856d1eb50c7627a9027072e327418e88c08f3f32747db43e980de0fa226fc44317ae069a113cbbb044e137a3cecf591b7e3a1c666838a8f2703148b447879eb2130e261818e8ee709dc50c42b7856e09cc79b87728b6717e445c44e1814e16142d98e45198a13846db82750b9516ce2c284350b651dd63e088ac8ee70adc3a784e717951d8614e8f228eab13fc3e086e08ea33e9c43c474f856e0aec13a8f748e5f139c27984648c2f059430b85531aa119a621881b1035a009c6824171857621140e981d102e230bc7f245658aca19a2044c845056e022413b82751e2a3712396cd3b1fca13dc6fe4681817a1b1405bc0c1016e0f4205ec0bd01920f42339c2770331120659691cf0901039e0738137031913c6196914c887705942c2843b0d023f1c5bf8e15094a13c47c4892b23810b2626c8da30e6e08d2078d1db01e10a06755828105f10a5665c90991ace0a5c1e88a250fc61c2a078c2970536406c75040e5906e291c3968a22817f28cc44a40b9902a16845ba8d95112a22443aa808d16e6374c5b78d67197202e414a829701e21f6c3398a47144502e63aa82c90fba144405f826901ca02e46a38a4715c6288c4c78b4e817f063c05f8d528b23116c22b88150b422dd46ca889511221d540468b6f1ace32e42c88295052e1cbc0788e7e8b232dcc6e9859101ca02fc0c74591902a2dd46ca88910fba22543aa8b6f1ace09c45718591169d1d36237801d1d811cde51587371bfd1d2e197806d06f91d2668e8868846306dc2648f9104611cf6081881d197242646b3829b052e0f541f98a270fc61ce45c88d2b07fd092e52f86f51a3a092a399c7230f8221cc5a2472ba306351c76c865b1c951c2e28a80c51a8d18762b5861c8b7b00142db882b092216dc3208ce48b6f124407d881108d2029c4ff85b714ce225426289d917de3b3c7ac85bc8b6f029c4ff849101f616dc8398dd317d2405a2dbc0a713fe124407d88110b6e1b2422745b7814e03ec4088213097246e426c8065010228b2248c4910b6e041a37dc835072d16de046881108d212f444a8bef1eb236fc8db91831d9e16dc07a86050d66019c6ec46f383321eec91d887b1a7608ec07b44e59776181426fc18f032604d42ab4491814e15ac26f881108d236142ce8b6f16da2dd46758d671b5e365444a88910eaa21442488a25234a1e3c07544df814e204423486f3112a22443aa856b1b0a29b4428859d16de2db46758d671b5e124426f81a10f1e38ca248c75508b612445128a05148610242018135027632841d68b23169e2fb439580f50d25137e26f8b5d168e3eb439684e48de7494405343c3885a46fc1e1446988da11a44088a3922f1133643690e68967341488f446988da133426384cb099211a425c8a650df612cc54781410d9e00ca259c4b9099a132426584c70df611b4234846b01f2086c5788dd319fa0f5425c84c90996131c37d8a65119224fa236c4cd098e132c264846908d612e42368a65096600cc3798cff043512ce37d87c114ca1e9c23391a31a62083c7d384b28df727441a846f381c603ec389863c8dc3023c10282528dbf3f9427ec17109f9006600c808689fb05ac46d446d899a204426384cb099211a4236846709721b7c4e8811908a20e545138c6323121b841ea80e3020638dc7528dfd09fa25dc8bb46e193a2057c59e83d48dbf133440886df0ad616743798b6e8dbf133423684690dc2131c40884670dde1b7c2d846f39ace45e2377c17712c63a22370c81101f632f41ea44cd88da119c25c80a7099a025c37080a7011a204469e46e1a25e1bc236fccc122f11b3e07d86cd87aa454c0c746b782ee348c7f244b388ce1f0421c8a65140200cc6e08add193a12cc6558ddf139d1aa62e188d08d47001407d83b9831a2acc67586571e8e1f4434b433d800a03ec0c98ab51d1a362c5588e5d1b5e2acc67581430da63d841dc85c50d460cf432b87dd0d8617d42f988b915060e74549433d9cba36bc0028ea30d86196c19e8b590f161d8411984d70992134c25e8ecf0e660b1c4728a72867b3cb45e6856b067a1022351c143073e15ac72343b98d520ee435146a98cae) (ReplayFast.packedGroup 6 0x14343fe90ff11be3f745d68ba3174e3d6454a8e5d1ae240b414c82af080e10242fd83a901921b0c362862b0c52218477945fb80ee155c7d28b270bf51726002868d1dd514ae1038d6302f9075669187071e6e2f2c5f9405389f21cbc2e4820703aa102c0298099185d0eb600280f903ae11141aa852b0ab61b3439080651e6e02641398c2f1b761c1c4ab83ac8e430e5435884ab209a358c15b43ad800a050c07481911c8e2ac46e98e5d16e644c48db859f08da460c22e8605164617d41d686590d851b36002855b01f203a4222835509721cbc69b859f0a1a1494293817d16da2dcc68f82931dfa36bc6b88dd321fe0c5c09884e51776237c0c38b11164e255c7bc8407068a17ee1d6849d1fa514ae27c872f0a56050c2e482071056075473e82528b9313e46b1846502fa04fc8b2452b8e5e11146918dcb1e6e08e41cb83e7027d13e629c827502fa0a4c75541d7800a0d5427c80e901ea03e4295855b03ad14ae002808109ae24b43d08c7516da2dc45b98d711b163a346e98233046a13945dd8191058e2a0c0a18acd15822e2c83681cd0452115c2e444f989ae02047b78354886b128c69b850508c20c5423d83cf89f22a1a0ebc445000a03d407487a109ae02042b5852b18ea348c5b88b731b16374c119819103ce075a1aac09b079e012610980490ba5055e21a905c80930014053808101f61e842fd8811202e3fac5f28bef17d233ac6b38f59092e3ab42bc8697031617140618157027a01240228639046623fc4ef89f106a9055e002869701862fb45578157200236922fdc005014e1e840408585086a29ac5188f0b0b763bc440e84b9198a148428f85fb082604c44b7818b1d8a4002209cdab08410eee7548f890776104a332c23b0585127e66c8b63159e30941018457093e27a220ac00509ae10521e7c439079d188e17b907b0e5917ee691817705ed13f64198827185e34ec7ca84fc8b5738ec68d441184ea17ea1e7c411033a026c1e7905f0b033e9c28743cf8b02104404d84ff0b561e6c1e7896310b6224c5f78dbf1dd10f3e002809b082216040ce8fa701f633ec64e84231f120b4c1cc81311e6e063c60a8ab305f60f3a2fdcb19056116ae125896d000a297c896819d1f4e03ec67d8c9d05a6303c79b839105f61b322c0c7ef082206747d3809b20be143e62c8cfa882b03ec19944118136143c2c091bf082237bc4b18cbf198e230c46b8ee300ca0e3c05a816b1c76105420d85fb08ca119c3114411800a03ec2d5855b08220bec1ea90991b0d10461c78397082219922d5c0050b560bec46b8947124e1c8475445ab800a03ec1cb80650cca0e641e885ab16651606002809b01f61cbc2c38ee916de2dcc84c8dd307a20e644438ea91bde258c4618580910f001404d80fb1a7d143e002809b01f60784559909907aa0bec3f780ab871e0e5c1a5800501f60784559909907a233ac0408333204211b4247850f08ba02ac59188b71b861fd605e83ae8fdf001404d80fb09720cca390c1310d9d19960328f3702d6221c7544623800a37bc461896301f63d046729021091e2acc2b08ecf213233ac5928b0507a20f541d783110cb2171434a45fb800a14340558f3704fe038433f87210fde1fd469d85550a6102ae002806501f602ac0f0833320420044559846d091e42646de8bff07a9160604d83dd800a03ec25c833309fe0f7428685a11e822dbc5b980772132359c6e983d107aa481c2ab8b07164e0c441d789871fe50f7625c872f066702047a041e1800a0204672409b9b9e041c04d842d03c21ad487f896b193a419421185fb1f4d07860f0809b127637bc5368efe83c3026c0f082b994ca1ad20f0c005013610b449d893521fe37bc64e81e11a4605dc37786e91f1219945a4900d0caa20d415c855b0972228407c859b19e21a5a0f0c93b1bde43fc64e88df085a0ccc22f8467062a23943328b49201a019468f84b909e60e6449688a103c2263a199d0ff193a237c49d8def085a3e9c1998c0f0b020b4c2118711091a2d041cc83dd07b630541c78f37004e12e425487a111fa17bc3118753124a228600287fd103a0aea04dc005085a041c87f896d193a24c43fe896912621ff487f8c9d12da041c47d8065085a228437e809b08be119c18a86651692347c25c84f509e60e64452898f8c462ada452c92d193a237c21681e18ea622940988137027a3e242ad81e118e925de0028659140a2f220f0c00516de2dcc6758fbd03c23f724b7c933031524b600287a10b8634047a58f54914b22942b3859b16de359c68448a58f423da44928c630bea125c6df82331f6a166a04dcc9d11be01942168fa706a6160460788a505a6108c24683170136009c79c8399071e1e8425488fd0bde188c3a98925800a3da4496892518be24642cd890512563ef2498c00521fe32744b68107085a24c440889698e2a05dc3778f891f6e2d242ad906517d613ca498c00521fe327446f896d020e23ec032842d0dfa24c43328b49201a12e427a84f30f420aec07c881d1266062c098813d1f12429c49ec55b1bc62eb2499c00515662ad46758d8b1fba37848534931800a43fc64e88df00ca10b47d383530b02303c4528423091a009c1ee82bb01f220740c5917b1ed124b6002892d03162acc5588ab519d639747468fdd21e61b0a496c005125a18cc5c78b8d1ace)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a0c1368137094216642b383411d0239ac06585c3120a370c1858bab1779032e0028817100a13f45108c6318be032c74b83de89fb001440b8805140a2904523900f1d461b1447f8bb711dd12860028b6f16da33ac5498e5d1b860f7e1d28ea30d850eb60028355082a13cc35b84b900d603e40718951075a429c5d68fd71b7e317c2cc85671ed10eb60028355082a13cc35b894b12a212e403b806b01f2038c1a787890be20eb42b3892b1172170c4828d011e9618c21d6c0050f12205c4028355082a13cc35b84b901f2038c2cc86cd16de24143178ceb0a8e1a521a7c005102e20144a58951179a1c84299869519b22e9c7eb8905130640b462f887885db0d5420a843901f20bb41a7817712c60f7a1a7c43906aa105417686a301f2038c8df84fd15662ac46e990991ace35c45b983d507a20e641d68131027a04dc1ef84211bde0cac4618ee3019e0bdc127884d185e079c3938291069e12821d6c3ad0ace204c2a08eea902717c44338f44875b00142cc846d097e0eb22a0c005102e20142b0856711f513f6002843905da0d5420a91bf0d4613f407c80e3031a039c098813d07be37bc4618ee301a2033c21082f7049e0cac4268c2f2112079c39381d3069e128438d8291136617c42a18c571e521502250c0051ade23f47eb84bf0ace26d4250434f800a105407c80e3100a0d3a351c0f912920f7c3888e130d5d1a6e4a8894b05221c821efc0051fea3aa4068802511b62f2c84482f685db00141aa8415087203e407184b90e5e13cc28682750d6e2c6440989f710460f7c492818d0d462acc6e98ceb1ace2dcc34d8a250b3217041764925800a1adc098813d1fca093c4268c2f03ce1c9c73c856711fa1e241488b8d1746400485348fd800a3bac8088d6e9047001413a80d10a3e0094094813f10461212409c00506aa105427986b70e5e143425c843901f2038c3fe8805102e1a6428f83df10262acc5588ab51ba642646b38d71205a2dcc1ea85990ace23f438e88fb1cd604f409b8309150523f63c489b310ce438a47dc0050e3a3a047358a2106160bb652382ec9027001420a872f09e61ff434c851f102e201435b8275087203e4071818d01ce04c409e899f1fca093c6f7884d03ce230c1a7c34f1ec63a8c2a0854707af0f5c79643df929225444a5899f031a2acc6e98d6716e616642b38a451442260c8f24355887203e409090e90e220d2c1ef8fb7127637ba171c1b717220c445818ae281f3075c05380f90102001405389ff0ba6405c5f78f59238903e6409800501f2075c053808106aa113c5358ef5088220746728ab319724264675817f05360a5c1ea8fff0d2e06dc18887e105c62c02409c1d70ac7113c53582bc8abb16742d0829b0ac615742358df68fdf020404682348b23373c002881301f212442c885a101723d042eccb6f16ea3c1c035807719d636542ec475f811a08d4119875d1456080c02686328ebb08d41198a2b0eca18ca0ebc3550ad6075a2abc0050aba158c3cd87ef172e2fbc8ad88930ffe202c87c875d000a01dc03580fb0fde311c7d9855715063ec48c1871d16de132c3af909913ce229623883d48ebb001407d81931e822acc265909923063b3c2998b050eba18e431989050b8a488a450c4d7066518b668d90630e9d075e00281d706aa16745b78b7316ea33ac6e98d95177622848108f0700ee04d454185d90ffe202c79f871c8bb3001444a88910f061e3c31685d90d25228600280e901ea03ec16390f9112a22443c1878f19d1221e00290210b3a03ec5fd47ef800a36fc7ac84e51f6117ee13a872e8b2f155c8c143ad9f960ea20ebc35503ae17ec1d68d230a5215ac52f893f03c2374c5b98ab319d642646098597097212f43f78d0f0f9e001407d8cfb11be3ecc1e88965073e20ae7358ecf1be22e843368dc28fdf1bf452f8a01146a22a2399c7331d324514392433d800a41cc6e98b731826020455a8e8d156236bc5598ceb12ae2e4c384833d23061e2c6e186570a651e9e13a8277195e343c3324709800a050c4ab8b93080e10247d68ecf073e2c2c7908df1068a170c5da46659072297c4568d9b140117ee0eb8a5f06aa0eb437e893f049615ac0f084d71c5d12d641c88ae875b00141aa84b5075916d60408ffc875b373c0ebc00506aa075c1078a650dfa24fc8d180fb103a3ecc1d68ce5156632e484c8ceb052e11e434b87e10b6914a653287c10f4d0eb65328c850f4d075e00281d7082a03ec1aa856b06c21bf41d6873d1c490eb669183ad03aa12e439784f30b323f241798b731ba640721d6c209122619947ca4361800a15ac07d814312ae3f2c157806b00ee0adc59c8b6f080e1664898846d0abd0ade002909919d60f446b7839d100a1c22157c56b053217ec6e98b732261075e0eb83ad055e001440e83550ad639a48118f0716de01ac09a823e855f075c15780538a56014c49f8d2303aa1c1c39783611e6e3f244518528855f00140eb80530ab60eb41aa814312ae3f2c15787ef056e1ff482686b100ca0a645598ceb21fe237c7ee47ef8ab611146b1848d09562d042fd472d967244246b38c6d07511c8600285c30b823aca366c599227e3bca2fdc0050286255c7e5829915662ac46e98d671ae22dcc2cc846d075300147758817234a29444eb8a20855f00140a1855b12ae3f2c25c872f06c2) (ReplayFast.packedGroup 6 0x3e4011812b088a000400280f901c62284095856b037e408c03282f3019b0c54279839680030004002802301f204ac0bb89630dde348c37e83150dd2034c09388d08003001401180f901c606fc2b08567000203345788cb91ba62dbc0c785a1026e11b42cb40cd800a01dc03580f901c606fc2b385611142207414b80cd031e2acc5588dd319d639745b985a108da3dec430872a819b159c2b08137027e165a000c00501f2038c01181bf0ab6228440e812b0002064c25c8ab31972086c14b81b304ae03320dfc00511422074811859d1e0e01ac5b78137047d000600285670ac203e4071881d13ee04ac000813d026e06fc8c18e6b1f5a11745858b2306820eac0fe8af115ea06947de41fd800a2074666817f07ba23f20dfc00501f2038c40e89f7130e04fc5778af3205a31845118a4113ce27943ca878911fe403a09fc00501f204dc09e85670ac22074071821b052e06fc1638ae504e21c6c47e4001800a159c2b080f901c6062c5598ab11972359c10d828700020a948c18acf03fa0a4409f4001800a207465c82971ace0004152872b0e32478a152c005103a369a143c005156a3a3440e87a1200224ca136c4b904d70f84122cc9d21fd09066b88d990521069647f89510be63f4209fc005103a3baa094c4451d123aa427983b3078503360668c2f2112026412a40cd85ee03341e14023800a008c41c8a5f01f2038c09f856b0b6a2a3c09488ad0f523e541f88277034a27cc122823b1dfa1b9491c805d07c104fe07c802314be10e40ce8fa7027e038c450413f907204a445687a907e204fa094c83910ee30bc84483f103a60a4c2fd8bdc81970ee40024023804603e4071856b0b6a032c032806b00ee04a469186fd05e62a3c230845f08ce13cc0e8903f18f6162c5e582050f023e540d282f721d21f3c821847f026225cc1c9832b06be1c14371865504d60e7c2af84bf048109ae46e83d0848300142cc86cd16de18bc67586948253032c01180f901c604a4002856b12ae050c7e5806b1ade2eb47ac907283932184362416d91fa12fc1364129800a15ac4ab81431f9601dc0358805102e1c742b78a83000a15ac4ab8fcb02521664898846d0e5a39ac1d38406825300145b78b6d19d6397434a86250d85032e07c80e3004615ac2da80cb06c2348c37e812902da072409881d51f2a1ed413b8d3b04823bf20eacd231e5e244c1528612839315ac0c68ab315622ad46e98d671b5e3a345b98a270812166489889e11e423da20b6c0051a46038c2b585b50ffa201440b8f2f0f023e543da827702da07240ea8131180e0906103823b0b1614740d241d5831a2acc5588ab5213236bc746847908123c840ea416d8ad616d47ca8d23168e3b0c5ef886f02da04c435982f7180e00441028207001e320c2c5416d8ad640d40c68ab103aa35c47f04129800a032c1b0856b01f2038c4a4894d12a604a447986970caa38fc0c68ab303aa359c8514129800a03e407185b50ffa2014797816d0f523e543da827703aa063409891cd1c7e301c0698205048204a430f802f0e0907560028ab31ba642646758b7312ca0f442cc9131073a11b441541c9800a038c2da8dcb1a7604a40988011031a2acc55a8dd321323a345b9896507aa0f442cc913108da1f1c6a4855e819703e4071856b0b6a048487482050196348c0ea81871f921cba065c0f901c60aba011c43906aa10540658fa709e607440e4802300ca31ec82181a483933e9c0e884f3087205dc4b18d230dfa0754375820504120b7c30f904d20de0ad2011c00501963e9c233855b06aa105407c80e3050e008c4fb81c90e2e26cc43388131ae639e409e8137141212fc1ee91828393072425f88fd075216920e4c59904da2dcc09e91ee804700140118789136617c44338a5718d631b47468e9721e9008e0028817100a105407c80e30e3a14cc5428ac51c3a07241768599097e469473583a9031a039c09e826b150634441a08023075a0e8c5e78aa4804724144c1830d00462d9a1d6ccd91ec63a8c47f8a51181631b21d4cab31562359c6b883a885db001440288170e3a2dbc5b9909919d6374c1ea818d01ce04f42d78a830d2a0c3432c83d6850f00140658fa708ce156c1aa80f901c625444a5828713ee22e458488f3214e000409e83110c8e0632143c94b12a20d5420a80cb1f4e074427984670ab603e407182ed0f1226cc2f88867050e12fc1d6813d026e0f7466c9183120a260c5048aca87bb00142f88acf199a07f42e28542875b00140c68ab1156a397474690f30d810a1e00280f906aa1054065855b1f4e119c27981d105da205c402894b12a2038c2cc828716de22e42a3909919d62c241ea86950b8a0c42176c005102e20144a5895101c61c842998cd913060a1c25f91a51442318c62f8f591fae063435c8694850f00144c18905102e201407186cd0b321e045b78b6d16e6109c79986a91ba602d40f3830d050e0632065c355082a10e407c82ed00ca032c3588bcb155a21cc17b86af0e21032e00282ed06aa105407c80e309721cbc279850d04ea1adc58c8823075a032c4fb83dc84db00146b788fd175a159c6f140cb800a0d5420a86b70872201440b80cb0f1226cc2f8886704da1b1c35f899f0cb237b42a3426d97663a5c8168c6d21c5032e0028817100a01dc03580f901c62f3438e8a851c3a)) (q (ReplayFast.packedGroup 6 0x5dc8628fe50dd61534105873e860b1ee412683048e5b03ec043885504f61cb4834881c8e5b1354277875711de2dcc3c287910752374c43140879b9e215447d8b731ba619fc07d818f007a2dd46ca8b6f19d6426413d85610ace1cb440e920710b634b468180868e5b19fc07d818f007a1aa488b8ecf1f9a1cb416348fb90aa09ec1ab88fa8a1f023411944c38872143a1abc83101f615842b3918306ae2fbc7ac84c30cfd2066616871d136627ac40c89e6923f0f5c17948fb81f609ec7ea881c90ab20ac0ab8d311072297c4b3807f04f6206c26a885518ea3d6c5b980fb1ba644f242ac1571a6220e452f827b0ada206a427c8fb11250d5e2148357109d10a61d48428909f224c44a884f10aa0f74299490d82ee3f9247dc89507ba20da396c0c10186339c39648f387a21cb406483ae91b32254676828691930e1c1d48532907f364c205829f16310a4e617829303a620fa43cc1b323f51b4611a822d0f1a080a224c907248109ee0ab88c911e6298443c80a700fe1b4407d844921f209ec4e446d182ae232447980a713fe21e403f84d90a9223640c987fd07520f7455a8dd31b1644345f482351a5a06cc42b885b057641dc3a6837f1b9e1b445ed48f394c234c402185ac9193055c450c549012e298421e85851f8d203667582868d9f06e4241c79904690d4e02f865082af055c838880d06a6425c46c80a709aa15ac92984ef13ea214442b8b730f223b0c6e9848286a7055c406804306a641c426a86370ad613bc5b98dd30dee092c03f81890262348c51788a086a720340218157014e298c1a98d311b9e207c3fe86ce903f41c48398ab11b5e2e4c03f84d9156a44342b4814312ae3c7c5598ceb1972060c75b83fd0536241c0db90de901b055c40688c909aa425c83885a1103e3d02477c85f0ada380a464c157101a425c83880a713fe1b22406c1571a62203426a88c9049601fc7bb8dce919320340ab856d09de2dcc6e988c9101a055c52f856d09de2dcc6e98b6d1ae22dbc84c907112c6449c698802b19f6237c45d860d0e620f541e885e700ca0c040c4813105d2228466c884d122e246c52a48dd8cd63362406ca5f1a62025c21e85851f8e28ec367c80d11650c7637b86ce82af41c40ab8879063a425c38188db20e6374c5b98be9112a22443c28791109e436a46dc6f9005633ec49b88c58c1a1cc218eca5f1a62055c43c90710086092c26b863706392286698915919f521e604b85d282af055c838881d1056216c84b90711b9e21264488bef0f0e1892415c4391a62208e52f90bc903b10e44b186f900561d4452f8cfb126e373c64e860d0f9a39d48a14511a12e32e40bf90710536203c42d851103161b1c3628067044a44641eb8c0324911446838909719720a5c09e8137199a2fb472c8cd915c62dec4d885d51d06144433a4157812e055a40cc8c513291d464b186f912fd1c0e03291b906991b3e3df8f2e8913019461e834c86a7298c37b831d9a46048c458882519590bae30587488157000453280f9015604ac49f820f0d6a04fc093896d055504fe53284ff0f8241fc1e18dc10e06033c09f84af1f4e2d242448d61139d04fe09f8ddf1ce204a2155c44506a624d418e41279e7a049a055c00114ca03e407191a30dfa083c21c8121055607841998ab3097242641ea82fb01550aae17584ff209a0aac6b041218872048487487110696330c6f78319071e13d43a88cae800b1b3c002473d8e7a0012234c469000911b6236800487db0fb4002421b84360012248c4910009190632080048b6f16dc00243bd877a0012302c6050009144e28980048e571cac00246758cea0012050c0a1000915e62bc800489cb1394002418183020012108c211000917862f08004870f0e1c0024389871200122d8c5b1000910062008004902f46d4002448b891600122f3c5e7000903fe07f80048efb1df4002420d841a0012408c9fb0009009601280048907120c002480b99520012403cbcd000908fe11f80048307060c002412b82560012402c92300091ffe6ed80048fef370c00247c7929e0012398d0ab00091cb639880048e2b42cc00243f387e60012382c7f700091b9672a80048dc72f3c00246b7a14a0012357cfbd00091aa683e80048d47405c00246979dca001234acfff00091a4e7dc80048d232a64002468f9eae0012346c91f00091a2e8a880048d134554002467f99ca0012330cd6f0009196e73980048cb336940024657a2520012323cff1000918be85380048c4b45cc00242c18582001230fc9f70009184e53e80048bf72cf400245ed990e0012093c1270009171638a80048b8719fc00245c1909200122d7cfdd0009165e4a380048adf24a400245479e5a00122a1cfe3000915064d4800489fb1a2c00240fb81f60012279c68900091286346800488ff1a3c002445f90320012213c81700090f7e2e0800487bb202c00243d78cae00121dcc80700090eb6402800487531ffc00240ef81de00121d3c65b000903a607480048727170c00243618cc200121afc65900090406080800481eb03d400243558b8a0012081c10300090d06408800485e71a4400242df8d260012157c69500090a9640e8004850f1a5c00241fd9a220012011c5ed0009000600280f9004604ac0008dce837f2184486413f9c76081c1f08e13013230bc17c4001800a) (ReplayFast.packedGroup 6 0x2dbc5b68b7116e632e46b38d711b16374c14b8f9904ae019c3c087a51dfa0bdc15f84ad0b16019410a846100c22a5a033d071010e0a9414d81b902fe0a5c01585d7001e02d410e8065031204ec3598ccd04521f7419f8db11a2500fe69891071011005600583250122010c033400b810e014c1529071064a34c40498445019a15b443681410016135c2cd8b6f16e6168c65c8dd30f1a03c2005c56d20e235f43df834d1012194c00a859b09720f0c1ca83970016211c18c871f00450056838886d028215b4575825916de2db45b98cb91b52374c14d8f5d031600fc00a40cd80a641c40438d7d064a024c15280cd09ae05d42cd8b6f16e632e46758d671ba60a6c0bf8f99037203840328f0d031602d409e8a83170217546ee40e181c223947d341759a621ad4222855b01c2027c78687110c0d038669886090d690336222834d01c203347d340e18aa634c43df834d0ca620242228def12c218442f185df0c421c4461790b88127021c152907109aa32647ea854116de2dcc0348dd3031e04dc11f406790aa258c8938d3121fe00ac40e80930c1a227c05481750dd5014e1928d3100ce014c021896301c2055e87f881d012618346568f0d02de43da070c06700a6010c4b19127064a34c426a8fd516e2362c42a807f19323744071813121fe00ac40e88bb0f6240bc4254093a1fe00ac45d88c480a7019c1928d311a46206c2b58093088a014c01584d718ea061c5b88d8b01c2175c48990e9001e182c6e587071abe10d425688bb06321bea070ccad090a09dc3568d6281270c9403380918642206a033c325010e019c021856d10da0504048878509ae166c5b78b6d16e6359c6d48e5d1ae2374c7ae8d6503d207b40f5809300ca3c340c580b501ea1724541919d0d81024e0218785086605044368d31010e024c13e8d631c760f9c1c84093810e194432985ef0d8217240c580730db21c9c4034091828221b42b684d51faa41a47928b6f16da03a407a807f00d2359c6d48d7117da3d7416b8ae30fae07d41374067864a34c42d6809100ce055c0be809f1e1a024c04c871104e60ecc08880e1185e24d477e82f70b8612b4391821482fb23947d3860882af1efc182834d09cd019e0488445064a34c4043856b12ae050c49d815709ae31d431b8f7d16de2db407480f500ca019c6b38daf1cba35c4204832b072a409c1c88505062e12343988fa50bde359436188670b910246192808709aa0ab4048807f19323f546e880e901ea2dc45b9813d1cb2001c6c58abd159205f422d84590da2146c3fd81cc82fb001c5858ac91cb22c0455e8bed164644346c582c707561b8c0be81f11d9d05f68868d8b08ae261c368812508de2404483920d06e9024669887bf0122152c6b185391f4e20fc04c809d185e1c4469d40918f7e16b4349809d01221c44874817c855b135419280870ad6255c0a1859916de2db46b38daf1e3e102419882ad00fe3df2156cd310f7e218c3498d631b26074c1568ede90c71efc69880991dbe1ff47b448558f7e207669890ff117618346af44858f0232b43d282771dfa21e424241d59a461944305891280a700ac0c38d310f7e0754029481b9a4634c44b1817704f509f647287851a621ad4219886d0f0232b43d888a31cc2095c13e82d708ca2bec57c8e3b1d2e40b41ca83911036128c47347b98c0a460a3c2cd310f7e0d343298ca30db324ec87f8023062e3052349c293122622ac10486b11e460744150850309463aaa304c44521fe25ac47c43058f7e0d341498c7b060a244c7d382752105055e3df834d02ad07c628d849b0d2505f63df860902e205f47d3889b1dfa07440f8469386fa0dd448383128a3708b428d82328c131efc0b8817d09ba226c17c924d0e210c9604383250c121906320867e864b1a4c0438a6d064a449c42d85b117c635c42b68d6517de36fc5f28d6706821b62349c08714da0c9489386930d6a16c45f3902d17d23a5c5f28d670f0a1ee240dc9491bde230c3f14785811a135c53686b5224e216c21983411f322fac2ad856710361f8c098896d0f09206e4a88f688fc71b1436383d706be446477947b9869a23944b68fa70aa51a4e5bb85b0864b021c5368341092215ac2cf8e0316e62dd4428885710b6374c6ca86f91ee21cb43548ec30d661a4a02dc05b06491e4615290711faa2dbc5b98cb92132359c39e8dd3052e179c1f9911d0d661f8c5728b908f0b09147c4460986822acc6e98d6716e62fa451385a113c21a8a2a9c129069a1c4418b88d089bb027476d87110aa509ee8ac90fe82af0c14329865109ba182401140879b9e055c043804308c609ec29b878508aa0104815478584f6021c2b580fb2102236a00bc85710a203ec2b588371d86460c73488871e0e0e6c5b786b32132005c1e5473f9a360ad2396c3dd178514f61d483dd206d118e41c8a5f1a62206a043c0871b9d097e8278f88849b1be421c8e1e810f021c42a827b049a216c12f84d509de40f47018b730f0a1e441d48dd319121c7212fc855049a216c39680fb010e09ec0ab9081087206747d3859d16e62dd46e98d95031e34b4449889102621e043fe8fe5060a118c29e827504be1d3a182c72f0815097e15a824f04122012126c72d01f6021c13d81570df2258c40e84d504be3d6c3bf80650e7e1ee441e824d060a095429e86988e7f))) (q (q (ReplayFast.packedGroup 6 0xa940338529023f21243208e4f156619544064067801632643e18c05023e01945d6806682d7068440e40df80160a9406f80a7039a0d3427f90691afa10e483a839505f632740b5915d0e2a34c42df918682d710e41e18319062a05ac0be41cd869a1f0c05386f9043a194c2df8ddd0e2a2eb417d8af51b7e41d42ae843881bf07340ba800b1afa10e406f8d310f7a29944bf8cf51bde01944698faf1e81037e3f585b110b6159c5f280b91972037a0eacd31057107360ba82a50016065c734856b16de40847838cb919d6359c03986b30436377485a8a271852455a0cbc6f9001610e44b1875102ae2994424808d1c9e195446c418994ca05fe21c912c82fb37bc4608fa7077505d6005821282af002c015896321fe03cc64e90651f6d047e7ac8dbf05ea159208eca8317022e843368719075a281c40540f382de20bc00740f1808a143a06ec38b0127113404940db811a1a8a049c6050b99006609e8018812343a42954087900e0cdc2a3400d80d21692005c00b014e025c06e86f90056061c0068a6b1a46048c5388cad0f4a1fa43f68092801b002c04b80dd012200ac0c3844f014e00344e689630b0a2ebc7fa8e3b001e036c4a0400d81ba002c04b80910056061c37c800d01f6029c4ff80870682236432a828b0d462f9467585790b7e2fbc7ac80f3031e1c0c09a813b0ca62a0c3e48b8117421c9c40580e1940a281c33640dd801602442278097014e021c00680dd14d634c44bf8f0b1de2248432d8f810b2e161446b85bb198a148428f84130e22107404f839081bb021c00680fb0122002c04b80a713fe0d042d888d917ca2fbc5f48be317ce0d7c6b38f591d2e35c481680dd1f3203c428840dd810e16c45f290990016025c06e8585001a03ec048844f01c212e408e8e3b072a0e3c04f82fb0e2247f41e940e18016003404380fb0b622f94675857917ce40b405389ff068223641af83d71de6231c07040f1874e0d7c4a886b919b226fc0c540e18016025c04385b117de3d645f28ceb2132003407d80a713fe0d0446c83a706be03742c2885b0122450c22680f30b9a10bc5418b27198a2e0428688f281bf0d041f682250535037604385b117ce40b45f48e9717ca359c42d83410016029c4ff80910b6e255c0a18f990fc502460058097010e003404880a7002a465453586f91a46048c5388cad0f4a1fa43f68093032e061a049c6e91dfa393465881e28123003400580a7010e00545358d31012210f404b8585108216b2048c087008616b4152881e802b03ec05389ff06821b22006c1070017021c1928d31001603ec00a800d0056024421c8963012615b42ce8b6f1972426467583d507a20bec06f80dd0f7e0d348ec8653054a3fbc43485bf18420b7a06ec4d701b9037e7868fc481bb03ec2b6859d16de42641e8839907aa0bec5b98dd316e2362c5b68d711ace02d40b78ea91f6e38ec2c684610a1a14141cb806503120ed40668309003a0c3411a822d0f320b340f58e79234a3b3c48b866b1be103361748b07164e0ebc45b8a0510f5024e04380fb1a4605dc37486eb12b6182c3078597001e235446988350cf6037c6568ea922ea244c329855b054a15542ce838506362dba048c015001a00ac00583251a62010c0c380910972135c3df834d063a0f8c12a81d50ca61ac43a281e502561c94230811e812315ac021808701f616645b78b71197242646758d671b160f5404882a50e7a3d3c14d82971a6a3e6417140918086348c04887bf195a121413b8efd05ee12b428e858a801b033426a8015010e002c07d83251faa2dbc5b88cb9213233ac6b38d8b221a0f542f383d10602024c00682a5052e10647f7868523921b6c4808069066e0df2006c087064a002c07d801509aa03347ea8b6f197233ac6b38b711b1642641e880930ada0f5418085e7222e2dcc6e98b6d1ae203743df800c81bb03ec03f911d18360ba4560851b059a07ac7678a0907462372006c087064a002c07d801509aa03340158fd516de32e46758d6716e2362c84c83d1012615b41ea83010bce2dcc6e98b6d1ae2258c6988a8f07c600340b7905900ca062409c82e901c21b9c37580d301ba450444d920081c32c4403288710c1641343928e2103a618fc48b898119b22404092409381260a9414b8d350d0a14543c940cd89aa0054043800b01f60c94021856b0f2216645b78b7119d6362c049cd231a6200ac0c380910f021efc6568f7f2425024669188ab12261ff4305828b0c92018632a85bf05bd005600580fb064a34c400a8537087241a403084b909ae0d3440486b1108e0e52030c08701f616845b78b7116e642646758d8b1ba60f5417d80610f7e32b43d28873031e12240988391072e38ec42385050c9a11dc2df8485054a3772033c41f1bb9018607d84890ca2194c2df909919d60f546ee82fb0ffa0e444558877108d014e07d914f031a039c09e91de802b002c19280fb19321efc6988014807f1b0452686c2802b135404380fb0b423d045b78b731b7e019403a8069213233ac6e986510ca60f541e89207031e17bc2df830106ca0dcc666877d055e0eb4213835f0d7233647b18bc680170c94698800b002a00fc021896302ad00fe005802b064a34c46918187007e258c13d403f801600540158187064a348c01f84d7127e11140438053054a41c4698856b1cd2) (ReplayFast.packedGroup 6 0x16748108f0718c62dbc03b8131026642641ea83d1073203347548fb70a1a38ec2c6417f887218446f740f3951e0684079872f1e6e090c13c40f3a1fe327460a831707b603cc6d6407380fe029c039800b212e456c60e8bee80e701fc053800b00e605d604181931ba62dcc2ee407382ea05f40a0807f014e15b4039417d94be05fa0bac07f014e05d40be8c048343258c21c8015a1fe00541e1417d814e12fc2b682a5001601ac03b8c9b099d05d6053856d054a002c2cd8b6f16e632e46e98297208e096411f407f80fe03ec6e7807f012e15b426b80f501d2002c3d08081125a05f46c58e8d02ea08d41198141200221b413481e905ae18145418afb19b23a5c357891d129643320bec56d16e231d20bac4d720e203d4074800b0f4202046c58e8d046a0ed4119826903d20b1c0038ac1170638a423f84fd03fa28ac4328a071b4e1f94630416f877214ca03fc07f012d05ae76781831be1055e1f88338826b135465291de817702ec1818471199a2c4409240bb9d9e39ac58782c7185a04941838994813f002c1138fb080ff1eb4005405b801601ac16390e4808b0bdc02d8eaa803333ac33a83a705bd002e00c80fb0016373a00ac16f07661e7a005c01920e203ec0058045008601a41a0849100fe0c8400a809d90b6494a03fc045003203ec0059071008601a4248834103ca15ac03f885b1c0501a6532806880ff0114005801920e207942b580fb0df205f4248859f16ea36543518781011a0d3410e4045803241c407d80e30016078c0ea8433008a06842d88bef1eb236fc06e87c300fe024c04e8edb09ba09cc7d38dbb22c90276205825508c214e41d881cf2015024e27584f71e2a358c7d3841080ff16c45f78dbf10b60d0477680618c0a4642022c01901f610cc005804509fe0d341228394808b002c00c80fb03aa10cc0ab85b117de36fc7ac907101ba078a020c34109a601fc0468dd90d463b340228bef092e143a01ac035004500f61749190803300f400c800b14b201040ba809315662ac46e98c9919d636a46b88be90f86027c42d8429112622443fe83dd212e1b5c3a9875b0eb23d7430e8061013a3b6c38882730172352c4cd8fa705e2401c11b873e80c31f0c52c8cfb126e02ec341864f245221140308031153a008a05dca5919f61a0c47b80611b81027e00587c314b21be4075902b0cce436422a816f0c92258c2df86e70caa0aba049c03d02ea010400c800b14b2064c0c7806500fe04c43e190fd10b6027c83981411b9e46445ba8d951126224421487fd07ba425c36b8753244a081c68d874f00c2352c20582551336161c13a88051fc9018627b86991e29010601e8019001634c40308dd316e60104049824b008619f40ea4093807a00648cd8d310016025c4d340619a6201040c78193028201fc125403d807a374c5f48b731562397400c800b00c202ec049814310b610a44ab889311221b1c04687288127024c37c811f069a4364863411f811a213c1c540bb94b2093442d88930f02023427f8d4b0153186c6e0409383ca425c0b54061807a2acc6758019001629643de882b0086118c05480610ad6050c039d2431b9d00f600c800b14b2064c032803d0f8613fc6a58dc10c3641cc46d403d8032064c03280bb031e00f40ba8073011a024c09a89bf15060e2c5ba8d95112614f444a40938032064c03280bb011a05d40058a59049a024c42d889317de36fc1c540bb801634c43de882b0ca241cc86c40b989ee08f490e409f831e1aa4006850080c31bdc69180b911521d2404f87fd0c16061c32480611c9902e637b8d2305d61942054c7bd14ba13ec54e90c1114e37046178465138e2d12033c08d0fb1010600587bd0dee0c9a00cc01900ce02a40218041002a073429d85b0802b002c53380bb002a01a669891a2808302a402180190016019c37c8175064207c42b5845500824084034897f00ca1f0c67a40a98032019c0f180a9039a16c405c8bee815302a400c806703c6002c37c896303e20d0408f81a083e329948d140a980ce078c0548613039902a600c800b219e019c0f180eb01520d0442f88488153006400590cf01d6019c0f1856d0b3a2dbc84c83d50602179c1e88b731ba62db46b886f912c6196c01580f3151e447409982e903e2230437288d50152461a0f8cb271222256c66c83af109a282433541e38016299c0cbc097087a268200cc1e3032e16c45f78f5917ca33ac005806703ca0d046ee8287074e063c0c9806900310796533844f012e0af20f1c1970016019c6988a652346025c0e6c067001634c453290692345065e00586f90426065c033817d00d21f0c1a686530b7a16fc2f04197839a019c0be83410016084c21c81571092065c42687c309fe0d3436f41cd80ce05f41a0800b0426010c42f84391092055a0bec00b14ca29da06fc40b1bfa09542c38c2f078234ea05ccf591b7e00340c786a9026e47fa03ac08d0d9101a61a0808d112a23645f78f591b7e063c0c9838b018626fa033c00b01be05d464c87c300ce41a40348d3114ca1bd417788b1185e1d1c3a28f2b0c9223dc8c04069a0d20a943f585b110b615842b380b917ca2fbc1f6846d19723d6403a806923060a5c58a818e82d7029c4ff889480cf037c00581751932019c41083210a521cf4559864080cf002c06f817519321f0c0b589630df2)) (q (ReplayFast.packedGroup 6 0xfc21c804b033a011c02d800b01f204ac000879b01360714449409b909a216c486404b807e011c07d800100161e6c1a086a3193e1e1c5f74047807e002c02d804701c6026c6e7800b00021e6c5bb86a2808f00fc005869d1b9e00040058341008e327a024c6010ddd011e032826d001600043cd86a317de36fc2d0803f801600043cd805b014e020408380fb009231f44858ab50e0a25643508e8d0eca012c790849b1f3d00e642882668003000402380fb0016242c0418039007e13542b58053a29e457c2cc82fd16de2dc484c910d08f2259457e403f8072000402380fb0016020c02d80a714d6136401f8053107232ec45786fd0286255c0c68ab315622ad484c8daf221a3792029c001014e136401c804701f6002c485808315aa014c0a18957031a204c5598ab5056e44343a5405380b6011c053803f14d600e407d8d230dfa014c45787fd13b1014e00080a709b2016c535804701f6002c48580831a461bf40918a7108861ff4826876d0ee21c1c2b78131031a2acc55a8ceb221a0a1c027c4991cca0d841fe403f8002136400587a10072011c07d890b0106016c33f8ab51ba6103438286a11b16013c19686cf1d8e08cc2af87651f0e2b7c507857104c22a9201cc001008e002c4858083007e1354064803916e22ad42cc85670ac2014a01cc039008e000401f84d50016020c7bb883900b6032452f80fb12164434746837f08922b641be813b05fe04b405988ad109a30bc3938087034204f409b8135017633345b68561162235c46b283468167002c199808302ea02cc1d390ae825b0004023800b0106242c01f84d5221a0df481680fb066600e47bb883914be016c246916f1a361e04092c1711159032601f80390002011c07d805b0dfa3264125403f8072297c000804701f6002c485808300b6029c21e858502fa1e8426c8fc70a9204b433f848d15662ad420687050d42362c8868e8d0be617d42f886cf1d8e1124569920d0a8e42bc50683a1107500e6000804701f6002c48580830192061c01c84d5229e00fc5b88ab50b32003407385670ac2477a01fc001008e002c041803909aa03ec485914f05fa0bfc8af80c9030e4434746902d024a0df409d921f010e06940c6803f03422ac42fa804b10c2397431a869b0d85069600080c9030e3a3409d8039008e03ec092800b01061354485914f027a04dc0b682ed02690686005818d007e2ac42fa87da82e330bc0e9829302e241dc01240b38016020c3c0817518b642bc09b803e8073016c0648047000203ec005890b0106029c535843d0b0a1e8426c80b30b763f1c70a914f094a129c17d81a51d1a068443a82f91d5616fc388829f054600e20d2c0fb165e2ad41e882dd0319068602d8c2f0e4e21340648a6b087a16147e38e15091a000405384d90016242c02380fb15aa020c49687a1030e4434746837d0c722d641f490af010e23f409b834f1e8d061e02d8047000203ec005890b0106258c0bb8d230dfa1bac37485ef0caa05f426a841502ea3cbc38687fd026624f4143417580161e043da86391d1a05d20bec9630dfa348c0bb86e9087a16144e68ae9125e2512064c047000203ec0058083054a187c33f8ab3156a3d6484c8ceb1ace3a342f383d1050e3abc69a83f30d0a032450491c918420694043813b8016242c04187890be218e2023c0470002041c26a800b1216020c2b5813b0286255c7e58c3306620cb4197817d01d203d4163859916de2dc46b3902d1b9e487c7b483ad1d8505f600580830ad6135471782988277016c00580010106041c26a80470ad6068469186fd03aa038c07a813b01222a3c0be81cd030e073c1618f951e5e0d6c89d80290b4e09d41538979079d04ee2b584d50016242c041805b0f4231d403f842516e204ec3598d8b205a2b341198c010405075637e805b00160004041810709aa011c2b581a10b6a02440be81cd026238bc0c641cd9a460be47e48efd0b1609dc2518f950e4a16541508f2e834341c47ad417d8f6a074c04c8f2281230814048417596e22ad42cc818d0ab604c409941398f6a20cc0e98099115a364c6b18292826730bc69d403f801606345588dd31cba2dcc2cc8561007e3b3c2f9922c824b002c48584d5205a487c6008083221a0df44da8567066a27942cc898316da2dcc8078d711ba6294c52886bd0319011e000810709aa002c485808300b61a746e885a1024a03a407a8b711d9a4434023412589aa002c48580830d3a37442d080f5027a2dc4302812480ff0b9c4da923516e101ce219912c8003016c005800100b6002c07c8a6b0ac604ac220405b808601fc053807309aa002c485808300b603ec07a856d0bba10945b8813905d204968868b11160e0dfc09284711ed903ce07a80e90016001c0fe8fda80e701fc053800b1a1601fc053856d00b603ec8388dcf01e6167403f80a700b603a407a9071028221b4039856d16de2db46b38da91cba35c47ae82d702660b1c89b8ae508b21f5c137413390da050400585f503ee172436040738ada116c25f89b50b362db46d48d7105ae38045298a071c4d016e03f80a7001605d403f80a70016342c03f80a700b641a40be405b801601cc3cd86a317de3d646df807f00b503367778a2280b7029c0c781930266002c03b805a80e701fc053906900fe029c2b6843900e6002c4b180f3183a) (q (ReplayFast.packedGroup 6 0x2c00a8a6500e603243e08529025e024409c8dcf185e1dd43fe856b006600f4021804b0b3212e41298f3303be0a847ce8efc8097005c2b5814316de2db46b38daf19ba012a021c03d01c604bc2468d63026500f60008a6501921f04002812f1b9e005c01980730a52255c2b58139185e1dd43fe8c350122027c0a1801500862acc5588dd319d6359c6d78b730cba166434284b9007a35ec7314133800a000406487c1025e024404f81f1002a1234232827509f20ac429281cf12f6402a097c01500e6005c005808320e22572096c00500021e04687823303ce45c2064c0c9000a0054039800103e21bf40a187ab015b374c5b980170ad6385a039c00114ca001405687c100e6024409c809f185e049e7d38fe51d561c4413a925880e7373c00a8001015a29940398123802e002c041907103262acc65c821b054a374c5b980050b3a1684247856108d246446c480f980320d541ef91e2815b373c064800114ca01cc00a80f901ea03a400b84d30016020c000879d2336006c6e88c6316e204f4886860515060b1c5838ac1015a02cc09085d104ca0c4a090c903121205ea07cc01719320052064c017002a134c00580830a8102ce21383ad0e3902b67468d8b00161e2c3ae4043800200143e080170016020c14c818d1a461c1c09880431dfa3f2413b8f150b1608e489d8f33095e02b40e9805921c1027e27b9164808700043e080050266093c0e982750c29005600280170002002c0eb801509fe1d548748a650a52010c10787328087001400a8001002e002c09f81d6802b001400b80010016299449f809f0086005204fc00114ca24fc00b800b000a075c09380430002001400b800b055637bc05589428087083c6e74015802e002c00281d700020482002c043013e001400a80fb01660d0430980c9213233ac6b383d1050e28943ef8517184103260028017002a03ec5598b6f17ca063c2ce82cf112102ce00080b309fe10e400a8017033a33ec49b8c9d110502a652d80a91401001600b801501f60cec002809f8016020c04f40bb87a20a1c0c187f4800b000405984ff002a299421c912d0282001417d839700ca027a059c00b0102027e00b801501f63012025c0e908ba460c59184750c0900f6005869502d6437c4aa4015807a005400b800b010619da01ec043000200548678073009603d46e7885f002e002c04183410d2239dc01e8bee8097000400a90cf008601cc00580831c82064a00ac0010016005405985c500861ad452c83410b622f946b38cdd088a02cc00b80150016171400080430d6a29642d88bef1eb2050404f84ff04d601940c580e306820f0c4b590710766012c1c082d3102243fc46f80f50ada217475f82d717d23a5c5f280b524322b8c591826f07561c6c38c8a070fc21b8c1de8fbb0d8102ce0008a65013e13fc3e0907f008602a422290ff127632745a48395013226b204fc0150282002c040809f10ba023444980bb1f9d027e0008a65002a111402186b5013e006c4b690ff193a41942118fb7019230541f083e7016503260058f3d1db902ce83880e30016020400b8001097232bc286852701663d7457c82b11b1614ba059c1eb03d21ee204fcdcf002e15b400a886d0282002c040818b156236a416c81ed03d207ac6b88ab319d6000400d809f12a2198421383ad234a3124529409f802e15b443681411b520b646b88e5d0002002c52a86c714ae28242f98e3c802b000404f84ff088a010c4b18014813f000404f80b3017703d404680172052373c5f78dbf01760ba41c540bb802e0234005902917c635c45f78ebf092e217c2b680f501d202040008ee114f209a410c84690fdd02ce000809f011a002c0408dcf068231da04fca65127d00f66df803c80b707ac5c4404b885a0e3c2f58d1e807f023444a40178426000602d80010016027c07d804b007e064c6e98be90e5a1e6c4498b73106244c400b405b8002002c3cd804b007e027c07d81931ba62fa43518ab5205a3a348868ab319d6016c05380b3121613642b4820d10ea256427887050e960f7c3b28f870406127c1d48acd030604ba059c00100161e6c025809f01f6064c6e98be90d46016c2e9409f809600fc000800b020e027c48584d5016602ec23f9057172e3d646bf8dbf03220df41fc84ee8177041c04f84d50016242c01f800100961e6c44a8dd913ea2fbc1fc8d808167041c04f869d0015027e000804b00b6002c07c90f901c6327a035cef714aa3d9452b8a05037a2232025c03f0002002c0408083014e012c6e98b730aae1672025c03f00160204053809f097e01dc025806b0996157c02d808301f2038c2728fb10aea2dba04fc05b0016020c07c80e3007e0204053800100ee1e6c2b5859f207a2dcc5ba885110ae374c6ca818f0e5a1e8a025c05b0016020c07c80e3007e0204053800100ca1e6c87c889517de3d646df9073031e027c09890e9040a011c25c872f0b3e09d41464047840a1b8468b829d0e86431477e403f801600043cd803f008e03ec02580831216064c26a8a75156a3d6c81688ca8097012c01f804701f60004005879b00b603e421c812b033a02cc0c98dd316e62fa408f809b112502ce01f843900960674023805b001603e409580010f36020404d889317de36fc059896306ae1672059c047007e016c21c804b033a02cc25c85808167) (ReplayFast.packedGroup 6 0x2c0218d7d008e012c00081d1001a3e9c810808300c100360258047002e00cc006803d01f635f442d800b0ab6159c2b08061010629d43128f410f061e3c1d484c71699018601e8049a0be130a000c04b008e001401280430066003442d803d01f6005c000800b0092358468d83f1040e075c8658f330f0229d2025c017007a03ec0128001001612e433184fe808f00cc006885b007a03ec00b8341109100ce005803d002e011c041867f1ba62dcc73480328093001401280011ac2418c02482ba8067002c0238083002e00f407d9021000a05dc02180250efe012c00b803d008e002c041867f1ba62dcc8c880fb0002156c8688f41097200cc3168d1b20c60122019cdd317d22acc6b3800d06821a440728032808f011c00b803d01f60034005856b00c20f741d4807310ae3b0c8108f0700ee1aca039c00d00c20ea41ee8047002e15ac01e80fb001640842ce8f0700ee2dd43598d9519663b0a030c047002e15ac01e80fb001a002c81085d90b39011e000802509fe005c005800503ae010c00681770efe012c02387fd0682346c024c2b50ce62f72023c005004a010c00084ff0efe35840bb804b002e002c0eb8047109a188c2ad80491a36418c165923b17b9012600b803d001a2aac3204047800a05dc02180250efe012c00b803d001a0004312889100ca2fbc6fe8d171eb2431469d86411a360b2a021c03d002e002c002812b0086075a01ecdcf008e005c2b5803d0016020c006834109223d6c2cf925301ea2dcc5ba885710a2374c6ca8191138600ca023c00d0016011c2e2803d0002012452c86b48093003442d80170016020c1a085b11cee2fbc09e8f591b7e01840c94047804a00140bb80470efe012c6b180491b9d012e00280250002081c275923b1e6501260128005008e1dfc0bb803d001a000400586f30092213404d846109ee027c205820501ee077c8748845001e39b469d4049804a00140bb804700021bcc006834112c610cc3bf803d0016020c3488e7717de3d640c986a901c603a4049893505620aec7668f3304e61a3401d80f705c20d7486b86ec808f00f4021c00d0016425c00b808320e2064c6e98be9112a1e3c5b983ed106e464201ec017007a002c00281d701c6000401284ff001a011c8398dd317d2010c87486e10f023e12023c001004a13fc00b800b000a075c02190e9011e05cc0234043807a003400280170b22002a01ec001004a13fc00b800b000a075c006803d0786216c088826b00ca0fb2020c77b0d9500f60028025000213fc02440338d460032012c00d011a002c0408017007a00cc2b5802509a6010440a8e17207a2dc45b9885110ae3a346e98bbb01e500960068017004a00f60068017001607846e98b7317d2047a019c033007a05e4020cc99002d00f60068017004b00f4046800b010200140eb802521d22ad46e9803b1b163a345b98be905ce225444983dd0752216c42b8ec31f0e2e1c287822f1c52132439b403d801a0234005808120e2425c63b4033801a005c046800b010200141a086a317de3d646df802500ea037435480e90081009600280170016075c0718192802b1184573400d800a00cc0008529001600f40418017002a03ec006856b0532050c4ab8ab3156242646d78b930cba0a3c203839d23be0f52006c001000a012c53280330f8200540128775024a00346178d1b1332010a012c001000a012c0f880330f8222648268209013e049a006c04b0002299401e80330f82001400a800b0eea30bc0e9800d01be0c8c0ef82e100490036002800114ca00cc3ba8c2f0e4e213402580150f8204940f88529001600f404180fb09723c5469b915f0a1a147c0398091165e2ccc8868f05031a039c006813123be0dd4195842112ea10aa048c015000a00cc0008529007a03ec1ea91171cd602444a58951117102460028033000214a4005803d0106005407d809123be04f42fa8f448123001401980010a52002c01e8083002a03ec05e81371e8d01ce01980011e2a143401e800b002a03ec00b80830972457c002852908ae159c2cc8b6f16e642646b38dd307a2179c073800d058e33346148b2713263fcc1d7404b802e0054005803d010619fc6e98b73156236bc55a80050066000429480fb009615ac0a18b9312ae371c7a188130196391c147855f1cd606040e0871c809700cc002803d000214a400a81230496002c041867f156632e407d804b0ffa226468e829b041206cc140859509ee3e9a025c033000a00f40008529024629943ba8c2f1c3200f400a80170016020c3e84025804a0aca01ec015002e002c00281d70256000401984ff0f8200f4332404588d2295452b8a09092a37da019c0450066002c00a80ad03c1011601980050016005400b81e11ba62dcc55a8e8d156236bc04080fb000215ac609803d134e1bf4173833d0f2e1c22019c0170066002c00a81e11ba62dcc8cd40439a9612a46b44033800a00cc00a8017000229940f88439007a20e40ce87a71f4e012c3d98d0f113a010c7309171008a12e468d84b12379012e0028439002e00f40ce8fa7006600043d3883914ca22b40548c2f10ee13a46578999247e346c29682b50826077438840438066002c00a81e1156a362c040889d025900f600280170156002a019c017002a002c0f08dd316e60014095919b03ad005600280170002))))) (q (q (q (ReplayFast.packedGroup 6 0x4337417f800215120bec001223d05ee0008c0882f3000431e417780021b520bac0011f4505ce00086a682e30004606416b800242320b4c00121a9059e000865e82cb000415441638002121a0b0c001082d057e0008e6682bb00042e3415b800238120acc0010bed05560008bd082a700040cd41438002394a0a0c00110a504fe00090a0827b0004613413b8002056a09cc0011e0104de0009184826b00040ca413380022b0a097c001043d04b60008162825700040b0412980023a42093c00102cd0496000815e824700046dc41158002045208fc0011aa1046e000811a8117000404540a38002028a052c0010149044600081da821b0004389410b80023432082c0010e0103fe0008eb081f7000474f40f78002416a07ac00113a103ce0008db681d3000422840e7800206a2072c0010359037e0008d0481bb00040ae40db800210fa066c0010d0d032e000844a8193000422940bd800205a2058c00102c902b60008e36815700042ac40a980022a4204dc00102a9025600081588127000408540918002054a047c0010129020e00081ae810300040d5407b800206c2025c4f51f4d010e5028a090b6500a603d806f199900361ef8992801300040838009001a0d041b7879b005215ac02190a110b6255c4458be517c6359c6b882410c3a3d444da8eb8808715ac0404029800200340048043020e112c08d8165034e012c014808186822faa035c00101463142014c617223e354404a8fa7076609cc2a58028809700042188043023600240b281a700ca00341a081070ab6159c2b0861709ae023406d8be517de2fa46b384971d5a08cc11a81e71b4e093c6de8fad04e62af4564875f1819010e083800d06820024009915b17de36fc7348001001a041c1a080090026456c5f78dbf00862fac2cd84b909aa274474f83c506960f82021c0010012059400681070682004c8ad8be7205a2f946b3844b0ab6159c021804b00d613540948e9f02fe0f12035cc011dd5012e00081651216176c74f4043801a041c53680270ace0d04004801322b62f946b38f9917ce40b45f184d70086300c775404391fe00ca013c0011c11004e000836e801b000400481070026046c006856b0e26112c1b786870a8a087c16281311b72059c03284d512161e840088957125a30cc7e5832d065e16645b68b711cba35c4886902d06fe368c90f83130d1e2c044308ce0801b000400980090019004e0008107004e15ac00982a500121c4c2258195043e0b1403284d512161e842cd807f16de2dc46b3910d0ad23da2013c001004e00240b28431054a041c3898195043e06b404c84d501c60f14617859b00aa041477e4027820e0024000816508621c4c0ca81ad01320f14617805515ad004e000836f00130004083856d00260d0442f80270086456c5f28bef17c6359c6df8d710012012c0128f990b36132c06690a11412223430e404b929a4852004c00100260d0408380270086456c5f78dbf023615b42cd84d50011010e000811b14da15b422589c90b622fbc6df84ef0002112c4e48d0d014a06ac35a893b1c1e33cc3984027820e3a2c009402589ae02346cb40138002041c2b687130896004c08d86870a8a04c40328025004e37e41df83eb13a202d4436895709aa242c7e58c3306620cbc2cc8b6d16e23974886902d0f8e10041bf921f17f900a6000811b16c2402a013c001004a004c08d854500ca1a1c2258713020e15b426b87a10086163c013886d12ae24b42cd8e7916de2db41ef84271ae201ac39d402780021e8426b806506f6309c6db802700521424694890b00962dc46b18d8b221a40b403ac23306fa27ac02ec1e70691010e00080250f42041c26b801302361514032868702621c4c2b6804302b63414436890b002224b4442859b00ee2db45b8894b12a224646d4902d0bea0b5c90f82628097000408d8d1f05620aec4138288804b0004009811b0a8a019434381310896041c2b686a7014600940528c0d10da135c4ab8d29016a40545b68b711b5236bc6b88d8b19f219742038f51037e382c6b68482802700042258713020e012c1df83eb00ea017400940778b3639e45b8902d243d004e2b6815112ae3f2c43682a500ee318c62f8c571d7e36fc7eb8e971d5a35c47688c8d19f2166c3638d6501fe124c02684cb0b5e004c7984077854a3e647578eeb097e39e202ec001009601d4389844b077e0fac0a8886d020e163c4ab82a50ada241448589d1061e151407183c515d6017412b8391072a0f941ec84b90e5e166c73c853116de26145018d67144501d6000844b0e26028c3df8545035e0d4c1e2404b820e15b426b859b16de2dc46df8d671b1640b4025807380e623fc3d082a51f32289c7b480b113a607ac4358c8e80e71e846b382a51806018600b8eea80970004083844b09b6011e152856d09ae166c5b78d671f322dc48168b6d1ae221b46b28047180602c2023c56d09ae166c5b68d7110da35946d48ed1054a2dbc6b38f9916e2362c6df8a25140a281c5b18c11121e0a947cc8a271ed202c47c989dd03d62a343b4807911c5010e000811b0862002a012c0010862009201ec29116b20884601403381623da40f98290804b00043878005021a1f141e24017898a2cd2006c1650d0d002e00081690dfe06b2002c0010e1e3c42000c033002e00f407d8025000a) (ReplayFast.packedGroup 6 0x2c06b805109aa16645b78b6d16e242646b38d71205a02d44858389243e300406387fd075a14cc114884d11561e044f58ef3136a11e42e48b68818f242c8168c01243e44345128a271dd62814503900f1f260cb424c8ef912a618a45e240b58146088a028c03f01ae025c2b680090036134c8cd8b6f16da2dc45ba90991b5e362c8868e8d205a179c06383ad00a202146c7890b0f420b2431d405181ae002c53b817312e600ac06a806502e215a41da8449016a02cc0288a83073e052c71a40d5827a1bf407381110c1e1b9445e8730818f025c00d919b16de359c5b8803f01ae031c06a40d78dfa29948cb40d58012025c00d919b16de359c5138a2516e244346c584d3007e002c37e8a7714ca3e644c2802b027a034c07380650ad20ed480740d38012359c5128a05003642642f38ceb007e038c08883d1050e00ec1ce811c80171bf406d80bd12c6033400580930222015c02c8fb721da24bc373403f80120a9406980d701da00fc06980ed0036035c15280db01aa2dbc5f2919b23222254448876702cd03b608280d7024e034c15280090206006c05389ff0192084c44a80bf01ca020c26c8be517de2f9c5028a07141201943448cb919d6359c24b902d1de608cc05a8f4f0af242d4716890101d9034e15280090206006c37e80d7024e348c06e80d30ad62764083852909aa16645b78b6d16e242646758d671ae2445c75a8479050e34d475786550cda350c3748b9b12920a1422e41078012040c152801b01ae03740938d2301a627648cd8b6f197242646758d67052e3ad423c82871a6a17a2069c6fd01b6258c00580830dd2034c34440dd9a46049c37e80a7019229c407280830d12034c69986431c99035e15280090206006c04b8e430ada2dbc5b680af10d232e484c8ceb1ace03546b884190536179c23c8ddd050e289c85a87390cda350c5cd8b9f10d62afc5ea822922ae072a06ac2a50012040c84c8ceb1ace0f441438d3507e62824610404390be223c00fcc1917dd006e00f801b003b041406a401b803a006c2b6885f1b3a1a42020c0430275007e00e83410036002400f8041007f39a45b78b750e7a365401f4041803e00244b18105024e04ec0ca868901160294069865b0225007e00e801b0012040c1a0885f10d247c43488be5197242646758d67053610647f78579050e0fcc6d3801f216a30840708d5707a5007637e801d008203560748127019a022c0bb4041803a049c69186fd001203a407f80830d12022c05280cf01a6448477e80411c99007637e801d01d2033404580f30222037407240cd80f6020c0968110818f40b426b87a11a02362c2b68a25144e281450389851ec61b3477c81ed10d60ed43158b54808706540458110803b006c0048103054a21a40218e6916de32e484c8ceb1ace0a6c20c83d508f20a1c5138da7119a00746c8404380361bf4021818900e603d40ca40738ada135c2cd8b6f16e236fc6b38d8b205a01ca021c6fd014a065200dc01b03aa029c0048103054a010c4ff80bf112a23645028a0714122f945f38cb919d6359c816880f052e0a6c34a8a27018e06dc3368b9b17aa11745f8899311fe005a021c44f014e002437e817b012e348c09380830d12022c06780d315d23bf4726858313a9006e082844f02f6024c08880f3025a020a00acd6719720d04407829b036a06dc73591831702362486980188013041c0048119002a134c00d808d038a1a8a00ac0cd0012046400d808d020e04cc42d85b117de2fa45f18dbf1d5a35c400a856b12ae3d4406b859b1dee17e461c813500ca029402188e101a9010e25e804313820e4c3b18632826b04d40838009003604cc2d88bef1b7e033400a856b0b3612e40ec413580120464083801b026616c45f78dbf019a00542b5859b099212f45f18d7117d23a5c5f28cb910b60d04071811b03220a6c01d81b50d1d005600a85fd1f4d005605880cb0362005407983b3048a108200ac0b101960054040896d1d1104ce0668105025d03562f988b4819b006c1a080090232023468c81068037002408c81dd021a032c53280270036046c06681f102fe46c406a8d330b51035608d817f013204340f88a65004e03348d88e0f0196046477f80d51276152c6b190ff135a13a447889f8803707740048a65004e255c00d80cb021a041c2b5811903c2134c2cd8b6d16e236a46d78e5d1ae2362c14781e502660bbc09a8085013248bc61785c1116234843e787811d8e08cc0f38efd026219747c388670d1d07964ab856b10da05446468b2d03c7295c20488eb1c790786086812f021a00245328eff21fe23c446f810702320a940ee802712ae006c2b5886d0b1e35d45018a0903c2019407980b503c6289c4c08f2b03fe1e042cd8d8d1751078e43689570ad6318c62b8ebf1ae21eec64641e19dfe032c87f88f5004e33441c884b9195e0f9c1ed859b0a622db412b8da919f1077e69880a500f50776004810d057100060008e4483b7000427041d98002137a0ebc0010bc9075600083b683a3000430c41cd80020fea0e0c0010cd106c600085da835f00042e541ad800210ea0d5c0010d7506a600085228113000404441a7800212ca0d2c0010cf10686000822a8337000440b4195800248820c9c00106a1064600083c48233000408c418f80020b920c6c00103b1062e0008250830f)) (q (ReplayFast.packedGroup 6 0xa94513810316de2db465c8da905363d3c0638da7188230940a68e5880e710e4207808280670054086803d054a00240818439003600dc3d084d700e6187c05880ff0106019404580f3019e0344025855b0b362dbc5b68b711ace3a348008032809702c421c89411c761082000c0b1087200042fd811107aa0f441a582fb07320e340258420807b10e409d8093022203cc0958082806f005401e8341006e03b469380a30162036c0858082806f006c01e885b068210e4052810b0d222f946b38a27130200dc04087c309fe431c4fe83950ef2211a040c015007a0d0400d885b0872042c3488be51ace289c5f48e97014a29b47cc898512fe33444a484b91cf215b406940378012005401e83410036216c21c810b0d222f946b38a2514122fbc6df8ceb197202940488beb0b3612e42fc8397072a180c616809b0222020406f80370b12211c326409b8682289c08180c7216a15e2048c0150286020a01ecd31007a036c002806101461efc09b80830162037c095802d00621a7c791877b0c95018615280090206005400d919b01fa02bc5b78dbf197242646b3829705360f541e88d35144e1454062873906021a141d78b2317aa319c22e8b4f231a42b443381f30f1a1da2023ca17012100f66988015003610e4052803d000a01840238a650f7a42c2030c0a5087234c43df813700a6194c01880de807b10e40588052802b006c00480a70136030c1a0885b13fe222c5f28be9197242646758e971d5a025c03080c912ae0054042803d041a299c6928f030bce3854081880f0d16191c481814f0cb10056030801b0186216c1a080a713fe222c5f18d7112ae3bdc04d80090192025c5f28cb917ce042c04a8103101e005405084c1065a15dc0f989bd1535018606180970036216c1a080a713fe222c5f28d6719d632e4004811d0162161401e8a6701ba065a01ec01b0186216c1a080a713fe222c5f3902d17d23ab45f28d6717c6026c485803d00c1047621e801b0186216c1a080a713fe222c5f28d6719d632e40048097021602c42c2809501bb34d41f98a2714120372089c39306021c52061c0090226006c08680c90185044e535810d0136029c00d80090226084c08e87fd054a22bc459876b0f9643bc3a180ab03590476053809b0012044c042801b0192043426c87a1121624b467b8985023a289462f8c5718ba3ab481683e9012e00f400b88fd0162038c072411d940a281c7798ea31e99044e53580c9014e025c00282130b0a2102070c0ef111102560ba8095024605c408a807a8137029c00d844f01360d0442d89ff11162f945f48be319d6359c74b8d71012e034c070821300120d045128a05144e26ac00d895710b63e644c3811d130a04047518f6502261b1a08ec01b12ae216c1a085790d2a0d541ef8f650c8e044e2bb814f0d1d038600d844f0136216c1a080a713fe222c5f48e97012e034c7568be51ace33ac65c8be717c600240588585135628945138a05141203745188a671f3226147c98ea301c2038c2fd81db00ca40047cd40e1a05a006c07088ff07d200f433040e19ed216bc31781ef16a903760818f4f05360a5c143847304ae0e9c6a38271091a2b8c711894081a7042c05280ff010604c4058812312ae00c480c86c6818f040c8ab829a8137113c00d800901360434061ca6b016f25fc32d8f80816b0c4429a85d48137025c22780a7016216140868a6b0de2020c7788cc5011603cc13f894080a734c4052808280a3051c36240059a6200140ba811501bd013e2f380b7009e01b4078404f97da2abc04d403f81ba02d200dc01b007e01441a0804f01da034c69380d500a6131c25d8e251ace289406187830f1e4692061c04f0036014c26384bb001201441a080d3007e03b469380d5021e030c7128d67144a28247358c2d1742460c51390990bce33ac063856b02262e5c7468a9517ce222c41b8a4307be262c8a582f3016e0382089c20d001a18ea061c009120624241b89085144a318c8c48cb70799014e027803f003601441a0800901da349c06a856b024e034c082859916de2dd484c8ceb1ace36544d58a25140a030c0298915020d014e2cc8b6f2132179c5b8910d00a603bc8f4410780ca01c434b83d11bba0e740fe40c3801201441a0804f16de359c5128a051356006c84c85e716ea36545b68daf19d600fc0768d2701aa15ac069890312123364061888b0f0617fa061c909120633645cf885714861c848a582f3018619b2063c56b06821e6c26a890b0b3233dc5b78b711306359c06340d5820a036c09b81650126047a069c01b00a20d0402780ed007e0354035809301a61f0c33340d3803600fc0288341009e0354076806b024e06842b584d501a634e2076c08d1ab9035642f91f1017a0682027c10500a20d0401f801b0012029c04b89ff035203241098127010a242c07280cd02ee038c08a805700b20b0427183df13b2013c1438bad19d6462488b80d4809f136432a81f911162fbc6bf804e81ab2c5c5f284991fda222a028c03f00360024028800b01ae02d42b584d50b322dbc5b68b711ace35c481680d51216487c6008389018e0eb45a3853317be21bc11440d59a46049c37e85ad02e625cc01586eb01aa182c3218912816b035c69181270dfa029c0d480c9088603340bb8d3300b215ba028c03f0dfa006c00480970ada) (ReplayFast.packedGroup 6 0x2400a80010ad6006c4ab8011213200845b68e5d1ae203a401681df012a038c088886d099a45f41ea803b16860c34403400d80120054000856b0036255c006800f005e004484c8d670bce03845128a27140a28240108b6d16e236bc886828f0d6e2a0c8ef8469131a04847b58376805f003c00d800d00120054000856b12ae115c25d8d77065a2dbc5b68b71021a42646758d671b5e44342f380e1144a289c1478f1f140a281c1638ccd150604c461481210d4a0ddc08383010e2e09044c9400f80360054000856b001200446b3802f00422db46b8800f005900be00480150022359c5128a07144e33ac84c801b001a00042b5895708ae00bc071803716da35c4086802d02f23e644c2886d1ec900de00480150002006c898802c805f002400a800101c2006c2b5895707aa1a546ee835507be0c445808b0519c23964614814f1f96264a016c0e9021a299405b4021802a39a4000400f9dd63da44338d64801b34c40048015000215ac00d8957001a004484c8ceb1ace03845128a27140e2824010800f01c6040c01685990972134c76484c70146094c12a86b708ba079c0e7814f051e2b8c0b18b3f04de21b40e382da805b002400a80010022426407085e70ad6006c4ab8b6d1b5e0a3c35b8987131a14fc034400f8bce445c65a800e8043002400a800d0022359c5138001213203842f38ceb1a6215ac00d8957097635dc1968b6d16e236bc886828f1e3e100c72c813116f6003c07183c901ce01941ba400f9bba333c79a400d8012004484c8ceb1ace289c00788a50019004600a8e250001003e07180e903bd00361ea8ddd119a1cd401080b4800300540088341003636140088341003600540008d27016203b42ad8567001a003c071802901b602b2014c11f011e09cc0c582f7041208dc49c80aa801f00542b085670012000400883410036003c5f285b0801f42646759117200602ea006c0110682006c00a80090002349c42d8103015e1a4414a8be48003006c008885b068200dc00480150872000407a800d001e13fc01480b101f617ec8df8395072e044471d8c9d05f600bc108818f21e21a440f3820917ca2fbc5f189cf197242646758d671b7e27f414d829707a6060c3ff85790d2a166c3c08da70e721c2c72f8ea3092a2d42014c00d001e000400d801110b60d0401b80150d222f945f78be319d6359c75f8dbf1ae228942cd8a0908d201146fb895109260b64098814d0c5e038c0be400f8036004442d8341006e00243cd888b17ca2f8c6758d671ae228945138f99245635944c28f6919b2403c14881fb0a2618ba006c00101ea10e400a80090ab6050c2b6856703ae020c00684ff237e0e541cb81111c763274017818f001e43c410480d1139e3aa44b889f8801b006c008885b068200dc3cd888b17ca2f8c6b38eeb0ea60a440f382f08003006c008885b068200dc0048015011a1a4405f8be517de2fa45f38a05140e28246758d671b7e3ab48168a27005a00042cd84690bf212f48c18c2d00c203bc28980290bea0fa431988c7001900060398009002a00dc00d80110682023405f8a05140e216c3488be51ace2f9c816802d17d23a5c5f7849719d6426465c8a090872156c2b38a4500ee011c25c84690d02000476780f3164a09cc0d783af1c76341c1e64047816210e402385fb00ca03cc28782732129011e04683410af2236434a835507be0e9c323804700de03c203bc3410206203c14d82970d2a191c0db8aec80e7002400a8037003600441a0808d017e2814503885b0d222f946b38be7205a00b45138bef1b7e3afc6758cb9141215b42cd84690bf212f461691830136018407781010a2605347d04061868215e434a800c805b02341a08beb09ae159c77988ff1ed1004600d810d01b600b409b806102220a940088a650f82069445887e70b8243bc3a380b10106047c06780b91a9501860958138802300dc008890b002a135408680db005a04dc07180090036044c03080b10272020c0888065023e453c06780d105fe01cc2ad859916de2dc46758d67221a40b41438eaf06fa3004043407381623aa4210824f0962430a030c01b002a15b4436859916de2db45b88ceb1ae240b41438d65243e30042a3402d821a0054008801b006e134c0308085005a07c42b6886d1b1e385c5b68b711ae2362c8868e8d245601cc3fe8427075a056c2998781169608343a6924f19b101ce00480150ada385c5b790990bce2db46d48d6719d62dcc6c7801b10da28945038a0900e6038c0778af71f4101ce33085af029a0cdc3db402d8022018401b8085002a134c06d810d0012006c3d0890b005a02c4072817701c600ec8a78ad505fa00cc0b683ad01660d3c541804b0b321b345b683a512ed012e2b3884280672d647a58c02805b021400d801509a624b448587a10ada21b470b807700fe2dbc4a589511ace1b341d68f688023006c00480150872043401e8103054a00cc07a8137010604c4058814301be04ac4368011005a00bc5758f7304b6096425c84ff0b362dbc5b68cb91ace08fc6d4829b1d5e38046d391e280670054004810d007a155421c803314ca25fc6f788c311a6235c048808101fe01cc04580f3019e03440258fa70836403421b4081802a0a94004801b0ada21b42cd8b6f1972359c20c8080812310e425c81ff1ad60e3c71d8e708103))) (q (q (ReplayFast.packedGroup 6 0x2dbc5b68b75213236bc72e8d710482365430e8d651ea2222c1c3804b136a0ea45888c530082284445b87c7001a2d0a020c9570081012e464888a809303d425c80a904a6073c83081230ed6075c14e8140808f042c04a404589ae023482040318042000c00080e9002a41742b590970b3a2dd46ca915b014a042c6c28164804303a400a810d01fe0084088808b024a020a010c01500020434125800300621e8452f802512ae03a407f80e320ba135c097856b0b3a2dbc5b68b71197233ac8168241004221842be87fd0536060c0dc85ed1df224144f54021800203a400a905d000615ac2ce8b711b162db46b88e5d1b5e2dbc67590991972297c01289571fc23d440108a568063297c01280e9021a03fc052897f00a63e040918031049100864d989b501d24174086824b025e297c012895709ae15ac06987a11d8e0114010839b1e36100c0a4814f1f4901163d0803709a208c41dc845f00de3e1a010c9b5004101061cd8f1b0806053c1a2401f8dfa269a00ac003000215ec074801f14b200944ab886d02a2005407a84ff072a064c19584091d7a2cfc0f38d951d36094a00ac0030002007c52c802502a221b44ab809700a203a40ce857b002a01040468757112613245f78be31d7e2a546b88c8d0da6078a020ca59004a03a408688392122056c4578f8107de1ecc68787f311ea220c73084e91a35005604b80030002007c52c802502a221b44ab80510af64124240882916da0e7c6d48daf1ae2006464690bb08123d448f581eb142223ac00a402581d2012a00fc097000601440748001004a03d4020801f10da0114023879b1f51011e07a80e9021a297c41c807b010622cc45781110f523e543f98bf707e227ca022c0011d2a04340cd401f808203a404b80030002041470f8a5f0f36007c8144041804a03d404b800300a203a4000810b008a066c020817500f604445fb805f0972057c82040458002011a012c097000615ec0008c7516ea365401287a1009240a40868a5f1072475c02240498f4215ec63a8b711b16135c0748ec717c20124025c1051c3d01262bd8c7516da35c46d78da912ae21b40a88c8d1aca006401e840903d63e92022c10d01d2387a012c097000601442bd8c7516ea365400080250b9e010608580a501d2297c815897f039a33ec49b88f50f99009604b80030af631d45ba8d950002009452f885f011a425c447402580a2025c08180030af631d45b68d711b5e36a45b7909901d20004815895710da05446468f511aca006401e840903d60f54012830d00b500f60a284ec805b0ee422f8532804b102420383451236481200cc14b207500561a28b0d189d000e0008439005a0094020819d002a02c47d3801901ea02b40018187049e37ac3b0400388720054058801901ea020c0858001005a01040ce8dcf0bf63e9c012885b212e22445f28bef197236fc14b825705ee093c3bb81e7040e21fc232850d007a000c2b384bf0b3500f627f804880071f3c84b885b11222f9465c829b036633ac0c1829717ce40b45f1879b05220fd46a9825500060e9c25c872b0fee070c77c4019800210e4020819d002a3e9c0588019007a01144b68f88808b3e9c0588e3b08ca09d46d54019805a000421c8041004a216c046889317c635c45f78dbf033a00546e78fa7212e00642cd8beb0972296403084c28033216c046889317ca33ac84b8103030632e414b803717d23a5c00085670ac2012c8c18d89003201140e88393117225442f986bf074e0f5c6a3404590b602344498be51972425c01b804b19d6040c4078be7205a000426b87ff103100560008015008a01cc27f806880e70054022803d0216000421c802d008215b4012885b0f36224c5f78dbf0b3612e4034c0f5087201a42d5839480d310e40b491bf0222069a030c9491bde295c4d78d14808b0004016808d00a210e4020819d19f624dc64e87d3110500560288001087200b4020856d004a216c84b889117ca2fbc65c8ebf1b7e166c25c801501ea011200ac103053611ac7a784bd002a3102028c0011b9d010604b905c804b10e400080bd12c6009482e819d1f4e097a012c105004a0102023c0a511b500960168097212e10e4000810512c6424442f856d004a03d44488bef1b7e166c25c8439008b413c1ca403b800239ac40c4037820648f2017c3d7050500b621c8001021a208a010cecf00422c1445b891b07a20f340808310804326d47358c55111a28441c987d5123d006e1d38050802b053426740118eb2189c1fb86be801330fc4f5400180360054000856b00120d046c2400f8bea053c6bc828e801b04c42fd4009801e00341d682a5084e002400a80010ad6006c4ab801100422dbc5b690991b5e39742f380e1051e0b1c0868ec310ce17c412086c702a207c2008c00f001a0eb421387fd00120054000856b0036255c00890990bce03840108b6d1b5e35c414782c71d86219c52b89b30f7a056a007c00d075a109c0048015000215ac00d8957001e00845b78b6d16e242646b38e5d1ae240b4086802d04823b0c0178037130e2884502803b07aa038c25084cd02f100ee185831f11fe37c201bc0b31ae20eb42138015000215ac00d8957001246947358a2114a20e6c4bb8f92805f1ff400a80010ad6006c4ab84bf136a294452b8a1d15761e044f3400f9a62003415283ad084e) (ReplayFast.packedGroup 6 0x135401880390f36009401b80d510b600040c3803f0ab640f201fc0b1049e37ac0148761015900e60018031000a005c26a9097038a456a01bc005002e00dc42d83c6806f00c401b8025000a005c06d879b0162000c26a810512c6020c0bb805700b203dc73a903c806f001400b8003010a242c3cd84d50002425c8ad903317ca2fbc5f48be7136a26c44d984971d5a40b476382330d9e1344106863913da42a402680388063009405880db021600c405180828063001401280db008e425c00b80ed000500960028017000600946948b751b2a00c43cd90288067241c85440318006005c00280251a522dd46ca8b6d1ae236bc6d480310ada217c26a88ef0e5a019c3ab885907521c7456880330c3a255c64689b50c8900ce3c0810b0356057a012c005002e15b4001897d10be135400080250f3640f2018c005212e001400b800309aa23ba012c10b00610016001801709aa00040128839000a043452f8463049612d48cf8b1f1b9e242c042884d10e630bc69180330e4e1d0c3a080370ad6255c00489b10b322db45b88daf1ae24434746828f1ea211242458c230292452a01bc0b101b603940418177022a015c02a80370b0e37cc68d8a18806f02c4055824f02aa09d401b402d9e4602ac08f400b87aa019407180e6800b000401288390006005c26a856d000a163c005890b021a297c45988af163e21343b5802d12ae05448778efb00121f2c3f987f1135e0ce468d83f10b320acc5b68247047636bc72484b6805b00040128839021a297c45988af0ed6002c00b80050b1e000c2b68a8f228231d43a1874116e2362c886902d00be346c10b400b802e00142c780030ada000401288391a62297c4b38a77116622bc2848c7512ae21b40a88cad16da1fcc3f88da91b5e35c419c8c8d081247ac02e8d1a800b00040128839000a00b40868a5f0016036c45988af0ed643bc39287cb0fe61fc40ab8136805b000401288390236153c15d810d0381001601280db00090096001801709aa00040868025121600b412580850f4200fc2b584ef18ca01fc5b881b9036e362c886902d04661d2c2e88c0113da080c4668ac6807f043412580b101b6020c0728041013234cc0c88c2f00aa067c551402d80060094485801709aa00040168d2916de2dc46df8cb9213240b402881030092014c01f806112ae21b402d406194be043444b403f8006242c00b81031a522dbc84c8dbf00a613545b8902d197201246008001010a1e8401f8aa1081a27b41dc90a880bf242c26a8509010a1e8403a402d802e15b400180251216000426a8051020617745b78b6d16e236fc65c909919d635c48168c01005a21b46b2804900a6016c4a58cd90a660ee42d7405b802e000c2ee8b6d1ae22dbc84c8cb9020615b490840538602333c1c98b6680931e5422f921b13d900b606d8a5f225900960008a5f021a00b401287a5068500b6000810d14be00c400b80030ada17745b78b6d213236a46d78d71005a040c00a895710da05447f08ed4802b000452f8014807f07ac084403181b642f2016c001019603ac85e895710da05447688a55080e42ec596891b06d1008622c8a10802f000c00080a709b2014401689ff0192298404b80211142152489a80471f8e242c042855b225e15fc233847b08fa00c400b80370ffa20b4831803f10b6255c445800917ca2fbc5f48be7136235fc756902d0e961124245863b13da0f7c13390a8807f011c0938105019a05dc699805910fa15ba01bc7730569005e00180a7019200b404b8021008e02144858001114227fc24c8671002d00c6064800114c2008489a802d012e15247e3912f08fa128c2ad8003008e242c05389ff09b21d4c42b89b3247e280c0064021805a025c05389ff00a2000c26c8001212e00c4485808522b600845f28bef17d22f9c24b8ead205a3b1c28786cf0c72083460089ed002e27ac0268f8711d200e2018c051020600b40539097012e000453080c913fe000c26c810b205625fc85e885b129234b45f28bef17d22f9c65c909919d6125c6bf8a951d2e40b401b81830062164c3a58c03002e26c401f84490a1e1b3c24f403f80ca01e4041855f0262101467388ed0d8d00c602880c900022984815802d212e040c053885b1a5a2f946758183197200dc5f18d712132000c08590bd12fe25244ff8901120e2fc46f88c4f12ca23643ff8ecf05062234467402d814e000c0008a63019204340168549107244d436e88af0946141c230847b08fa459c50c402d821a03240288003014e13640008103012e00fc018890b010a00cc02081310162255c0168f1b167242644b2402d89b2242c04289571e3a1e84081802d1876460a016c103005a255c042804900a614cc1ef82c080a70f5c0e4404997622ee46758d7f03060ff2020c0e5010634cc3444031821a298c01287a510ee29c2012c10d1a3a2a8c40088b2804338b47c58036802b34c47a98cad104a464a006ca8913d5000e000801501d241740ce800d14b200846e7800301ea13fc0c38d17072e0e546e281cf21e21c8c0c6832913f212ac45d89ce8007000400a800d14b2009400e885b01d24174001808d1f510086000800d14b2009400a801d10b603a482e8003212e47c200ec10d134d0036001800101d2005482e856b004200c46e7801d12ae216c02280f5030e011c3cd80490b32)) (q (ReplayFast.packedGroup 6 0x64005401380161dbc004400b800e21b4004856d000a000c0008013023204340d2800b0ffa20e468e895702a2040c8248753090220a45758b6f16da03141cf825d197236bc6b8829b051e29546a08e5a80270004002800710da00242b68003021a002c0a88e1716da36a46d78d7119f2255c64684070812295c52a81bf0a3207b448d911b14222de4618400b81b60e0a003c0150012001400981190016001c000801f024e39a45b78b75197242646ca801711222254426885710a21e043c78b4f19c22b8c55e8023030e3f243838f15023e102a011c10305360a5c1ff83cb07360e741384017824e1ff484b81872476005c016829f1bcd007e00480150ad6001400981190016001c001800110be007c4a6895300462dbc5b68b751ae2365481488910f061e3c1d48ec3169e33845a387211be2313c6128c3112120c04835910f132200860108d448047276c00a401f8016217c00480150ad6000c00280130232001c00090491a4e2db45ba83dd075236bc6b88d9514ae295481487830a66314c61b911b08060e6c7654019a12e349a00bc127247602240168111053a074c86281588027002c0038009000a000c00084d3010a023400a856b00ce167c81e801316de2db45b88b7510ae214484c8daf1b1644347468d95046a083444a83dd212e20dc3a6837f12063aec0114015800a000408280db12c64242009ca59004d001e0028001000e1f0c05190fc800f00ac09e80010012004c2b580030df2002c269808d0b3e2dc46c580150032001c4a48cfb11b6183403281710dd608d486281b3107a02aa003c01900060024028800b002615ac269859f16e244346c58b6d1b5e2dbc84c8001002e215c4288023000e068c03288da800f000c009800b00a200242b584d30b3e2dbc84c8b6d1b5e2dc46c5910d0032005c42b885100461d2c00f832d000e0c04012c5e71571001e009800300160144004856b09a6167c5b7909916da36bc5b88d8b0032005c42b801f06620cb40468041000e06ec0244023811a134c00f832d065e0db41b3850f046a3e1c0dd8bf9037a157c07783ca803f013c204401780060024009856b09a6167c5b68d71002d006600180090016004c2b584d30b3e2db46b88005005604f400086f910be005c4a48cfb126e183487b86eb18f2220438f8656802f0014015813d0002296400480130ad61be452b89af14fe24dc0c2802319f6183487b8f12802b000c00480510016004c2b584d30b3e2dd46ca8b6f213232e404690970206200c14b888f0086203c64b4013800a003600081d08017002400280030002007c2b680150016004c2698e17010a2dbc5b68b71197242646d48d711b16443406b800d245e040c6c78479002e13c4352816f1541005e081847900062424481801719b2219429940178006240c484803d0032005c52a894d19b2179c666401792062424081920f1846344c0c040138dfa296c3e08f52801b036c06c400b8002001452d80268013084c002c003002e135400280310ad6002c42d8957001a1e6c4858009136a26c44d98051006e27b42cc8b6f16da2dc45ba90991b5e39748868d95051e0e1c44583a900763b0c56c898900fa150c0a482c6801b00e40008025002e000c0188005001601140c380470216028c006878102a6094c79180e708f6140c14e84a3049d003601280130062002c4ab800510b6005c2b5800309aa00040068033006e01344f680090b322dbc5b68b75213236bc72e8d711b2a0a3c7a883871116012c1d48c5300763e0c22c802f0d7d013601980310016255c002885b002e15ac00184d51202241c2cc8b6d16ea36bc72e8d711b2a0a3c30e8f51070e222c1fb83a91f061afa019c00b002e00c42b58003000a13544d9861d1bc631c2006c0310016255c002885b002e15ac00184d50002115c19689b50c3a00246388c6b18de24044838a95205a365420189e7070e0e7c784400b804a00e401880170002049c0828033009a061c005884d0e0e0be47e48efd023e162c09484a30d55002e0128033009a04fc001890b000a1e6c0828127002e00c42b584d5001a015401b89ed0b322dbc5b88b75213244346ca838711160ea401d82fd00162b6202ac0330006242c00b80310ad6135401b8c00801b00cc026813f0006242c002879b002e00c42b584d50002116c19689b513d600240068c47188a25344a98d7f1b2a0ddc44583010752111a026c003121600143cd8039002e00c42b584d5010a2fac63284ef207a0f741d48b7110ae44343a6837e806704140128127007200c400180010066028c035818702d6183c031804d220a0d6412784a50d55013608288bf12be1b9201dc017000600c426a8001007642a41cd91ec8093013c8a540078f5e08d4564807900da0384003404190a2215c41b8ec319b225340278e1a806700140128039002601044288857002e000c018856b09de2dd46ca8b711b162dbc84c808d020a049c26a8beb0e5a1ff45a38ac900661ebc0d9874d015605c407380e307a900ce00b8005000600c42b584ef16e240b404684d50002115c4da807f0066279a020c017078e001201cc031000a000c00b84d5212e027400b8005212e000c018856b09de2dd46ca915b16de426465c802509aa2fac929872d00d6215c4288b4f0026038c5718b91052d00de6f18c468063005c06d80050006) (q (ReplayFast.packedGroup 5 0x5c013800b0ff20064010801b0232008c7418a550022043c25d8025002a384400e4025801a001c009885b0006002400287f90232005c013800100160064010801b0046295474184bb098e27046188c371f5a144c5068a0f16ca14cc1ee8112803b17c43c180150d7e222c5c784a10b7100464d784bb098e12e43fc81191212240c00e8dc116722cfc3c09099176e3654445801107ba053c2a14023821e12ec2638c6918e242646bf8a95051e0074285836300490076484890306d632dc201401b804e0004002800b00060024009800710b600343fc80190042005c08c802316de2db45b88b751b7e42646d78e5d1ae244347468d951d062954147801d0022006c01488eb080610241bb839b0182477a014c9c1186230dc289847900a62d9200dc5f10f061afc31884f31115004648489030022222c1ee83a9189217c42f3801a803b001c006800300462db46d780270002001400580090026216c3fc801900420a3c6b88e8316e2443400b81190cba12744dd814908060e7c00e82d106ed0076484801d19b247741ba40198a9a0062013c0090026001c00690971b09008e004800d0b3d008600180090026001c42d800d0ff20004005818701b6007e7d3803e80231e3c008401d92062424196807100fa18ac00d8bb9152a197420181491ab5006e36386bf02920d7c74e4019830e082c0cc809e802f00140008a5900060024009800710b600343fc810b01461f0c0ae8017097215cc74c803504a9005e00180090026001c42d800d0ff2001481e81170b3e380c5b683dd1ae21b5c3ac8e82802b17c43c18638801b00242b08567000e004c42d800b000601440068015002e425c081889117ca2fbc65c8dbf053646442d08d89098e03e200bc00b0012050c2ad8013000e001400081870052093c6f58016802b0024003801310b6005400140178aa2094a00ac08d1782224a006c009000a15ac006401380160014000801c801700240038005000600042b6886d0016004c08c801512ae252c4a881d1003242745b78b6d16ea35c46ca842920521c843c7853318a630ac61b8cd920d6264422b8020802b0054005800710da00242b68017003e42745b68b751cba35c46ca801b14aa10a4814878f0e3a38747158017000e002c84e8b751b2a10a400f90290f1e1c7456880090ada2db46b88e831b52004c4368ee105aa0534100401f802e004c003800500060024436856d00020744085815102c217bc3638bb91d7e2a546df8c8d0cba0a3c89c9190802f004c0058007000a0024436856d0002005c00ccd9d1b69005e0e8810b02a205842f786c71772397475f8be3191a1d6c44940158012) (ReplayFast.packedGroup 3 0x40018005000e0024005801310b60034007895701b61fe401381870032007a007c00d000e004c42d800b0012001400180010ff2005c01380190042003c0018005000e0024009885b001a000452c8017004e002c3fc80190042006c08c80231d062954008810f0976131c00a88eb0be626e40148b3b167e44347468bb706f218d435f82ff07be201a00ac003000a001c004801310b600340008a59002e009c00587f90032008400d811900463a0c52a8011021e009400e8e8f002900a647585f30806142c2af8b1d06aa2e5431a401d8006001400380090026216c006800114b2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok650785 : (runProg 6 (evenMask 217) (s650785,get4 s650785 0) p650785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  intro h16 h24 h30 h40 h56 h63 h64 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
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
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u127 := (R u63 Z3211 63)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u120 := (R Z3911 u56 56)
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s650785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2332,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z536 u9 9),(R Z3104 u116 116),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R Z1169 u24 24),Z3780,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1784⟩,⟨⟨Z159,(R Z2431 u127 127),Z159,Z159⟩,⟨Z659,Z3326,Z659,Z659⟩,⟨(R u89 Z1320 89),Z3904,(R u89 Z1320 89),(R u89 Z1320 89)⟩,(R Z1920 u97 97)⟩,⟨⟨Z266,Z2637,Z266,Z266⟩,⟨Z896,Z3488,Z896,Z896⟩,Z1441,(R u120 Z2066 120)⟩,⟨⟨Z351,Z2946,Z351,Z351⟩,⟨Z1018,Z3641,Z1018,Z1018⟩,Z1584,Z2223⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2352,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z573,(R (R (R Z3180 u30 30) u54 54) u64 64),Z573,Z573⟩,⟨Z1195,Z3823,Z1195,Z1195⟩,(R Z1817 u97 97)⟩,⟨⟨Z184,Z2472,Z184,Z184⟩,⟨Z704,Z3351,Z704,Z704⟩,Z1366,(R u118 Z1958 118)⟩,⟨⟨Z290,(R u118 (R u113 Z2708 113) 118),Z290,Z290⟩,⟨Z929,Z3517,Z929,Z929⟩,(R u89 Z1479 89),(R u105 Z2102 105)⟩,⟨⟨Z391,Z2988,Z391,Z391⟩,⟨Z1050,Z3670,Z1050,Z1050⟩,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z2243⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2376,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z601,(R u63 Z3224 63),Z601,Z601⟩,⟨Z1238,Z3861,Z1238,Z1238⟩,Z1849⟩,⟨⟨(R u1 Z206 1),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z736,Z3417,Z736,Z736⟩,Z1402,(R Z1999 u40 40)⟩,⟨⟨Z309,(R u120 (R u118 Z2776 118) 120),Z309,Z309⟩,⟨(R Z957 u17 17),Z3543,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1538,(R u105 Z2146 105)⟩,⟨⟨Z477,(R Z3023 u57 57),Z477,Z477⟩,⟨(R Z1091 u81 81),Z3703,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1723,Z2268⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u63 Z2396 63),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z628,(R u120 Z3305 120),Z628,Z628⟩,⟨(R u89 Z1273 89),Z3878,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1881⟩,⟨⟨Z244,(R u49 Z2577 49),Z244,Z244⟩,⟨Z763,Z3443,Z763,Z763⟩,Z1425,Z2023⟩,⟨⟨Z332,(R u120 Z2820 120),Z332,Z332⟩,⟨Z989,Z3587,Z989,Z989⟩,(R u63 Z1557 63),(R u41 Z2183 41)⟩,⟨⟨(R Z508 u73 73),Z3068,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u118 Z1134 118),Z3756,(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z1753,(R u41 Z2294 41)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2339,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z545,(R u63 Z3109 63),Z545,Z545⟩,⟨(R Z1173 u24 24),Z3787,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R Z1791 u33 33)⟩,⟨⟨Z172,Z2435,Z172,Z172⟩,⟨(R Z670 u73 73),Z3331,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u89 Z1324 89),Z3910,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z1929⟩,⟨⟨Z272,Z2644,Z272,Z272⟩,⟨Z900,Z3496,Z900,Z900⟩,Z1445,Z2071⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z2961,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1029,Z3649,Z1029,Z1029⟩,Z1596,Z2231⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2363,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z581,(R u118 Z3189 118),Z581,Z581⟩,⟨Z1199,Z3847,Z1199,Z1199⟩,Z1827⟩,⟨⟨Z188,Z2482,Z188,Z188⟩,⟨Z714,Z3372,Z714,Z714⟩,(R u89 Z1371 89),Z1968⟩,⟨⟨Z296,(R u113 Z2719 113),Z296,Z296⟩,⟨(R Z934 u81 81),Z3525,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u89 Z1486 89),(R u41 Z2118 41)⟩,⟨⟨(R Z401 u80 80),(R Z2994 u121 121),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1058,Z3675,Z1058,Z1058⟩,Z1637,Z2256⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2380,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z611,(R u63 Z3229 63),Z611,Z611⟩,⟨(R u120 Z1242 120),Z3866,(R u120 Z1242 120),(R u120 Z1242 120)⟩,(R Z1865 u116 116)⟩,⟨⟨(R u1 Z213 1),(R u49 Z2526 49),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z740,Z3424,Z740,Z740⟩,Z1406,Z2003⟩,⟨⟨Z316,Z2787,Z316,Z316⟩,⟨Z967,Z3559,Z967,Z967⟩,Z1542,(R u105 Z2150 105)⟩,⟨⟨(R Z482 u9 9),Z3045,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1101,Z3716,Z1101,Z1101⟩,Z1727,Z2272⟩⟩,⟨⟨⟨Z147,Z2400,Z147,Z147⟩,⟨(R Z639 u9 9),Z3309,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u25 Z1290 25),Z3882,(R u25 Z1290 25),(R u25 Z1290 25)⟩,(R Z1893 u33 33)⟩,⟨⟨Z251,(R u49 Z2589 49),Z251,Z251⟩,⟨Z767,Z3449,Z767,Z767⟩,Z1429,Z2027⟩,⟨⟨Z336,(R Z2839 u127 127),Z336,Z336⟩,⟨Z997,Z3595,Z997,Z997⟩,Z1561,Z2195⟩,⟨⟨Z517,Z3076,Z517,Z517⟩,⟨(R u118 Z1140 118),Z3761,(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R Z1761 u97 97),(R u105 Z2307 105)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2343,Z35,Z35⟩,⟨Z557,(R Z3130 u57 57),Z557,Z557⟩,⟨Z1185,Z3793,Z1185,Z1185⟩,Z1799⟩,⟨⟨Z176,(R (R (R Z2459 u16 16) u40 40) u64 64),Z176,Z176⟩,⟨(R (R Z692 u16 16) u30 30),Z3337,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u25 Z1343 25),(R (R Z1945 u40 40) u54 54)⟩,⟨⟨Z281,Z2681,Z281,Z281⟩,⟨(R Z907 u17 17),Z3505,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u25 Z1459 25),(R u120 Z2075 120)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z2969 u57 57),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R Z1038 u116 116),Z3654,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R Z1604 u127 127),Z2235⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2367,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z588 u16 16),(R u118 Z3199 118),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1230,Z3852,Z1230,Z1230⟩,(R Z1839 u40 40)⟩,⟨⟨Z192,(R Z2486 u80 80),Z192,Z192⟩,⟨(R Z718 u80 80),Z3392,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u89 Z1381 89),Z1977⟩,⟨⟨Z300,(R u120 (R u118 Z2762 118) 120),Z300,Z300⟩,⟨Z943,Z3531,Z943,Z943⟩,Z1497,(R u41 Z2122 41)⟩,⟨⟨(R Z405 u80 80),(R u63 Z3004 63),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1070,Z3682,Z1070,Z1070⟩,Z1650,Z2260⟩⟩,⟨⟨⟨Z113,(R u63 Z2385 63),Z113,Z113⟩,⟨Z615,(R (R u63 Z3233 63) u64 64),Z615,Z615⟩,⟨(R u120 Z1246 120),Z3870,(R u120 Z1246 120),(R u120 Z1246 120)⟩,(R Z1869 u116 116)⟩,⟨⟨(R u65 Z226 65),(R Z2548 u54 54),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z745 u16 16),Z3430,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1410,Z2014⟩,⟨⟨Z320,(R u63 Z2804 63),Z320,Z320⟩,⟨Z972,Z3566,Z972,Z972⟩,Z1548,Z2169⟩,⟨⟨Z497,Z3052,Z497,Z497⟩,⟨(R (R (R Z1119 u24 24) u30 30) u54 54),Z3726,(R (R (R Z1119 u24 24) u30 30) u54 54),(R (R (R Z1119 u24 24) u30 30) u54 54)⟩,Z1731,(R u41 Z2277 41)⟩⟩,⟨⟨⟨Z151,Z2410,Z151,Z151⟩,⟨(R Z644 u9 9),Z3318,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u25 Z1297 25),Z3886,(R u25 Z1297 25),(R u25 Z1297 25)⟩,Z1900⟩,⟨⟨Z258,(R u113 Z2612 113),Z258,Z258⟩,⟨(R Z771 u80 80),Z3455,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1433,Z2058⟩,⟨⟨Z343,(R u120 Z2874 120),Z343,Z343⟩,⟨Z1004,Z3616,Z1004,Z1004⟩,(R u63 Z1568 63),(R u105 Z2200 105)⟩,⟨⟨Z521,Z3088,Z521,Z521⟩,⟨Z1160,Z3765,Z1160,Z1160⟩,Z1770,(R u105 Z2314 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2347,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z565,(R (R Z3157 u121 121) u127 127),Z565,Z565⟩,⟨Z1191,Z3806,Z1191,Z1191⟩,Z1810⟩,⟨⟨Z180,Z2463,Z180,Z180⟩,⟨(R Z696 u30 30),Z3341,(R Z696 u30 30),(R Z696 u30 30)⟩,(R u25 Z1353 25),(R Z1949 u54 54)⟩,⟨⟨Z286,(R u49 Z2698 49),Z286,Z286⟩,⟨Z922,Z3510,Z922,Z922⟩,(R u25 Z1466 25),(R u41 Z2086 41)⟩,⟨⟨Z383,Z2984,Z383,Z383⟩,⟨Z1042,Z3661,Z1042,Z1042⟩,(R (R (R Z1628 u24 24) u30 30) u64 64),Z2239⟩⟩,⟨⟨⟨Z87,Z2371,Z87,Z87⟩,⟨Z594,Z3203,Z594,Z594⟩,⟨(R u120 Z1234 120),Z3857,(R u120 Z1234 120),(R u120 Z1234 120)⟩,(R Z1843 u40 40)⟩,⟨⟨(R u1 Z199 1),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z722,Z3397,Z722,Z722⟩,Z1394,Z1993⟩,⟨⟨Z305,(R u120 (R u118 Z2772 118) 120),Z305,Z305⟩,⟨Z953,Z3538,Z953,Z953⟩,Z1534,(R u41 Z2127 41)⟩,⟨⟨Z472,(R u63 Z3016 63),Z472,Z472⟩,⟨Z1082,Z3688,Z1082,Z1082⟩,(R Z1656 u80 80),Z2264⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2389,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z620,(R u120 Z3301 120),Z620,Z620⟩,⟨(R u25 Z1257 25),Z3874,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1874⟩,⟨⟨(R u65 Z233 65),(R u113 Z2556 113),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z749 u16 16),Z3436,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1414,Z2019⟩,⟨⟨Z328,(R Z2810 u56 56),Z328,Z328⟩,⟨(R Z984 u81 81),Z3579,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1552,(R u41 Z2173 41)⟩,⟨⟨Z501,Z3060,Z501,Z501⟩,⟨Z1127,Z3745,Z1127,Z1127⟩,Z1749,(R u41 Z2287 41)⟩⟩,⟨⟨⟨Z155,Z2417,Z155,Z155⟩,⟨Z652,Z3322,Z652,Z652⟩,⟨(R u89 Z1316 89),Z3898,(R u89 Z1316 89),(R u89 Z1316 89)⟩,Z1911⟩,⟨⟨Z262,(R u113 Z2616 113),Z262,Z262⟩,⟨(R Z775 u80 80),Z3463,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1437,(R u120 Z2062 120)⟩,⟨⟨Z347,(R u120 (R u118 Z2881 118) 120),Z347,Z347⟩,⟨(R Z1012 u24 24),Z3620,(R Z1012 u24 24),(R Z1012 u24 24)⟩,(R u63 Z1572 63),(R u105 Z2210 105)⟩,⟨⟨Z531,(R Z3100 u116 116),Z531,Z531⟩,⟨Z1165,Z3773,Z1165,Z1165⟩,Z1774,(R u105 Z2321 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2333,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z538 u9 9),Z3105,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R Z1170 u24 24),Z3782,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1785⟩,⟨⟨Z160,(R Z2432 u127 127),Z160,Z160⟩,⟨Z660,Z3327,Z660,Z660⟩,⟨(R u89 Z1321 89),Z3907,(R u89 Z1321 89),(R u89 Z1321 89)⟩,(R Z1922 u97 97)⟩,⟨⟨Z267,Z2638,Z267,Z267⟩,⟨Z897,Z3491,Z897,Z897⟩,Z1442,Z2067⟩,⟨⟨Z352,Z2957,Z352,Z352⟩,⟨Z1020,Z3644,Z1020,Z1020⟩,Z1585,Z2228⟩⟩,⟨⟨⟨Z61,Z2357,Z61,Z61⟩,⟨Z574,(R (R Z3181 u30 30) u64 64),Z574,Z574⟩,⟨Z1196,Z3830,Z1196,Z1196⟩,Z1818⟩,⟨⟨Z185,Z2473,Z185,Z185⟩,⟨Z705,Z3361,Z705,Z705⟩,(R u89 Z1368 89),(R u118 Z1960 118)⟩,⟨⟨Z291,(R u118 (R u113 Z2712 113) 118),Z291,Z291⟩,⟨(R Z931 u81 81),Z3521,(R Z931 u81 81),(R Z931 u81 81)⟩,(R u89 Z1480 89),(R u105 Z2106 105)⟩,⟨⟨Z392,Z2990,Z392,Z392⟩,⟨Z1051,Z3671,Z1051,Z1051⟩,Z1633,Z2247⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2377,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z605,(R u63 Z3225 63),Z605,Z605⟩,⟨Z1239,Z3862,Z1239,Z1239⟩,Z1853⟩,⟨⟨(R u1 Z207 1),Z2522,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z737,Z3418,Z737,Z737⟩,Z1403,(R Z2000 u40 40)⟩,⟨⟨Z310,(R u118 Z2778 118),Z310,Z310⟩,⟨(R Z958 u17 17),Z3553,(R Z958 u17 17),(R Z958 u17 17)⟩,Z1539,(R u105 Z2147 105)⟩,⟨⟨Z478,Z3033,Z478,Z478⟩,⟨(R Z1093 u81 81),Z3704,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1724,Z2269⟩⟩,⟨⟨⟨Z139,Z2397,Z139,Z139⟩,⟨Z633,Z3306,Z633,Z633⟩,⟨(R u89 Z1277 89),Z3879,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1885⟩,⟨⟨Z247,(R u49 Z2578 49),Z247,Z247⟩,⟨Z764,Z3445,Z764,Z764⟩,Z1426,Z2024⟩,⟨⟨Z333,(R u120 Z2823 120),Z333,Z333⟩,⟨Z991,Z3589,Z991,Z991⟩,Z1558,(R u41 Z2184 41)⟩,⟨⟨(R Z509 u73 73),(R Z3073 u64 64),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u118 Z1137 118),Z3758,(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z1754,(R u41 Z2295 41)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2340,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z546,(R u63 Z3119 63),Z546,Z546⟩,⟨Z1177,Z3789,Z1177,Z1177⟩,Z1796⟩,⟨⟨Z173,(R (R Z2456 u40 40) u64 64),Z173,Z173⟩,⟨Z671,Z3332,Z671,Z671⟩,⟨Z1340,Z3914,Z1340,Z1340⟩,Z1931⟩,⟨⟨Z275,Z2648,Z275,Z275⟩,⟨Z901,Z3500,Z901,Z901⟩,Z1446,(R u120 Z2072 120)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z2963,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1032,Z3651,Z1032,Z1032⟩,(R Z1601 u127 127),Z2232⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2364,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z585,(R u118 Z3192 118),Z585,Z585⟩,⟨Z1200,Z3848,Z1200,Z1200⟩,Z1828⟩,⟨⟨Z189,(R Z2483 u80 80),Z189,Z189⟩,⟨Z715,Z3375,Z715,Z715⟩,(R u89 Z1378 89),(R u118 Z1969 118)⟩,⟨⟨Z297,(R u113 Z2720 113),Z297,Z297⟩,⟨Z936,Z3527,Z936,Z936⟩,(R u89 Z1490 89),(R u41 Z2119 41)⟩,⟨⟨Z402,(R Z2996 u121 121),Z402,Z402⟩,⟨(R Z1063 u17 17),Z3677,(R Z1063 u17 17),(R Z1063 u17 17)⟩,Z1639,Z2257⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2381,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z612 u80 80),(R u63 Z3230 63),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u120 Z1243 120),Z3867,(R u120 Z1243 120),(R u120 Z1243 120)⟩,Z1866⟩,⟨⟨Z218,(R u49 Z2530 49),Z218,Z218⟩,⟨Z741,Z3425,Z741,Z741⟩,Z1407,Z2006⟩,⟨⟨Z317,(R u63 Z2801 63),Z317,Z317⟩,⟨Z968,Z3560,Z968,Z968⟩,Z1543,(R u105 Z2151 105)⟩,⟨⟨(R Z483 u9 9),(R (R Z3046 u121 121) u127 127),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R (R Z1116 u24 24) u30 30),Z3719,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,Z1728,Z2273⟩⟩,⟨⟨⟨Z148,(R u63 Z2401 63),Z148,Z148⟩,⟨(R Z640 u9 9),(R u120 Z3310 120),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u25 Z1291 25),Z3883,(R u25 Z1291 25),(R u25 Z1291 25)⟩,(R Z1896 u33 33)⟩,⟨⟨Z255,(R u49 Z2590 49),Z255,Z255⟩,⟨Z768,Z3451,Z768,Z768⟩,Z1430,Z2028⟩,⟨⟨Z340,(R u120 (R u118 Z2868 118) 120),Z340,Z340⟩,⟨Z998,Z3613,Z998,Z998⟩,(R u63 Z1562 63),(R u105 Z2197 105)⟩,⟨⟨Z518,(R Z3077 u64 64),Z518,Z518⟩,⟨(R u118 Z1141 118),Z3762,(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R Z1762 u97 97),(R u105 Z2308 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2344,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z561 u73 73),Z3141,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1186,Z3794,Z1186,Z1186⟩,Z1800⟩,⟨⟨Z177,(R (R (R Z2460 u16 16) u40 40) u64 64),Z177,Z177⟩,⟨(R Z693 u16 16),Z3338,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u25 Z1344 25),(R Z1946 u40 40)⟩,⟨⟨Z282,(R u49 Z2692 49),Z282,Z282⟩,⟨(R Z908 u17 17),Z3506,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u25 Z1460 25),(R u120 Z2076 120)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z2970 u57 57),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R Z1039 u116 116),Z3656,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R Z1605 u127 127),Z2236⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2368,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z590 u16 16),Z3200,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u120 Z1231 120),Z3853,(R u120 Z1231 120),(R u120 Z1231 120)⟩,(R Z1840 u40 40)⟩,⟨⟨Z193,(R Z2487 u80 80),Z193,Z193⟩,⟨(R Z719 u80 80),Z3393,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u89 Z1382 89),Z1989⟩,⟨⟨Z302,(R u120 (R u118 Z2763 118) 120),Z302,Z302⟩,⟨Z944,Z3533,Z944,Z944⟩,Z1528,(R u41 Z2124 41)⟩,⟨⟨Z459,(R u63 Z3005 63),Z459,Z459⟩,⟨Z1071,Z3683,Z1071,Z1071⟩,(R Z1653 u80 80),Z2261⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2386,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z616 u80 80),(R (R u63 Z3234 63) u64 64),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u120 Z1247 120),Z3871,(R u120 Z1247 120),(R u120 Z1247 120)⟩,(R Z1870 u116 116)⟩,⟨⟨(R u65 Z227 65),(R u118 (R u113 Z2553 113) 118),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z746 u16 16),Z3432,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1411,Z2015⟩,⟨⟨Z321,(R u63 Z2805 63),Z321,Z321⟩,⟨Z980,Z3568,Z980,Z980⟩,Z1549,Z2170⟩,⟨⟨Z498,Z3054,Z498,Z498⟩,⟨(R (R Z1120 u30 30) u54 54),Z3729,(R (R Z1120 u30 30) u54 54),(R (R Z1120 u30 30) u54 54)⟩,(R Z1734 u33 33),(R u41 Z2281 41)⟩⟩,⟨⟨⟨Z152,Z2412,Z152,Z152⟩,⟨Z646,Z3319,Z646,Z646⟩,⟨(R u25 Z1298 25),Z3893,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z1901⟩,⟨⟨Z259,(R u113 Z2613 113),Z259,Z259⟩,⟨(R Z772 u80 80),Z3456,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1434,(R u120 Z2059 120)⟩,⟨⟨Z344,(R u120 Z2875 120),Z344,Z344⟩,⟨Z1005,Z3617,Z1005,Z1005⟩,(R u63 Z1569 63),(R u105 Z2207 105)⟩,⟨⟨Z522,Z3094,Z522,Z522⟩,⟨Z1161,Z3767,Z1161,Z1161⟩,Z1771,(R u105 Z2315 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2348,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z567,Z3158,Z567,Z567⟩,⟨Z1192,Z3809,Z1192,Z1192⟩,Z1811⟩,⟨⟨Z181,Z2464,Z181,Z181⟩,⟨(R (R Z697 u16 16) u30 30),Z3345,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,(R u25 Z1355 25),(R (R Z1950 u40 40) u54 54)⟩,⟨⟨Z287,(R u49 Z2699 49),Z287,Z287⟩,⟨Z923,Z3512,Z923,Z923⟩,(R Z1471 u30 30),(R u41 Z2090 41)⟩,⟨⟨Z385,Z2985,Z385,Z385⟩,⟨Z1044,Z3665,Z1044,Z1044⟩,(R (R (R Z1629 u16 16) u30 30) u64 64),Z2240⟩⟩,⟨⟨⟨Z88,Z2373,Z88,Z88⟩,⟨Z595,(R u118 Z3204 118),Z595,Z595⟩,⟨Z1235,Z3858,Z1235,Z1235⟩,(R Z1844 u40 40)⟩,⟨⟨(R u1 Z200 1),(R u113 Z2506 113),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z723 u80 80),Z3399,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1399,Z1995⟩,⟨⟨Z306,(R u120 (R u118 Z2773 118) 120),Z306,Z306⟩,⟨Z954,Z3539,Z954,Z954⟩,Z1535,Z2143⟩,⟨⟨Z474,(R u63 Z3017 63),Z474,Z474⟩,⟨Z1083,Z3697,Z1083,Z1083⟩,(R Z1657 u80 80),Z2265⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u63 Z2390 63),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z621,Z3302,Z621,Z621⟩,⟨(R u25 Z1261 25),Z3875,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z1875⟩,⟨⟨(R u65 Z237 65),(R u113 Z2557 113),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z750,Z3437,Z750,Z750⟩,Z1416,Z2020⟩,⟨⟨Z329,(R u120 Z2816 120),Z329,Z329⟩,⟨(R Z985 u81 81),Z3581,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1553,(R u41 Z2174 41)⟩,⟨⟨Z502,Z3062,Z502,Z502⟩,⟨(R u118 Z1128 118),Z3746,(R u118 Z1128 118),(R u118 Z1128 118)⟩,Z1750,(R u41 Z2288 41)⟩⟩,⟨⟨⟨Z156,Z2423,Z156,Z156⟩,⟨Z653,Z3323,Z653,Z653⟩,⟨(R u89 Z1317 89),Z3901,(R u89 Z1317 89),(R u89 Z1317 89)⟩,Z1912⟩,⟨⟨Z263,(R u113 Z2617 113),Z263,Z263⟩,⟨Z883,Z3464,Z883,Z883⟩,Z1438,Z2063⟩,⟨⟨Z348,(R u120 (R u118 Z2882 118) 120),Z348,Z348⟩,⟨Z1013,Z3632,Z1013,Z1013⟩,(R u63 Z1573 63),(R u105 Z2211 105)⟩,⟨⟨Z532,Z3101,Z532,Z532⟩,⟨Z1166,Z3774,Z1166,Z1166⟩,Z1775,Z2326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2337,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z543,(R u63 Z3107 63),Z543,Z543⟩,⟨(R Z1171 u24 24),Z3783,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R Z1786 u33 33)⟩,⟨⟨Z161,(R Z2433 u127 127),Z161,Z161⟩,⟨(R Z666 u73 73),Z3328,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u89 Z1322 89),Z3908,(R u89 Z1322 89),(R u89 Z1322 89)⟩,(R Z1923 u97 97)⟩,⟨⟨Z268,Z2642,Z268,Z268⟩,⟨Z898,Z3493,Z898,Z898⟩,Z1443,(R u120 Z2068 120)⟩,⟨⟨Z353,Z2958,Z353,Z353⟩,⟨Z1023,Z3645,Z1023,Z1023⟩,Z1587,Z2229⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2358,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z579,(R (R (R Z3182 u30 30) u54 54) u64 64),Z579,Z579⟩,⟨Z1197,Z3842,Z1197,Z1197⟩,Z1822⟩,⟨⟨Z186,Z2475,Z186,Z186⟩,⟨Z706,Z3363,Z706,Z706⟩,(R u89 Z1369 89),(R u118 Z1966 118)⟩,⟨⟨Z293,(R u118 (R u113 Z2713 113) 118),Z293,Z293⟩,⟨(R Z932 u81 81),Z3522,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u89 Z1484 89),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z398,Z2991,Z398,Z398⟩,⟨Z1052,Z3672,Z1052,Z1052⟩,Z1634,Z2254⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2378,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z606,(R u63 Z3226 63),Z606,Z606⟩,⟨(R u120 Z1240 120),Z3863,(R u120 Z1240 120),(R u120 Z1240 120)⟩,Z1859⟩,⟨⟨(R u1 Z211 1),(R u49 Z2524 49),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z738,Z3420,Z738,Z738⟩,Z1404,(R Z2001 u40 40)⟩,⟨⟨Z314,(R u118 Z2780 118),Z314,Z314⟩,⟨(R Z960 u17 17),Z3555,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1540,(R u105 Z2148 105)⟩,⟨⟨(R Z480 u9 9),Z3034,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R Z1094 u81 81),Z3706,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1725,Z2270⟩⟩,⟨⟨⟨Z141,(R u63 Z2398 63),Z141,Z141⟩,⟨Z634,(R u120 Z3307 120),Z634,Z634⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3880,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1886⟩,⟨⟨Z249,(R u49 Z2579 49),Z249,Z249⟩,⟨Z765,Z3446,Z765,Z765⟩,Z1427,Z2025⟩,⟨⟨Z334,Z2829,Z334,Z334⟩,⟨Z992,Z3591,Z992,Z992⟩,Z1559,(R u41 Z2185 41)⟩,⟨⟨(R Z510 u73 73),(R Z3074 u64 64),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1138,Z3759,Z1138,Z1138⟩,Z1756,Z2300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2341,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z547,(R u63 Z3120 63),Z547,Z547⟩,⟨Z1183,Z3791,Z1183,Z1183⟩,Z1797⟩,⟨⟨Z174,(R (R Z2457 u16 16) u40 40),Z174,Z174⟩,⟨Z676,Z3333,Z676,Z676⟩,⟨Z1341,Z3915,Z1341,Z1341⟩,Z1933⟩,⟨⟨Z276,(R Z2650 u56 56),Z276,Z276⟩,⟨Z902,Z3501,Z902,Z902⟩,Z1447,(R u120 Z2073 120)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z2964,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1036,Z3652,Z1036,Z1036⟩,(R Z1602 u127 127),Z2233⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2365,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z586 u16 16),(R u118 Z3193 118),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1228,Z3849,Z1228,Z1228⟩,Z1833⟩,⟨⟨Z190,(R Z2484 u80 80),Z190,Z190⟩,⟨Z716,Z3384,Z716,Z716⟩,(R u89 Z1379 89),(R u118 Z1970 118)⟩,⟨⟨Z298,(R u113 Z2725 113),Z298,Z298⟩,⟨Z941,Z3528,Z941,Z941⟩,(R u89 Z1491 89),(R u41 Z2120 41)⟩,⟨⟨(R Z403 u80 80),(R Z2997 u121 121),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1067 u17 17),Z3679,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1643,Z2258⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2382,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z613 u80 80),(R u63 Z3231 63),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1244,Z3868,Z1244,Z1244⟩,(R Z1867 u116 116)⟩,⟨⟨(R u65 Z221 65),(R u49 Z2531 49),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z742,Z3427,Z742,Z742⟩,Z1408,Z2010⟩,⟨⟨Z318,(R u63 Z2802 63),Z318,Z318⟩,⟨Z969,Z3561,Z969,Z969⟩,Z1545,(R u105 Z2152 105)⟩,⟨⟨(R Z484 u9 9),(R (R Z3048 u121 121) u127 127),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R (R (R Z1117 u24 24) u30 30) u54 54),Z3721,(R (R (R Z1117 u24 24) u30 30) u54 54),(R (R (R Z1117 u24 24) u30 30) u54 54)⟩,Z1729,Z2275⟩⟩,⟨⟨⟨Z149,(R u63 Z2402 63),Z149,Z149⟩,⟨(R Z641 u9 9),(R Z3313 u127 127),(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u25 Z1292 25),Z3884,(R u25 Z1292 25),(R u25 Z1292 25)⟩,(R Z1897 u33 33)⟩,⟨⟨Z256,(R u49 Z2591 49),Z256,Z256⟩,⟨Z769,Z3452,Z769,Z769⟩,Z1431,Z2029⟩,⟨⟨Z341,(R u120 (R u118 Z2869 118) 120),Z341,Z341⟩,⟨Z999,Z3614,Z999,Z999⟩,(R u63 Z1563 63),(R u105 Z2198 105)⟩,⟨⟨Z519,(R Z3078 u64 64),Z519,Z519⟩,⟨Z1142,Z3763,Z1142,Z1142⟩,(R Z1763 u97 97),(R u105 Z2309 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2345,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z562 u73 73),(R (R Z3152 u121 121) u127 127),(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1187,Z3801,Z1187,Z1187⟩,Z1801⟩,⟨⟨Z178,(R (R (R Z2461 u16 16) u40 40) u64 64),Z178,Z178⟩,⟨(R (R Z694 u16 16) u30 30),Z3339,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u25 Z1345 25),(R (R Z1947 u40 40) u54 54)⟩,⟨⟨Z284,(R u49 Z2693 49),Z284,Z284⟩,⟨Z920,Z3508,Z920,Z920⟩,(R u25 Z1464 25),Z2078⟩,⟨⟨Z380,(R Z2971 u57 57),Z380,Z380⟩,⟨(R Z1040 u116 116),Z3658,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1606,Z2237⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2369,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z591 u16 16),(R u118 Z3201 118),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1232,Z3854,Z1232,Z1232⟩,(R Z1841 u40 40)⟩,⟨⟨Z194,(R u49 Z2490 49),Z194,Z194⟩,⟨(R Z720 u80 80),Z3394,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u89 Z1383 89),Z1990⟩,⟨⟨Z303,(R u120 (R u118 Z2764 118) 120),Z303,Z303⟩,⟨Z945,Z3534,Z945,Z945⟩,Z1529,(R u41 Z2125 41)⟩,⟨⟨Z470,(R u63 Z3006 63),Z470,Z470⟩,⟨Z1072,Z3684,Z1072,Z1072⟩,Z1654,Z2262⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2387,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z617 u80 80),(R (R u63 Z3235 63) u64 64),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1248,Z3872,Z1248,Z1248⟩,Z1871⟩,⟨⟨(R u65 Z231 65),(R u118 (R u113 Z2554 113) 118),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z747 u16 16),Z3433,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1412,Z2016⟩,⟨⟨Z322,Z2806,Z322,Z322⟩,⟨Z981,Z3575,Z981,Z981⟩,Z1550,(R u41 Z2171 41)⟩,⟨⟨Z499,Z3055,Z499,Z499⟩,⟨(R (R (R Z1121 u24 24) u30 30) u54 54),Z3735,(R (R (R Z1121 u24 24) u30 30) u54 54),(R (R (R Z1121 u24 24) u30 30) u54 54)⟩,(R Z1736 u33 33),(R u41 Z2282 41)⟩⟩,⟨⟨⟨Z153,Z2413,Z153,Z153⟩,⟨Z647,Z3320,Z647,Z647⟩,⟨(R Z1314 u30 30),Z3896,(R Z1314 u30 30),(R Z1314 u30 30)⟩,Z1906⟩,⟨⟨Z260,(R u113 Z2614 113),Z260,Z260⟩,⟨(R Z773 u80 80),Z3458,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1435,Z2060⟩,⟨⟨Z345,(R u120 Z2876 120),Z345,Z345⟩,⟨(R Z1010 u24 24),Z3618,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1570,(R u105 Z2208 105)⟩,⟨⟨Z529,Z3097,Z529,Z529⟩,⟨Z1162,Z3769,Z1162,Z1162⟩,Z1772,(R u105 Z2319 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2349,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z568,Z3164,Z568,Z568⟩,⟨Z1193,Z3820,Z1193,Z1193⟩,(R Z1813 u97 97)⟩,⟨⟨Z182,Z2466,Z182,Z182⟩,⟨Z702,Z3347,Z702,Z702⟩,(R u25 Z1356 25),(R u118 Z1956 118)⟩,⟨⟨Z288,(R u49 Z2700 49),Z288,Z288⟩,⟨Z924,Z3514,Z924,Z924⟩,(R u89 Z1474 89),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z386,Z2986,Z386,Z386⟩,⟨Z1045,Z3666,Z1045,Z1045⟩,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z2241⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2374,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z599,Z3207,Z599,Z599⟩,⟨(R u120 Z1236 120),Z3859,(R u120 Z1236 120),(R u120 Z1236 120)⟩,Z1846⟩,⟨⟨(R u1 Z201 1),(R u113 Z2507 113),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z724,Z3412,Z724,Z724⟩,Z1400,Z1997⟩,⟨⟨Z307,(R u120 (R u118 Z2774 118) 120),Z307,Z307⟩,⟨Z955,Z3540,Z955,Z955⟩,Z1536,(R u105 Z2144 105)⟩,⟨⟨Z475,(R u63 Z3018 63),Z475,Z475⟩,⟨Z1084,Z3699,Z1084,Z1084⟩,(R Z1658 u80 80),Z2266⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2391,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z622,Z3303,Z622,Z622⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3876,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1879⟩,⟨⟨(R u65 Z238 65),(R u113 Z2558 113),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z761,Z3439,Z761,Z761⟩,Z1417,Z2021⟩,⟨⟨Z330,(R u120 Z2817 120),Z330,Z330⟩,⟨(R Z986 u81 81),Z3582,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1555,(R u41 Z2181 41)⟩,⟨⟨Z503,Z3066,Z503,Z503⟩,⟨(R u118 Z1130 118),Z3749,(R u118 Z1130 118),(R u118 Z1130 118)⟩,Z1751,(R u41 Z2289 41)⟩⟩,⟨⟨⟨Z157,Z2426,Z157,Z157⟩,⟨Z654,Z3324,Z654,Z654⟩,⟨(R u89 Z1318 89),Z3902,(R u89 Z1318 89),(R u89 Z1318 89)⟩,Z1913⟩,⟨⟨Z264,(R Z2626 u116 116),Z264,Z264⟩,⟨Z894,Z3465,Z894,Z894⟩,Z1439,(R u120 Z2064 120)⟩,⟨⟨Z349,(R u120 Z2886 120),Z349,Z349⟩,⟨(R Z1014 u24 24),Z3637,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1581,(R u105 Z2212 105)⟩,⟨⟨(R Z533 u9 9),(R Z3102 u116 116),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1167,Z3776,Z1167,Z1167⟩,Z1782,Z2329⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2338,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z544,(R u63 Z3108 63),Z544,Z544⟩,⟨(R Z1172 u24 24),Z3784,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z1789 u33 33)⟩,⟨⟨Z165,(R Z2434 u127 127),Z165,Z165⟩,⟨(R Z669 u73 73),Z3330,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u89 Z1323 89),Z3909,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1924⟩,⟨⟨Z269,Z2643,Z269,Z269⟩,⟨Z899,Z3495,Z899,Z899⟩,Z1444,(R u120 Z2070 120)⟩,⟨⟨Z354,Z2959,Z354,Z354⟩,⟨Z1027,Z3647,Z1027,Z1027⟩,Z1593,Z2230⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2359,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z580,(R (R (R Z3184 u30 30) u54 54) u64 64),Z580,Z580⟩,⟨Z1198,Z3845,Z1198,Z1198⟩,Z1826⟩,⟨⟨Z187,Z2478,Z187,Z187⟩,⟨Z707,Z3370,Z707,Z707⟩,(R u89 Z1370 89),(R u118 Z1967 118)⟩,⟨⟨Z295,(R u118 (R u113 Z2714 113) 118),Z295,Z295⟩,⟨(R Z933 u81 81),Z3524,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u89 Z1485 89),Z2117⟩,⟨⟨(R Z400 u80 80),(R Z2993 u121 121),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1056,Z3674,Z1056,Z1056⟩,Z1636,Z2255⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2379,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z607,(R u63 Z3227 63),Z607,Z607⟩,⟨Z1241,Z3864,Z1241,Z1241⟩,Z1862⟩,⟨⟨(R u1 Z212 1),(R u49 Z2525 49),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z739,Z3422,Z739,Z739⟩,Z1405,(R Z2002 u40 40)⟩,⟨⟨Z315,(R u118 Z2785 118),Z315,Z315⟩,⟨(R Z962 u17 17),Z3557,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1541,(R u105 Z2149 105)⟩,⟨⟨(R Z481 u9 9),Z3035,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1095,Z3708,Z1095,Z1095⟩,Z1726,Z2271⟩⟩,⟨⟨⟨Z146,(R u63 Z2399 63),Z146,Z146⟩,⟨Z638,(R u120 Z3308 120),Z638,Z638⟩,⟨Z1288,Z3881,Z1288,Z1288⟩,Z1891⟩,⟨⟨Z250,(R u49 Z2586 49),Z250,Z250⟩,⟨Z766,Z3447,Z766,Z766⟩,Z1428,Z2026⟩,⟨⟨Z335,Z2832,Z335,Z335⟩,⟨Z993,Z3594,Z993,Z993⟩,(R u63 Z1560 63),(R u41 Z2186 41)⟩,⟨⟨Z512,(R Z3075 u64 64),Z512,Z512⟩,⟨(R u118 Z1139 118),Z3760,(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R Z1759 u97 97),(R u105 Z2303 105)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2342,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z548,(R u63 Z3121 63),Z548,Z548⟩,⟨Z1184,Z3792,Z1184,Z1184⟩,Z1798⟩,⟨⟨Z175,(R (R Z2458 u16 16) u64 64),Z175,Z175⟩,⟨Z678,Z3335,Z678,Z678⟩,(R u25 Z1342 25),Z1942⟩,⟨⟨Z277,(R Z2651 u56 56),Z277,Z277⟩,⟨Z903,Z3503,Z903,Z903⟩,(R u25 Z1458 25),Z2074⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z2965,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R Z1037 u116 116),Z3653,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R Z1603 u127 127),Z2234⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2366,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z587 u16 16),(R u118 Z3195 118),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1229,Z3850,Z1229,Z1229⟩,Z1834⟩,⟨⟨Z191,(R Z2485 u80 80),Z191,Z191⟩,⟨Z717,Z3385,Z717,Z717⟩,(R u89 Z1380 89),Z1972⟩,⟨⟨Z299,(R u113 Z2726 113),Z299,Z299⟩,⟨Z942,Z3530,Z942,Z942⟩,(R u89 Z1492 89),(R u41 Z2121 41)⟩,⟨⟨(R Z404 u80 80),Z2999,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1068 u17 17),Z3680,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1645,Z2259⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2384,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z614 u80 80),(R (R u63 Z3232 63) u64 64),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u120 Z1245 120),Z3869,(R u120 Z1245 120),(R u120 Z1245 120)⟩,(R Z1868 u116 116)⟩,⟨⟨(R u65 Z225 65),(R u49 Z2532 49),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z744,Z3428,Z744,Z744⟩,Z1409,Z2013⟩,⟨⟨Z319,Z2803,Z319,Z319⟩,⟨Z971,Z3564,Z971,Z971⟩,Z1546,(R u105 Z2153 105)⟩,⟨⟨Z496,(R (R Z3051 u121 121) u127 127),Z496,Z496⟩,⟨(R (R Z1118 u24 24) u54 54),Z3724,(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,Z1730,Z2276⟩⟩,⟨⟨⟨Z150,Z2404,Z150,Z150⟩,⟨(R Z643 u9 9),Z3317,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u25 Z1296 25),Z3885,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1899⟩,⟨⟨Z257,Z2600,Z257,Z257⟩,⟨Z770,Z3454,Z770,Z770⟩,Z1432,Z2057⟩,⟨⟨Z342,(R u120 (R u118 Z2870 118) 120),Z342,Z342⟩,⟨Z1003,Z3615,Z1003,Z1003⟩,Z1567,(R u105 Z2199 105)⟩,⟨⟨Z520,Z3082,Z520,Z520⟩,⟨Z1148,Z3764,Z1148,Z1148⟩,Z1765,(R u105 Z2313 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2346,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z564 u73 73),(R (R Z3153 u121 121) u127 127),(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1188,Z3803,Z1188,Z1188⟩,Z1808⟩,⟨⟨Z179,Z2462,Z179,Z179⟩,⟨(R (R Z695 u16 16) u30 30),Z3340,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u25 Z1352 25),(R (R Z1948 u40 40) u54 54)⟩,⟨⟨Z285,(R u49 Z2694 49),Z285,Z285⟩,⟨Z921,Z3509,Z921,Z921⟩,(R u25 Z1465 25),(R u41 Z2085 41)⟩,⟨⟨Z382,Z2983,Z382,Z382⟩,⟨(R Z1041 u116 116),Z3660,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R (R (R Z1627 u16 16) u24 24) u30 30),Z2238⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2370,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z593,(R u118 Z3202 118),Z593,Z593⟩,⟨Z1233,Z3856,Z1233,Z1233⟩,Z1842⟩,⟨⟨(R u1 Z195 1),(R u49 Z2491 49),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z721 u80 80),Z3395,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1392,Z1992⟩,⟨⟨Z304,(R u120 (R u118 Z2771 118) 120),Z304,Z304⟩,⟨Z946,Z3536,Z946,Z946⟩,Z1530,(R u41 Z2126 41)⟩,⟨⟨Z471,Z3007,Z471,Z471⟩,⟨Z1076,Z3686,Z1076,Z1076⟩,(R Z1655 u80 80),Z2263⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u63 Z2388 63),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z618,(R (R u63 Z3236 63) u64 64),Z618,Z618⟩,⟨(R u25 Z1256 25),Z3873,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1873⟩,⟨⟨(R u65 Z232 65),(R u118 (R u113 Z2555 113) 118),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z748 u16 16),Z3434,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1413,Z2018⟩,⟨⟨Z326,(R u63 Z2807 63),Z326,Z326⟩,⟨(R Z983 u81 81),Z3577,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1551,(R u41 Z2172 41)⟩,⟨⟨Z500,Z3056,Z500,Z500⟩,⟨Z1123,Z3739,Z1123,Z1123⟩,(R Z1737 u33 33),(R u41 Z2283 41)⟩⟩,⟨⟨⟨Z154,Z2415,Z154,Z154⟩,⟨Z648,Z3321,Z648,Z648⟩,⟨(R u89 Z1315 89),Z3897,(R u89 Z1315 89),(R u89 Z1315 89)⟩,Z1907⟩,⟨⟨Z261,(R u113 Z2615 113),Z261,Z261⟩,⟨(R Z774 u80 80),Z3460,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1436,Z2061⟩,⟨⟨Z346,(R u120 (R u118 Z2880 118) 120),Z346,Z346⟩,⟨(R Z1011 u24 24),Z3619,(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R u63 Z1571 63),(R u105 Z2209 105)⟩,⟨⟨Z530,(R Z3099 u116 116),Z530,Z530⟩,⟨Z1164,Z3771,Z1164,Z1164⟩,Z1773,(R u105 Z2320 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2351,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z569,(R (R Z3179 u54 54) u64 64),Z569,Z569⟩,⟨Z1194,Z3822,Z1194,Z1194⟩,(R Z1815 u97 97)⟩,⟨⟨Z183,Z2467,Z183,Z183⟩,⟨Z703,Z3349,Z703,Z703⟩,(R u25 Z1357 25),Z1957⟩,⟨⟨Z289,(R Z2705 u54 54),Z289,Z289⟩,⟨Z925,Z3515,Z925,Z925⟩,(R u89 Z1478 89),(R u105 Z2101 105)⟩,⟨⟨Z389,Z2987,Z389,Z389⟩,⟨Z1046,Z3668,Z1046,Z1046⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2242⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2375,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z600,(R u63 Z3222 63),Z600,Z600⟩,⟨(R u120 Z1237 120),Z3860,(R u120 Z1237 120),(R u120 Z1237 120)⟩,Z1848⟩,⟨⟨(R u1 Z205 1),(R u113 Z2511 113),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z735,Z3415,Z735,Z735⟩,Z1401,(R Z1998 u40 40)⟩,⟨⟨Z308,(R u120 (R u118 Z2775 118) 120),Z308,Z308⟩,⟨Z956,Z3542,Z956,Z956⟩,Z1537,(R u105 Z2145 105)⟩,⟨⟨Z476,Z3019,Z476,Z476⟩,⟨(R Z1090 u81 81),Z3701,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1712,Z2267⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u63 Z2392 63),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z627,(R u120 Z3304 120),Z627,Z627⟩,⟨(R u89 Z1272 89),Z3877,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1880⟩,⟨⟨(R u65 Z239 65),Z2575,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z762,Z3441,Z762,Z762⟩,Z1418,Z2022⟩,⟨⟨Z331,(R u120 Z2819 120),Z331,Z331⟩,⟨(R Z988 u81 81),Z3586,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1556,(R u41 Z2182 41)⟩,⟨⟨Z504,Z3067,Z504,Z504⟩,⟨(R u118 Z1131 118),Z3752,(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z1752,(R u41 Z2293 41)⟩⟩,⟨⟨⟨Z158,(R Z2429 u127 127),Z158,Z158⟩,⟨Z658,Z3325,Z658,Z658⟩,⟨(R u89 Z1319 89),Z3903,(R u89 Z1319 89),(R u89 Z1319 89)⟩,(R Z1918 u97 97)⟩,⟨⟨Z265,Z2636,Z265,Z265⟩,⟨Z895,Z3467,Z895,Z895⟩,Z1440,Z2065⟩,⟨⟨Z350,(R u120 (R Z2891 u116 116) 120),Z350,Z350⟩,⟨(R Z1015 u24 24),Z3639,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1582,Z2221⟩,⟨⟨(R Z535 u9 9),(R Z3103 u116 116),(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1168,Z3778,Z1168,Z1168⟩,Z1783,Z2331⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p650785 ok650785)
