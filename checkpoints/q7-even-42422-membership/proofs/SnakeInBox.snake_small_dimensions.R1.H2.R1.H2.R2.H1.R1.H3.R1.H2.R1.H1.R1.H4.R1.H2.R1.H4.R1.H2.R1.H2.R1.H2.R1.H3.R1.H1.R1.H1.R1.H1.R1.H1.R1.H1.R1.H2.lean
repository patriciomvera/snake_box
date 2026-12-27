import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s700635 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 24696987756) (lf 90119) (lf 90119)) (node (lf 1270064576834265098) (lf 3293511) (lf 1270064576834265098) (lf 1270064576834265098)) (lf 136901614280873) (lf 5839052823)) (node (node (lf 40133852274697) (lf 13946306040904549089338) (lf 40133852274697) (lf 40133852274697)) (node (lf 30239724216359) (lf 3342709) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117047) (lf 68725718556749)) (node (node (lf 112711552835723) (lf 141304224686273) (lf 112711552835723) (lf 112711552835723)) (lf 11879686315) (lf 180324806475844) (lf 1153045214564909264)) (node (node (lf 1243039680132456452) (lf 3277083) (lf 1243039680132456452) (lf 1243039680132456452)) (lf 12483739828) (lf 16040845515) (lf 8255283307))) (node (node (node (lf 4630814725) (lf 68727329300565) (lf 4630814725) (lf 4630814725)) (node (lf 1220749) (lf 3195219) (lf 1220749) (lf 1220749)) (lf 1532075) (lf 123709622509721)) (node (node (lf 110512261111941) (lf 1711436586065690716) (lf 110512261111941) (lf 110512261111941)) (node (lf 31338833174565) (lf 3219847) (lf 31338833174565) (lf 31338833174565)) (lf 9371806279240076607646) (lf 16980353237)) (node (node (lf 25839664226311) (lf 3252619) (lf 25839664226311) (lf 25839664226311)) (lf 11142328850567594852366) (lf 14027399305) (lf 6778560549)) (node (node (lf 47830836371463) (lf 3408169) (lf 47830836371463) (lf 47830836371463)) (lf 3825655831) (lf 14027432081) (lf 62129722712141))) (node (node (node (lf 4764803079) (lf 140204444672215) (lf 4764803079) (lf 4764803079)) (node (lf 10551960982613777399830) (lf 3408225) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1581237) (lf 9150593986187843240088)) (node (node (lf 2885804043) (lf 69826975096895) (lf 2885804043) (lf 2885804043)) (node (lf 11879653513) (lf 1245208) (lf 11879653513) (lf 11879653513)) (lf 46734412161093) (lf 15101321431)) (node (node (lf 10671480971) (lf 3293449) (lf 10671480971) (lf 10671480971)) (lf 97318524526761) (lf 1053962173263995018) (lf 2023655)) (node (node (lf 13745439023113) (lf 3457327) (lf 13745439023113) (lf 13745439023113)) (lf 16577388695) (lf 132506252353681) (lf 69826572574827))) (node (node (node (lf 13356032135) (lf 16712130805) (lf 13356032135) (lf 13356032135)) (node (lf 29140078370853) (lf 3359083) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956087) (lf 16846135515)) (node (node (lf 24740152582155) (lf 9445881518900173848766) (lf 24740152582155) (lf 24740152582155)) (lf 129204227498123) (lf 1026937276964839556) (lf 193520556818524)) (node (node (lf 114908697059469) (lf 3227925) (lf 114908697059469) (lf 114908697059469)) (lf 106114751733905) (lf 121509793849485) (lf 16175112361)) (node (node (lf 119307280490633) (lf 3350935) (lf 119307280490633) (lf 119307280490633)) (lf 66524816023593) (lf 14832836821) (lf 140203907735727)))) (node (node (node (node (lf 1138823) (lf 141303419363505) (lf 1138823) (lf 1138823)) (node (lf 14698111115) (lf 3457353) (lf 14698111115) (lf 14698111115)) (lf 136901614182553) (lf 14564384967)) (node (node (lf 79791760605869319544422404) (lf 139105067163867) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 56628540203047) (lf 3277175) (lf 56628540203047) (lf 56628540203047)) (lf 105015911243935) (lf 15101305051)) (node (node (lf 11611021453) (lf 141303956119745) (lf 11611021453) (lf 11611021453)) (lf 1433647) (lf 180324806475784) (lf 876647)) (node (node (lf 99516071190661) (lf 3408159) (lf 99516071190661) (lf 99516071190661)) (lf 7852204085) (lf 14966907023) (lf 8255266891))) (node (node (node (lf 11074084997) (lf 139104933028053) (lf 11074084997) (lf 11074084997)) (node (lf 1302559) (lf 3342675) (lf 1302559) (lf 1302559)) (lf 12819325083) (lf 123709622493385)) (node (node (lf 110512261243017) (lf 139105067245789) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920724715757726105608) (lf 3375485) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 175926223028280) (lf 69825498701915)) (node (node (lf 9961376916589078724614) (lf 3318163) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 105015240155279) (lf 58829979623499) (lf 1876133)) (node (node (lf 87421443301511) (lf 3522857) (lf 87421443301511) (lf 87421443301511)) (lf 7986405415) (lf 16175079633) (lf 59930564993069))) (node (node (node (lf 2617434119) (lf 140204310323415) (lf 2617434119) (lf 2617434119)) (node (lf 105014032031895) (lf 3514795) (lf 105014032031895) (lf 105014032031895)) (lf 2072769) (lf 6376104027)) (node (node (lf 80396297311661228071944203) (lf 14093884496544902398014) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 25841543503883) (lf 1425454) (lf 25841543503883) (lf 25841543503883)) (lf 11953940565910847266820) (lf 15101321375)) (node (node (lf 11745222791) (lf 3293453) (lf 11745222791) (lf 11745222791)) (lf 106114751783081) (lf 51132458688525) (lf 16040911047)) (node (node (lf 10330428896601853558792) (lf 3195187) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 35737953558553) (lf 185823505596500) (lf 69826572574767))) (node (node (node (lf 22541129293831) (lf 17249018073) (lf 22541129293831) (lf 22541129293831)) (node (lf 55528088969221) (lf 3260783) (lf 55528088969221) (lf 55528088969221)) (lf 34638576082975) (lf 14967070875)) (node (node (lf 42332338626565) (lf 141304359002337) (lf 42332338626565) (lf 42332338626565)) (lf 1053944579064422538) (lf 56629748359175) (lf 23623114844)) (node (node (lf 114910844559497) (lf 3162391) (lf 114910844559497) (lf 114910844559497)) (lf 7084346957107568115856) (lf 936861435992506508) (lf 16712081609)) (node (node (lf 972878684850667668) (lf 3473729) (lf 972878684850667668) (lf 972878684850667668)) (lf 94300641436780481776877592) (lf 14832804037) (lf 16040943791)))) (node (node (node (node (lf 1409359877) (lf 141303419117745) (lf 1409359877) (lf 1409359877)) (node (lf 120409073901723) (lf 3244363) (lf 120409073901723) (lf 120409073901723)) (lf 1531963) (lf 16577716439)) (node (node (lf 92919001325703) (lf 1135045110511911098) (lf 92919001325703) (lf 92919001325703)) (node (lf 100617059377319) (lf 3408249) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833775) (lf 123709890928845)) (node (node (lf 13758472325) (lf 9482770506747171569856) (lf 13758472325) (lf 13758472325)) (lf 61027123585067) (lf 110514274869385) (lf 1925351)) (node (node (lf 14295408773) (lf 3260709) (lf 14295408773) (lf 14295408773)) (lf 1515701) (lf 999913480043151502) (lf 16846282987))) (node (node (node (lf 13221601413) (lf 1135041811574325428) (lf 13221601413) (lf 13221601413)) (node (lf 34636696870927) (lf 3391835) (lf 34636696870927) (lf 34636696870927)) (lf 16845856923) (lf 119311307448473)) (node (node (lf 7379454317793297612932) (lf 16980549853) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1333096278779002888) (lf 3473789) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 12953575601) (lf 69825498701855)) (node (node (lf 9731956875) (lf 3424517) (lf 9731956875) (lf 9731956875)) (lf 105015105904783) (lf 1486246157188947978) (lf 7986864231)) (node (node (lf 118207768879239) (lf 3326251) (lf 118207768879239) (lf 118207768879239)) (lf 12416639143) (lf 132505178579145) (lf 68727060930637))) (node (node (node (lf 10134560903) (lf 1144050110474928310) (lf 10134560903) (lf 10134560903)) (node (lf 105014031999119) (lf 3228003) (lf 105014031999119) (lf 105014031999119)) (lf 2072749) (lf 8255168603)) (node (node (lf 10403045515) (lf 141304358887615) (lf 10403045515) (lf 10403045515)) (node (lf 58826892337163) (lf 1835104) (lf 58826892337163) (lf 58826892337163)) (lf 112713432342661) (lf 140202699612319)) (node (node (lf 9346855575561) (lf 3375377) (lf 9346855575561) (lf 9346855575561)) (lf 132504104607919) (lf 59928551661581) (lf 16712081639)) (node (node (lf 1261038683667218440) (lf 3326259) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 66524279136281) (lf 14631485652) (lf 13503584176538450182190))) (node (node (node (lf 40134925950983) (lf 69827377979499) (lf 40134925950983) (lf 40134925950983)) (node (lf 99517413531813) (lf 3441009) (lf 99517413531813) (lf 99517413531813)) (lf 69823216672815) (lf 9224371956933029609626)) (node (node (lf 9887797105876965343236) (lf 141304358969537) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 59926403964941) (lf 14430052551) (lf 141302345490641)) (node (node (lf 936845489248256140) (lf 3375385) (lf 936845489248256140) (lf 936845489248256140)) (lf 8855301943827363070096) (lf 14027415751) (lf 1117024664420122824)) (node (node (lf 1269787) (lf 3178821) (lf 1269787) (lf 1269787)) (lf 136902151184567) (lf 14295802005) (lf 17114718383)))) (node (node (node (node (lf 2483134469) (lf 68727597867093) (lf 2483134469) (lf 2483134469)) (node (lf 14832328853) (lf 3457357) (lf 14832328853) (lf 14832328853)) (lf 8254873643) (lf 16577650839)) (node (node (lf 92918464454789) (lf 68727329366109) (lf 92918464454789) (lf 92918464454789)) (node (lf 1035923583082487942) (lf 3506553) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9371810785588751548590) (lf 15101305037)) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (lf 61027123585039) (lf 13490512009) (lf 7315693637)) (node (node (lf 17044108140551) (lf 3211559) (lf 17044108140551) (lf 17044108140551)) (lf 12148056213) (lf 1071978770662473870) (lf 16846250155))) (node (node (node (lf 1105927) (lf 69827109511223) (lf 1105927) (lf 1105927)) (node (lf 52228882882575) (lf 3244383) (lf 52228882882575) (lf 52228882882575)) (lf 1532077) (lf 136904298930329)) (node (node (lf 1006739467) (lf 69827243728991) (lf 1006739467) (lf 1006739467)) (node (lf 11879653543) (lf 3383707) (lf 11879653543) (lf 11879653543)) (lf 17248559289) (lf 12913288357382577635358)) (node (node (lf 96217938927759) (lf 3547567) (lf 96217938927759) (lf 96217938927759)) (lf 8781442908838841073806) (lf 129206375243915) (lf 7986798631)) (node (node (lf 118209782210711) (lf 3506477) (lf 118209782210711) (lf 118209782210711)) (lf 12819292311) (lf 132505178579089) (lf 68726792429613))) (node (node (node (lf 11208351879) (lf 1693419988264583224) (lf 11208351879) (lf 11208351879)) (node (lf 999903581552459918) (lf 3391845) (lf 999903581552459918) (lf 999903581552459918)) (lf 35738356244511) (lf 8255135771)) (node (node (lf 13624369291) (lf 9445881521099734106334) (lf 13624369291) (lf 13624369291)) (node (lf 10994736881380318601226) (lf 2080894) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 117111747289221) (lf 17114587295)) (node (node (lf 149534722342924) (lf 3490065) (lf 149534722342924) (lf 149534722342924)) (lf 132503030833321) (lf 12249124504285601153036) (lf 16711999657)) (node (node (lf 119307280507029) (lf 3211577) (lf 119307280507029) (lf 119307280507029)) (lf 31339638497305) (lf 6241820693) (lf 140203907735783))) (node (node (node (lf 22541666164741) (lf 68727731871803) (lf 22541666164741) (lf 22541666164741)) (node (lf 125905692565637) (lf 3539313) (lf 125905692565637) (lf 125905692565637)) (lf 106115691405471) (lf 68725718605901)) (node (node (lf 95117487743115) (lf 141304224751857) (lf 95117487743115) (lf 95117487743115)) (lf 11068532857727317475340) (lf 14430036103) (lf 9445746397716005191888)) (node (node (lf 46732801155093) (lf 3490073) (lf 46732801155093) (lf 46732801155093)) (lf 168229171806260) (lf 14966988943) (lf 1117024664419893416)) (node (node (lf 50031738707979) (lf 3342661) (lf 50031738707979) (lf 50031738707979)) (lf 106115288703145) (lf 6376054855) (lf 202317723713644))))) (node (node (node (node (node (lf 141837671120900) (lf 17248952559) (lf 141837671120900) (lf 141837671120900)) (node (lf 10671579275) (lf 3342663) (lf 10671579275) (lf 10671579275)) (lf 136901614280857) (lf 7986667543)) (node (node (lf 40134926016521) (lf 140204713140459) (lf 40134926016521) (lf 40134926016521)) (node (lf 25841275035655) (lf 3162487) (lf 25841275035655) (lf 25841275035655)) (lf 106115691307167) (lf 12839492372788973043788)) (node (node (lf 9731940485) (lf 141304224555201) (lf 9731940485) (lf 9731940485)) (lf 11611234469) (lf 1477220814650114056) (lf 1153045214430691536)) (node (node (lf 10268876933) (lf 3293467) (lf 10268876933) (lf 10268876933)) (lf 1482805) (lf 14966939791) (lf 7315742763))) (node (node (node (lf 78582687194285503361908741) (lf 13724918087123332661300) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 14832279693) (lf 3227987) (lf 14832279693) (lf 14832279693)) (lf 1532059) (lf 136903762043081)) (node (node (lf 92919001391241) (lf 14020088513050675347548) (lf 92919001391241) (lf 92919001391241)) (node (lf 22542605918217) (lf 3277179) (lf 22542605918217) (lf 22542605918217)) (lf 1581121) (lf 16980353229)) (node (node (lf 25840603766799) (lf 3260675) (lf 25840603766799) (lf 25840603766799)) (lf 11142328850567594819598) (lf 14564270217) (lf 13134604257418382180388)) (node (node (lf 47832447049751) (lf 3424553) (lf 47832447049751) (lf 47832447049751)) (lf 7986421815) (lf 15101206729) (lf 62129722712109))) (node (node (node (lf 1543626759) (lf 140204444672183) (lf 1543626759) (lf 1543626759)) (node (lf 10551960982613777399822) (lf 3440993) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 16980123829) (lf 9150562459341049888920)) (node (node (lf 5033287691) (lf 69826438225983) (lf 5033287691) (lf 5033287691)) (node (lf 6789194545579406164104) (lf 1294366) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505183301) (lf 140202833862871)) (node (node (lf 11745222795) (lf 3391755) (lf 11745222795) (lf 11745222795)) (lf 106114751783085) (lf 1679437) (lf 1892551)) (node (node (lf 31337759301653) (lf 3506479) (lf 31337759301653) (lf 31337759301653)) (lf 9076653869361651826838) (lf 712789) (lf 62129856929839))) (node (node (node (lf 7305658333200028598407) (lf 141303956299961) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 24741763391493) (lf 3391851) (lf 24741763391493) (lf 24741763391493)) (lf 35738356146207) (lf 14832853147)) (node (node (lf 42332338626571) (lf 9408965512754617893054) (lf 42332338626571) (lf 42332338626571)) (lf 129205167055019) (lf 1630279) (lf 193520556818524)) (node (node (lf 97316511015049) (lf 3277077) (lf 97316511015049) (lf 97316511015049)) (lf 132504104607913) (lf 121509793800333) (lf 16711983305)) (node (node (lf 119309428007061) (lf 3375425) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023577) (lf 14564368581) (lf 16175194287)))) (node (node (node (node (lf 9262121092) (lf 17248952529) (lf 9262121092) (lf 9262121092)) (node (lf 14698373275) (lf 3490121) (lf 14698373275) (lf 14698373275)) (lf 9150449853405433594024) (lf 16577667287)) (node (node (lf 84122371432583) (lf 140204578791643) (lf 84122371432583) (lf 84122371432583)) (node (lf 56628003266567) (lf 3309943) (lf 56628003266567) (lf 56628003266567)) (lf 140200551866543) (lf 139103053766861)) (node (node (lf 13758505101) (lf 141303419248833) (lf 13758505101) (lf 13758505101)) (lf 25841409253391) (lf 180324806459400) (lf 194620672491620)) (node (node (lf 117108257235077) (lf 3473695) (lf 117108257235077) (lf 117108257235077)) (lf 3557072917) (lf 16040648847) (lf 8255266859))) (node (node (node (lf 13221568645) (lf 139104933028021) (lf 13221568645) (lf 13221568645)) (node (lf 17044242358287) (lf 3359063) (lf 17044242358287) (lf 17044242358287)) (lf 16845889723) (lf 136904298930389)) (node (node (lf 6198790635083801870468) (lf 16980599029) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1333096278779019300) (lf 3391869) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 21475369022) (lf 53332690034719)) (node (node (lf 9961448981879698046982) (lf 3326211) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 131404458762415) (lf 50032947060747) (lf 16443547845)) (node (node (lf 100615985504407) (lf 3244331) (lf 100615985504407) (lf 100615985504407)) (lf 7986405399) (lf 15101206673) (lf 68727060930661))) (node (node (node (lf 4764917767) (lf 140204310192311) (lf 4764917767) (lf 4764917767)) (node (lf 105014032031887) (lf 3539297) (lf 105014032031887) (lf 105014032031887)) (lf 1482925) (lf 6241869899)) (node (node (lf 9597722763) (lf 14093884496544365527102) (lf 9597722763) (lf 9597722763)) (node (lf 58827026571307) (lf 1572928) (lf 58827026571307) (lf 58827026571307)) (lf 11953940565911115702276) (lf 140202833862815)) (node (node (lf 11745353871) (lf 3211535) (lf 11745353871) (lf 11745353871)) (lf 97318524493969) (lf 59928551710733) (lf 16040911015)) (node (node (lf 1261021641035644936) (lf 3227955) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 66524816023607) (lf 1761493) (lf 69826438324271))) (node (node (node (lf 40133315338247) (lf 17249018041) (lf 40133315338247) (lf 40133315338247)) (node (lf 55528357404677) (lf 3285391) (lf 55528357404677) (lf 55528357404677)) (lf 69823216705583) (lf 16846119115)) (node (node (lf 42334217707533) (lf 141304359002305) (lf 42334217707533) (lf 42334217707533)) (lf 1417261) (lf 1468229558448218118) (lf 141302345490653)) (node (node (lf 792713258540826760) (lf 3211543) (lf 792713258540826760) (lf 792713258540826760)) (lf 8855301943827497320616) (lf 990906280989769868) (lf 16712081577)) (node (node (lf 7969822186296669536392) (lf 3506497) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 94300641405253634983526424) (lf 16443482325) (lf 17114718439)))) (node (node (node (node (lf 2483101701) (lf 1153054011731607728) (lf 2483101701) (lf 2483101701)) (node (lf 981886983952621706) (lf 3293515) (lf 981886983952621706) (lf 981886983952621706)) (lf 4228341787) (lf 14967038103)) (node (node (lf 110511187370119) (lf 1144052309766652090) (lf 110511187370119) (lf 110511187370119)) (node (lf 96218610196615) (lf 3424633) (lf 96218610196615) (lf 96218610196615)) (lf 140200551833759) (lf 139103322218709)) (node (node (lf 112711552835717) (lf 9482770506746634698944) (lf 112711552835717) (lf 112711552835717)) (lf 61026049810447) (lf 14027399367) (lf 15705358564)) (node (node (lf 14295670933) (lf 3309861) (lf 14295670933) (lf 14295670933)) (lf 1482917) (lf 1071971074081079438) (lf 16040943819))) (node (node (node (lf 13221666949) (lf 2023543) (lf 13221666949) (lf 13221666949)) (node (lf 52228882915343) (lf 3490139) (lf 52228882915343) (lf 52228882915343)) (lf 12953542829) (lf 136903762026649)) (node (node (lf 7379454317793767399558) (lf 1153060609606975708) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11342766245) (lf 3506557) (lf 11342766245) (lf 11342766245)) (lf 17248559295) (lf 69825364451359)) (node (node (lf 87420906365063) (lf 3449251) (lf 87420906365063) (lf 87420906365063)) (lf 131404458746023) (lf 14698520779) (lf 7449927751)) (node (node (lf 118209782161559) (lf 3391789) (lf 118209782161559) (lf 118209782161559)) (lf 12416639127) (lf 114912724066449) (lf 68727060930605))) (node (node (node (lf 11208302727) (lf 2039929) (lf 11208302727) (lf 11208302727)) (node (lf 855771350710796430) (lf 3260771) (lf 855771350710796430) (lf 855771350710796430)) (lf 1135012671697354924) (lf 6376087579)) (node (node (lf 11476787339) (lf 140204578889919) (lf 11476787339) (lf 11476787339)) (node (lf 32438747488267) (lf 1966192) (lf 32438747488267) (lf 32438747488267)) (lf 125908377215173) (lf 17114587351)) (node (node (lf 1224988445433233416) (lf 3408145) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 132503030849681) (lf 12249124504285601153092) (lf 16175128777)) (node (node (lf 1261038683667202056) (lf 3424567) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 35737953542185) (lf 1744981) (lf 140203907735787))) (node (node (node (lf 13745036271621) (lf 69827377979483) (lf 13745036271621) (lf 13745036271621)) (node (lf 95119098552453) (lf 3457393) (lf 95119098552453) (lf 95119098552453)) (lf 69823216672799) (lf 1810525)) (node (node (lf 9887797121270128132100) (lf 141304358904033) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 59926403915789) (lf 15503794375) (lf 141302345474265)) (node (node (lf 936845489248256136) (lf 3408153) (lf 936845489248256136) (lf 936845489248256136)) (lf 450613) (lf 16040730827) (lf 1117024664420122792)) (node (node (lf 32437673615371) (lf 3195205) (lf 32437673615371) (lf 32437673615371)) (lf 101717107875993) (lf 16443416725) (lf 9372026984762366017710)))) (node (node (node (node (lf 4630618117) (lf 68727597867061) (lf 4630618117) (lf 4630618117)) (node (lf 1269901) (lf 3490125) (lf 1269901) (lf 1269901)) (lf 8254873627) (lf 9076798002144061472918)) (node (node (lf 110510650499205) (lf 14020088513050675347548) (lf 110510650499205) (lf 110510650499205)) (node (lf 1035927981128999046) (lf 3539321) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 9371810785588751548574) (lf 16980386013)) (node (node (lf 17043571204107) (lf 3195139) (lf 17043571204107) (lf 17043571204107)) (lf 11142112669538808283150) (lf 14027399365) (lf 7315693605)) (node (node (lf 30238650343447) (lf 3260711) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 14027432137) (lf 15772246187))) (node (node (node (lf 1006706695) (lf 66528440279127) (lf 1006706695) (lf 1006706695)) (node (lf 52231030431767) (lf 3293535) (lf 52231030431767) (lf 52231030431767)) (lf 16980074669) (lf 136903761928345)) (node (node (lf 1812045835) (lf 69827243663455) (lf 1812045835) (lf 1812045835)) (node (lf 11342766217) (lf 3473791) (lf 11342766217) (lf 11342766217)) (lf 17248559281) (lf 15101321435)) (node (node (lf 10671497359) (lf 3383707) (lf 10671497359) (lf 10671497359)) (lf 8781505959783715651726) (lf 15772377291) (lf 6912794663)) (node (node (lf 963870386017198214) (lf 3522861) (lf 963870386017198214) (lf 963870386017198214)) (lf 16577454263) (lf 132506252353737) (lf 59930162339885))) (node (node (node (lf 13355835527) (lf 1693419988264583224) (lf 13355835527) (lf 13355835527)) (node (lf 999903581552427150) (lf 3424613) (lf 999903581552427150) (lf 999903581552427150)) (lf 69823350956091) (lf 104576584825608357357895706)) (node (node (lf 13624500363) (lf 9445881521099734106302) (lf 13624500363) (lf 13624500363)) (lf 102816082665643) (lf 125907840311429) (lf 9371954918371161194654)) (node (node (lf 149534722342920) (lf 3522833) (lf 149534722342920) (lf 149534722342920)) (lf 106114751766673) (lf 12249124504285601103884) (lf 15503794345)) (node (node (lf 101715094462601) (lf 3309881) (lf 101715094462601) (lf 101715094462601)) (lf 66524279119913) (lf 7852433477) (lf 16175194343))) (node (node (node (lf 40133852209157) (lf 69827243630683) (lf 40133852209157) (lf 40133852209157)) (node (lf 1026919682362613892) (lf 3178869) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 140200686117051) (lf 53332555767885)) (node (node (lf 112709673787531) (lf 141304224751841) (lf 112709673787531) (lf 112709673787531)) (lf 1351139264859291660) (lf 15503777927) (lf 1013431976714764496)) (node (node (lf 1243022086067363844) (lf 3522841) (lf 1243022086067363844) (lf 1243022086067363844)) (lf 1499317) (lf 16040730767) (lf 1117024664285675688)) (node (node (lf 1270046982769172490) (lf 3162439) (lf 1270046982769172490) (lf 1270046982769172490)) (lf 106115288703129) (lf 7986733143) (lf 202317723713644))))) (node (node (node (node (node (lf 1106053) (lf 16175194321) (lf 1106053) (lf 1106053)) (node (lf 12550660251) (lf 3408201) (lf 12550660251) (lf 12550660251)) (lf 106115288604825) (lf 12618104422856248573974)) (node (node (lf 40134926082057) (lf 140204713140443) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003282983) (lf 3211639) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117039) (lf 123709890977997)) (node (node (lf 95117487743109) (lf 141303956250849) (lf 95117487743109) (lf 95117487743109)) (lf 95119232770189) (lf 1477220814650114056) (lf 843877)) (node (node (lf 12147957909) (lf 3326235) (lf 12147957909) (lf 12147957909)) (lf 3825639461) (lf 16040681615) (lf 8255299691))) (node (node (node (lf 9463472261) (lf 13724936101521842143284) (lf 9463472261) (lf 9463472261)) (node (lf 1810581) (lf 3277139) (lf 1810581) (lf 1810581)) (lf 2056379) (lf 119311441666201)) (node (node (lf 110511187435657) (lf 1711436585663037532) (lf 110511187435657) (lf 110511187435657)) (node (lf 31338833174537) (lf 3309947) (lf 31338833174537) (lf 31338833174537)) (lf 175926223028280) (lf 9298167940976811344076)) (node (node (lf 25840603750411) (lf 3285391) (lf 25840603750411) (lf 25840603750411)) (lf 91277957943849737030778894) (lf 7969930299079227113608) (lf 2007269)) (node (node (lf 10256777044238889312262) (lf 3457321) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 4228309015) (lf 16174948553) (lf 68726792478797))) (node (node (node (lf 2617368583) (lf 136905775440055) (lf 2617368583) (lf 2617368583)) (node (lf 10551960982613777367054) (lf 3473761) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1581229) (lf 9150593986187708924056)) (node (node (lf 2885902347) (lf 14093884496544902529118) (lf 2885902347) (lf 2885902347)) (node (lf 1400875) (lf 1376296) (lf 1400875) (lf 1400875)) (lf 42336097181701) (lf 123710025162911)) (node (node (lf 96217938911367) (lf 3178765) (lf 96217938911367) (lf 96217938911367)) (lf 97318524526737) (lf 42336231399437) (lf 1892519)) (node (node (lf 31337759301641) (lf 3522863) (lf 31337759301641) (lf 31337759301641)) (lf 1515577) (lf 745557) (lf 69826572574823))) (node (node (node (lf 1122313) (lf 16712130777) (lf 1122313) (lf 1122313)) (node (lf 55528357437477) (lf 3211631) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956079) (lf 14967070923)) (node (node (lf 42334217674763) (lf 141304359002361) (lf 42334217674763) (lf 42334217674763)) (lf 1053944579064430763) (lf 56630687899719) (lf 193520556818524)) (node (node (lf 114908697059465) (lf 3293461) (lf 114908697059465) (lf 114908697059465)) (lf 132503030800529) (lf 990906280989769924) (lf 16711983273)) (node (node (lf 828746454143238280) (lf 3408193) (lf 828746454143238280) (lf 828746454143238280)) (lf 66524279021593) (lf 16443449557) (lf 17114718443)))) (node (node (node (node (lf 1089541) (lf 17248952497) (lf 1089541) (lf 1089541)) (node (lf 102815008776331) (lf 3539273) (lf 102815008776331) (lf 102815008776331)) (lf 9150449853405433495704) (lf 14564384919)) (node (node (lf 92918464454791) (lf 140204578791611) (lf 92918464454791) (lf 92918464454791)) (node (lf 10847144912192706764806) (lf 3342711) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 140200551866527) (lf 14832853197)) (node (node (lf 112711552868493) (lf 9482770506747171700960) (lf 112711552868493) (lf 112711552868493)) (lf 61026049810471) (lf 119310502125765) (lf 1892581)) (node (node (lf 117110136316053) (lf 3522847) (lf 117110136316053) (lf 117110136316053)) (lf 7852171301) (lf 16040845455) (lf 7181262891))) (node (node (node (lf 10000375941) (lf 1135043461982748852) (lf 10000375941) (lf 10000375941)) (node (lf 34636696870935) (lf 3490135) (lf 34636696870935) (lf 34636696870935)) (lf 12550758555) (lf 123709622493337)) (node (node (lf 7379382255801213173892) (lf 16980599005) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1333088032240467976) (lf 3416479) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 175926223028280) (lf 69825498701911)) (node (node (lf 87420906365067) (lf 3350935) (lf 87420906365067) (lf 87420906365067)) (lf 96218744414351) (lf 58829040082955) (lf 15369543845)) (node (node (lf 118208171548823) (lf 3260715) (lf 118208171548823) (lf 118208171548823)) (lf 93696104730989123407757334) (lf 16174948497) (lf 62129722662989))) (node (node (node (lf 4765048839) (lf 1144050661371723990) (lf 4765048839) (lf 4765048839)) (node (lf 122606218076303) (lf 3162467) (lf 122606218076303) (lf 122606218076303)) (lf 16980025517) (lf 6241869851)) (node (node (lf 11476770955) (lf 14093884494345342271550) (lf 11476770955) (lf 11476770955)) (node (lf 32438613270539) (lf 1638472) (lf 32438613270539) (lf 32438613270539)) (lf 117111747322053) (lf 17114587355)) (node (node (lf 6420178585566483398790) (lf 3244303) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132503030849705) (lf 59929625468997) (lf 16577781927)) (node (node (lf 1261038683667218452) (lf 3277107) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 31339772715033) (lf 1794261) (lf 69826438291503))) (node (node (node (lf 22541666164743) (lf 9445854497302812229816) (lf 22541666164743) (lf 22541666164743)) (node (lf 10773348927599102173188) (lf 3375473) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 69823216705567) (lf 14698504347)) (node (node (lf 42334217674757) (lf 141304358969585) (lf 42334217674757) (lf 42334217674757)) (lf 24741897609229) (lf 12027736550504451858438) (lf 123710025179345)) (node (node (lf 936828446616682632) (lf 3277079) (lf 936828446616682632) (lf 936828446616682632)) (lf 8855234388183685070992) (lf 990904631520952460) (lf 16174882985)) (node (node (lf 972878684850667656) (lf 3522881) (lf 972878684850667656) (lf 972878684850667656)) (lf 106115288719529) (lf 14832803989) (lf 140203773452463)))) (node (node (node (node (lf 4630585349) (lf 2007157) (lf 4630585349) (lf 4630585349)) (node (lf 10403094669) (lf 3342667) (lf 10403094669) (lf 10403094669)) (lf 8254906427) (lf 16577650887)) (node (node (lf 110512261111943) (lf 2072701) (lf 110512261111943) (lf 110512261111943)) (node (lf 127005338443943) (lf 3449251) (lf 127005338443943) (lf 127005338443943)) (lf 140200551768223) (lf 15101305045)) (node (node (lf 13758734477) (lf 9482761497348356702400) (lf 13758734477) (lf 13758734477)) (lf 34637770711055) (lf 14564270279) (lf 1876069)) (node (node (lf 954862087250813060) (lf 3326245) (lf 954862087250813060) (lf 954862087250813060)) (lf 1482901) (lf 1071978771065159822) (lf 16040943787))) (node (node (node (lf 13221798021) (lf 69827109511271) (lf 13221798021) (lf 13221798021)) (node (lf 52231030431771) (lf 3244381) (lf 52231030431771) (lf 52231030431771)) (lf 1581243) (lf 136904298930377)) (node (node (lf 7379454317793767399556) (lf 2089087) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101716705222823) (lf 3539325) (lf 101716705222823) (lf 101716705222823)) (lf 141300197744817) (lf 69825364418591)) (node (node (lf 96216999387271) (lf 3482023) (lf 96216999387271) (lf 96216999387271)) (lf 7010555477762724118670) (lf 15772262603) (lf 7449927719)) (node (node (lf 100615985488007) (lf 3440941) (lf 100615985488007) (lf 100615985488007)) (lf 16577405111) (lf 132506252353741) (lf 62129722466349))) (node (node (node (lf 13355786375) (lf 66528440393785) (lf 13355786375) (lf 13355786375)) (node (lf 999886538786652302) (lf 3309923) (lf 999886538786652302) (lf 999886538786652302)) (lf 1564735) (lf 8255135819)) (node (node (lf 13624270987) (lf 140204578693311) (lf 13624270987) (lf 13624270987)) (node (lf 58827026554891) (lf 2031736) (lf 58827026554891) (lf 58827026554891)) (lf 125907571875973) (lf 14967038111)) (node (node (lf 1224988445433233416) (lf 3440913) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 106114751766697) (lf 12249052438445024641036) (lf 16175128745)) (node (node (lf 84122774184073) (lf 3473719) (lf 84122774184073) (lf 84122774184073)) (lf 35737953542169) (lf 6241820741) (lf 16175194347))) (node (node (node (lf 22541129293829) (lf 69827377979451) (lf 22541129293829) (lf 22541129293829)) (node (lf 125905692598437) (lf 3482023) (lf 125905692598437) (lf 125905692598437)) (lf 69823216607263) (lf 53332555817037)) (node (node (lf 9887797121270329483268) (lf 141304358904001) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1351104630041640972) (lf 13490512007) (lf 141302345474257)) (node (node (lf 936845489248239752) (lf 3424537) (lf 936845489248239752) (lf 936845489248239752)) (lf 483381) (lf 14027415695) (lf 1080990369708572840)) (node (node (lf 50029859659787) (lf 3260741) (lf 50029859659787) (lf 50029859659787)) (lf 136901614297257) (lf 9003002018649834291348) (lf 1974385)))) (node (node (node (node (lf 2483200005) (lf 66528306045013) (lf 2483200005) (lf 2483200005)) (node (lf 14832328845) (lf 3539277) (lf 14832328845) (lf 14832328845)) (lf 11585104751532957843482) (lf 123709622509769)) (node (node (lf 92919001325701) (lf 1711436586065756268) (lf 92919001325701) (lf 92919001325701)) (node (lf 1035927981531652230) (lf 3162491) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 9371810785588751483038) (lf 139103053717709)) (node (node (lf 25839664226315) (lf 3219847) (lf 25839664226315) (lf 25839664226315)) (lf 11142328850567594852390) (lf 14564270277) (lf 7852564549)) (node (node (lf 47830836387863) (lf 3309863) (lf 47830836387863) (lf 47830836387863)) (lf 4228325431) (lf 15101206733) (lf 1126030764498567338))) (node (node (node (lf 1543577607) (lf 13798732086115580952630) (lf 1543577607) (lf 1543577607)) (node (lf 52231030431759) (lf 3318163) (lf 52231030431759) (lf 52231030431759)) (lf 2072763) (lf 9150593986187843240136)) (node (node (lf 2885787659) (lf 69827243663423) (lf 2885787659) (lf 2885787659)) (node (lf 11342749833) (lf 3539327) (lf 11342749833) (lf 11342749833)) (lf 1153027620231119024) (lf 140202833862875)) (node (node (lf 11745239183) (lf 3178761) (lf 11745239183) (lf 11745239183)) (lf 8781505959783715618958) (lf 14698504331) (lf 13208400242012120989734)) (node (node (lf 963870386419851398) (lf 3359023) (lf 963870386419851398) (lf 963870386419851398)) (lf 12282290327) (lf 123709085524113) (lf 68726792233005))) (node (node (node (lf 11208417415) (lf 206716307161144) (lf 11208417415) (lf 11208417415)) (node (lf 8191210140077751713934) (lf 3506535) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 35738356211759) (lf 14967087323)) (node (node (lf 7453250302387237781643) (lf 9445881521099733975230) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96218878664843) (lf 1026932878649892996) (lf 1843297)) (node (node (lf 149534722326536) (lf 3178773) (lf 149534722326536) (lf 149534722326536)) (lf 132504104607917) (lf 121509793849541) (lf 16712081637)) (node (node (lf 119307280507017) (lf 3359035) (lf 119307280507017) (lf 119307280507017)) (lf 66524279119897) (lf 5704818709) (lf 132507192058031))) (node (node (node (lf 40134925950981) (lf 13946306041455445885018) (lf 40134925950981) (lf 40134925950981)) (node (lf 1026919682631049348) (lf 3228021) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 106115691372719) (lf 68725987057749)) (node (node (lf 11610988683) (lf 141304224751809) (lf 11610988683) (lf 11610988683)) (lf 11068532857727317475340) (lf 1035945575462789254) (lf 1153045214564942040)) (node (node (lf 1243039678253408260) (lf 3162395) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 1532085) (lf 16040681671) (lf 1925227)) (node (node (lf 1270064574955216906) (lf 3211591) (lf 1270064574955216906) (lf 1270064574955216906)) (lf 136902151184565) (lf 6376054807) (lf 202317723713644))))) (node (node (node (node (node (lf 1138821) (lf 16175194289) (lf 1138821) (lf 1138821)) (node (lf 14698143899) (lf 3424585) (lf 14698143899) (lf 14698143899)) (lf 136902151184537) (lf 14967054551)) (node (node (lf 79791760533807327459983364) (lf 140204713140411) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239321546759) (lf 3252619) (lf 30239321546759) (lf 30239321546759)) (lf 140200686117023) (lf 139103322218715)) (node (node (lf 112709673787525) (lf 141303956250817) (lf 112709673787525) (lf 112709673787525)) (lf 792728653582860428) (lf 1477220814650114056) (lf 876645)) (node (node (lf 14295441557) (lf 3359007) (lf 14295441557) (lf 14295441557)) (lf 3825639445) (lf 16040845511) (lf 7449960491))) (node (node (node (lf 10000343173) (lf 139104933028069) (lf 10000343173) (lf 10000343173)) (node (lf 120956615032972) (lf 3293523) (lf 120956615032972) (lf 120956615032972)) (lf 12819325099) (lf 136903762043033)) (node (node (lf 110512261177481) (lf 17249050875) (lf 110512261177481) (lf 110512261177481)) (node (lf 31338833158153) (lf 3342715) (lf 31338833158153) (lf 31338833158153)) (lf 175926223028280) (lf 1826911)) (node (node (lf 25840603750407) (lf 3293443) (lf 25840603750407) (lf 25840603750407)) (lf 105015240155303) (lf 1663051) (lf 1876165)) (node (node (lf 10256777044239291965446) (lf 3506473) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 3691307031) (lf 14027399313) (lf 68726792478765))) (node (node (node (lf 4764852231) (lf 136905775308983) (lf 4764852231) (lf 4764852231)) (node (lf 87421577519247) (lf 3490145) (lf 87421577519247) (lf 87421577519247)) (lf 16980123821) (lf 1794139)) (node (node (lf 5033517067) (lf 14093884496544902529086) (lf 5033517067) (lf 5033517067)) (node (lf 32438747504683) (lf 1409068) (lf 32438747504683) (lf 32438747504683)) (lf 55530505150469) (lf 17114603743)) (node (node (lf 10671480967) (lf 3244301) (lf 10671480967) (lf 10671480967)) (lf 132503030849709) (lf 59929625469003) (lf 16577847527)) (node (node (lf 31337759285257) (lf 3162419) (lf 31337759285257) (lf 31337759285257)) (lf 35737953558569) (lf 745559) (lf 62129856897071))) (node (node (node (lf 13745036271623) (lf 16712114393) (lf 13745036271623) (lf 13745036271623)) (node (lf 55528894308389) (lf 3244399) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956063) (lf 16846151899)) (node (node (lf 24740152582149) (lf 141304359002353) (lf 24740152582149) (lf 24740152582149)) (lf 1053944578930204810) (lf 47833655336967) (lf 23623114846)) (node (node (lf 97316510998665) (lf 3326229) (lf 97316510998665) (lf 97316510998665)) (lf 132504104607889) (lf 8117504253868195217548) (lf 15369576617)) (node (node (lf 972861642219094152) (lf 3440961) (lf 972861642219094152) (lf 972861642219094152)) (lf 94298575369917379513745432) (lf 14564368533) (lf 140203773485231)))) (node (node (node (node (lf 872488965) (lf 16174948529) (lf 872488965) (lf 872488965)) (node (lf 120407194820747) (lf 3195211) (lf 120407194820747) (lf 120407194820747)) (lf 9150449853405299277976) (lf 14967038151)) (node (node (lf 110510650499207) (lf 1144052860663316666) (lf 110510650499207) (lf 110510650499207)) (node (lf 10847144912193109417990) (lf 3375481) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 105015642808479) (lf 16980353243)) (node (node (lf 11610988677) (lf 9482770506747171700928) (lf 11610988677) (lf 11610988677)) (lf 34637770743823) (lf 13490512069) (lf 1925349)) (node (node (lf 12147925125) (lf 3178789) (lf 12147925125) (lf 12147925125)) (lf 7852171285) (lf 1071978771065159878) (lf 109412288176133265261412394))) (node (node (node (lf 11074117765) (lf 1117027413064843444) (lf 11074117765) (lf 11074117765)) (node (lf 52228882915351) (lf 3539287) (lf 52228882915351) (lf 52228882915351)) (lf 16845856939) (lf 136903762026697)) (node (node (lf 7379454313395251101828) (lf 17249050845) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1333096278779019272) (lf 3441021) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 21475369016) (lf 53332690001951)) (node (node (lf 96216999387275) (lf 3416479) (lf 96216999387275) (lf 96216999387275)) (lf 131403384971431) (lf 58829979607051) (lf 1892455)) (node (node (lf 100615582834823) (lf 3309867) (lf 100615582834823) (lf 100615582834823)) (lf 12819308727) (lf 123709085556937) (lf 62129722662957))) (node (node (node (lf 9597689991) (lf 1117028512710705334) (lf 9597689991) (lf 9597689991)) (node (lf 122608365592731) (lf 3195235) (lf 122608365592731) (lf 122608365592731)) (lf 2072757) (lf 6376087627)) (node (node (lf 13624254603) (lf 141304358985919) (lf 13624254603) (lf 13624254603)) (node (lf 58827831877675) (lf 1671244) (lf 58827831877675) (lf 58827831877675)) (lf 125907840344261) (lf 14967070879)) (node (node (lf 1187857) (lf 3326223) (lf 1187857) (lf 1187857)) (lf 106114751783057) (lf 51132458639373) (lf 15503777959)) (node (node (lf 10330428896601853558792) (lf 3309875) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524279136297) (lf 1794263) (lf 13503584177088541573222))) (node (node (node (lf 40133852209159) (lf 2056315) (lf 40133852209159) (lf 40133852209159)) (node (lf 10773348927599370608644) (lf 3408241) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 34638307647519) (lf 16846119067)) (node (node (lf 9887652990688889487364) (lf 141304358969569) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 59926403964965) (lf 1468229559387742214) (lf 141302345490649)) (node (node (lf 7674638247921714299016) (lf 3326231) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827497320592) (lf 990906280989720716) (lf 16711753897)) (node (node (lf 972878684850651272) (lf 3547567) (lf 972878684850651272) (lf 972878684850651272)) (lf 106115288719513) (lf 16443416773) (lf 16040911023)))) (node (node (node (node (lf 1409392645) (lf 68727597867109) (lf 1409392645) (lf 1409392645)) (node (lf 1269909) (lf 3391821) (lf 1269909) (lf 1269909)) (lf 3959775259) (lf 14430036119)) (node (node (lf 84122371432581) (lf 68727732084829) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035927981531660455) (lf 3473785) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 7084410014100092207262) (lf 139103322218701)) (node (node (lf 7527046280383705464964) (lf 3162371) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 61026049777679) (lf 119310502125705) (lf 7852630117)) (node (node (lf 1237015) (lf 3162407) (lf 1237015) (lf 1237015)) (lf 2007221) (lf 1071978771065127054) (lf 16846250187))) (node (node (node (lf 7231862348606289805445) (lf 69827109511255) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 34636696838159) (lf 3211615) (lf 34636696838159) (lf 34636696838159)) (lf 16980123835) (lf 123709622395033)) (node (node (lf 1138699) (lf 69827243729007) (lf 1138699) (lf 1138699)) (node (lf 97318121824393) (lf 3359103) (lf 97318121824393) (lf 97318121824393)) (lf 12953526449) (lf 12913153249393756520478)) (node (node (lf 9731956871) (lf 3514795) (lf 9731956871) (lf 9731956871)) (lf 8781505959783715651750) (lf 13758980235) (lf 7986798663)) (node (node (lf 118208171532423) (lf 3457325) (lf 118208171532423) (lf 118208171532423)) (lf 12819292327) (lf 123709085556881) (lf 68726792429645))) (node (node (node (lf 10134610055) (lf 206716307161204) (lf 10134610055) (lf 10134610055)) (node (lf 999903581552459926) (lf 3342691) (lf 999903581552459926) (lf 999903581552459926)) (lf 35738356244527) (lf 6107521051)) (node (node (lf 11476885643) (lf 140204310388959) (lf 11476885643) (lf 11476885643)) (node (lf 10994736881380184383498) (lf 2064508) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 125908377247941) (lf 140202699579551)) (node (node (lf 1224988445433233416) (lf 3457297) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 97318390276241) (lf 12249124496039062568972) (lf 16711999689)) (node (node (lf 101715094462613) (lf 3178809) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023605) (lf 7852499029) (lf 132507192090799))) (node (node (node (lf 40133315338245) (lf 68727732002907) (lf 40133315338245) (lf 40133315338245)) (node (lf 99517145063557) (lf 3506545) (lf 99517145063557) (lf 99517145063557)) (lf 106115691405487) (lf 68725987057755)) (node (node (lf 9731940491) (lf 141304358772929) (lf 9731940491) (lf 9731940491)) (lf 1351139264859291684) (lf 15503909063) (lf 141302345441489)) (node (node (lf 1220629) (lf 3473689) (lf 1220629) (lf 1220629)) (lf 483383) (lf 16040845521) (lf 1117019166727536808)) (node (node (lf 50031738740763) (lf 3293509) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297241) (lf 1761367) (lf 202317723713644)))) (node (node (node (node (lf 4630683653) (lf 66528306044981) (lf 4630683653) (lf 4630683653)) (node (lf 1810587) (lf 3162451) (lf 1810587) (lf 1810587)) (lf 1564859) (lf 136904298930391)) (node (node (lf 110511187370117) (lf 1711436586065756252) (lf 110511187370117) (lf 110511187370117)) (node (lf 1384489) (lf 3187075) (lf 1384489) (lf 1384489)) (lf 9371810785588483047582) (lf 14832804045)) (node (node (lf 17043571204103) (lf 3227907) (lf 17043571204103) (lf 17043571204103)) (lf 11142328842320922066958) (lf 13490495625) (lf 7852564517)) (node (node (lf 30238650327047) (lf 3326247) (lf 30238650327047) (lf 30238650327047)) (lf 3825655847) (lf 16174948557) (lf 68727060930667))) (node (node (node (lf 2617319431) (lf 140204444672231) (lf 2617319431) (lf 2617319431)) (node (lf 10551816850382935736334) (lf 3375457) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 12953493677) (lf 8265118743802991411352)) (node (node (lf 5033271307) (lf 69827243532351) (lf 5033271307) (lf 5033271307)) (node (lf 12416589993) (lf 1179664) (lf 12416589993) (lf 12416589993)) (lf 1613893) (lf 123710025195679)) (node (node (lf 96217938911371) (lf 3211529) (lf 96217938911371) (lf 96217938911371)) (lf 8781505959233624260750) (lf 15772246155) (lf 1958119)) (node (node (lf 1253401) (lf 3408175) (lf 1253401) (lf 1253401)) (lf 16577388711) (lf 132505178546321) (lf 1957999))) (node (node (node (lf 13355901063) (lf 206716307144760) (lf 13355901063) (lf 13355901063)) (node (lf 1351717) (lf 3539303) (lf 1351717) (lf 1351717)) (lf 35738356211743) (lf 14832853195)) (node (node (lf 1155085) (lf 9445881521099197104318) (lf 1155085) (lf 1155085)) (lf 129204361732267) (lf 1026937276696404100) (lf 193520556818524)) (node (node (lf 97316511015053) (lf 3195157) (lf 97316511015053) (lf 97316511015053)) (lf 132503030833297) (lf 112713566560397) (lf 16175112393)) (node (node (lf 119309428007063) (lf 3391803) (lf 119309428007063) (lf 119309428007063)) (lf 35737953443865) (lf 7852433429) (lf 17114734831))) (node (node (node (lf 22541666230281) (lf 13946297033705294348346) (lf 22541666230281) (lf 22541666230281)) (node (lf 1368103) (lf 3309941) (lf 1368103) (lf 1368103)) (lf 106115691372703) (lf 68725987057741)) (node (node (lf 13758472331) (lf 141304224686305) (lf 13758472331) (lf 13758472331)) (lf 1351139264859242508) (lf 1646665) (lf 1153045214564942032)) (node (node (lf 10182981059645284720644) (lf 3244315) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 1532087) (lf 13624729743) (lf 7449976939)) (node (node (lf 1270064576834289691) (lf 3260743) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 101716973658265) (lf 7986667591) (lf 24696987758))))))
set_option maxRecDepth 524288 in
private def p700635 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe025c6c25704b204cc0dd4b838ce61a7c5c68acf070e0e3c3de8b8297f32b440bb80df03e22d6c56b82270ce602ec00b8ac1177a03c407783110f7a08a460885e10ba2191c5fc8413046a0804371897d14822464497895d155605ec60ac38f11492fe65fc8c13870e0e3c5c1c4a917062292608c1e903de01440de48ed91da2b52607c7b3095627944978aab1142229420d8bf78cb22dc25f0c17701be07c420f8381070611545658b5b15ae089c33980bb002e2f842e585cf0d4a150c0788945128e2464490897d12c206042e285df0402106c5efcbdf113d2f860bb80df03e2107c1c0844b158e0e0c22a8ad115962d6c56b82270ce602ec00b8be117ee1744323868d159e1ef45fc8c0d9802301c5fa8ad498171b8c604ca47126e27ac2554c0787c630162548c0393d624dc52386e8980308bc0e18bff89522ff637189eb17f729245234bf982f6257448c897d0402106c5ef88a097ef08a40bb80df03e2107c1c0844b158e0e0c22a8b5b15ae089c33980bb002e174c2f0869f03022b3c4ae87bd1232245c4be8003007206f40f48ac103322fd456a83e3095227944978aab1142106c32c820097eb2fac5698bf395c22fc62558bef94e62fb653a89e897d72c9c3b58ac507be2fa62558be783a22f964f38be3952a25d25f0c17701be07c420f838108962b1c1c1845516b62b5c11386730176005c5c685d10c8e1a340fe8acf12fa1ef448c895d0302177c4528bdf955624bc4f284aa971b174c34f8181159e257448c8b8c97bb1b0c46e8bdb91c21e444484bd995aa2f5e3158bce97ab29e45e9c2af135324e44d44bd192722ad25e7c84717412f360bb81f1088210d41c082270d121a542e88bcb158217dc2248ad7088a2b1c34c8acf0f7a0e6c33988f712161bd425d8ad915a605c40bc8b73155224ec55b88cb0f9204f45644bcb87de06cc5e34bc995722ada0bcc8750cb208044bf89211396288c1bc81790b912f1e31081e8978b24d4539880097872ecc5694bc194de2efe5568aaa977b25144a38919124225f44b08bbb82f605f41ba8bb98b8a08025dbc6890d2a17440dc86c504ad2ed6520892f15562284452841b10362db65b681fa8137026c5664ba388fe12f41b38ad30f662e8c33986a7176720045d8c6df175f29cc5d6ca7514892e8e0f88ba29757237456c4ba595b22dcc5d28b8a96072c0c5554ba9878204ec1294ba797162dca5d2c6a7174704ec12c4ba190da17ac3928830973f11fc0d583ef04ae07a45cec65d0bc22e6e30385d0973306ac5cc808b0266079c3038254973306ac5ca860704ae09541d7812d03ca2e5e04b800a972b06ac0f481e7075e025c129812d00152e4e1e283e116f207924dbc84707ee189c4364311957e2b0c44a84a302ee037c0f882270ce602ec00b80f101de150c17587bd171a24644ae817b02fa0e0c1c3838f0716174c22988a50d4a109420f8aab15621974497893504b227945378a91136e04e456482f7094e11941888ad90ffa2b4c57d88ed11ba237c41f8b918fa62e3e3ae8712971b1ef4568867312fa07ec0fe841b0ca622845c5caab125e290436f4b89807221b43a8875d09fa214438987d30db216b42cb4b8788aa095a5c2c46515912e0e5558aad13c92e062858acc96ff27942534b7d875e0e025bdc3c5078e07bc5bcc0a315892dde44f88a10e2e208a5bac7b110012dce45088a510ea21cc1c78b718bbe2dbe1008b6d83022dae4be8a9f12b92da6436873f0e4a1c4a5b3c3b5075e23725b2c6950ba12d8e5b187010dfe1a1c3154b638d7e1b1431586930e052d8636387f1027a16ac2cb41c18382142a248c843108220fc1c085d116c21c4a245c48b09212d764428b5c8d271a4c34385d096c30e5439385f496bf2a7c4c74b5d8d7a237a5adc44f087a0e025acc1e515812d5e3f3888311b51bb631586ed110a2372315c61f0c552d5646c88e1110e1246248838096a708241134b51898a1304584c003161217225a7c74309f92d36420861a96971bfc38186070d7a18ae31585d0826b04d4097800a96930b4c0928320968f01fc0408acd168b1db45624b438e7e15ac2b787930e4e1c4a59dcb3b15892c86252846315920d4c5904b4186ca1d5440987d3167f1d8438947578ec61d5c38947ed8fce1fb43894b3d93ca12ba59dc76b15a92ce656a8b278ed21dac5934b37902e217a59aca75136d2cce452885f16632aac5568a90890b12145644b2f9482285e5568a16965b04f40b74b2b8fe20cea594ca4915652c9e562808515992c963af87129647204c5694b218fc2204a58fc7530e252c7616282fa963729543854b198fbe204a58bc76f15992c5634285d0962708e43734b1182460562587c7170e3e0bfa586c0031252249a585c6b10dcd2c265128b0794d6248a582c8d915b10fe61f683f907012c0e5568a4096031f5c5644aff90261d843aa87d50e252bf64c38ab9147d10063f08ad887eb10041fa838095f7217c56a4af98c3a18a42e84af788ae129257ac45715912bce2eb882495e314d42b54aef88b21aac0fb82410486010c0d24aed878206b44274295958a0a545644aeb8b3613442c78ae98a6e002a2b8c56d0ae215ba573c5b3099e15ba572c56f0aea15b2571c58f0b2e03542a04ae18f6a200256fc5970b3216842a04add90be215c1d1883c95b7142c280804109dd) (ReplayFast.packedGroup 6 0x305c0fd81fd0356104c32981e90dca0f14623ca4b188b2adc2544c438b92060432cc659071e227a620c6190c22095a61fc3af04ad30f61bc8181083630ee2ef889e98731ba461bc15b186b29145f6ca7512ad2f6e0ad8bc3895e2e165f689568623005c05d8c0115862b2c14c817701be07c4113867315a22b041888b85159e03cc34682eb0ba206b431381e9078a0e442578453174b27ac20f893704ae291c5d1c6a70dc92e1606f8227062219cc568854301d61a94563865d182e06ac5b8c25716df11545b3cc090dd12cf62558ab7927227b2188c5e10d3e2b3c0758ac7182e0fdc0d581e8853305dc06f81f1062210d4220838107361114563844915ae2afc113867315a202ec00b8b3d16de2dc42e785f70d4a150c0788945177a246448b89c7149a000c14c8b6715aa1ba451f8a41127624bc55b8aab174a1ecc3d387b915a61c2c47a8ad90d6205e441a889f1192206c209837896cf05dc0f88445158e112456b82270ce6241c4788ad315b21ecc5c242998332173c1c0867305322b545d18bc3097a0f141f683b5158a01b40e889751266290c37186a70d622b645ed8b6697870d3c1b08ac9158a0f945d3c06d050607441578977134b29d44d24299807219cc42383f1174218345d184bd07860d3c1b0874505312e8e22a847d09022b2456c81270d62091457e86e296e32dbc0bb81f1088a2b1c2248ad7044e19cc56885d10c8e1a3456787bd174e2e8c56a86e9148224bc55588a1114a106c40d8b7096d708045b5817a974f05dc0f8844915ae1114563822716de17443468acf0f7a198432e843508820e043398ad1174e30d43748b6714822b644978aab16e52e9e5d38ad697532e8456a4b6f82ee07c42228ac708922b5c2208435044e19cc56885d30d3e2b3c3de8ba917862e8c56a86e9148224bc55588a1114a106c5b74ba391e22e8a5e1c38115ae19cc61a83f115aa1ba4520892f155622845b9886f08362b645e186a716cd30d633984bd06ce2b4c606cc250dd12ed648c8a1f0b912ea62248ad7088a2b1c34f8acf0f7a10d42208381174f19cc2408ba395b22e163588ba6967b037c1888abf0176005c60080f102ee07c42248ad7088a2b1c3de8543044e10d42208381158611fc1cd867315a22e1435286470cba07f412b897f076624844e58b3d17462b543748a41125e2aac5d2c8a1114a106c40d8378970b05dc0f8844915ae111456387bd044e10d42208381158611fc3398ad10ba62e1459e8ba315aa2ed43744ba383e223c45d24b8588fe07c41d983f104ae2b543538bc30dc6106c594ca471652228259ecad717462b42457cba917410c4655f817701be07c4113867315a2005c565831106f60dfc1cd8b3d15ae1a8422886a3115e1a3c45688b1158e2b3c2e88b85181a1154233823508c62b64564884b11b61efc3f08ad30f6a2ec65d887fc97231f645c84c338fa61c4a606c17703e2089c3398acb170a30342fb8177158206cc4db8ad5172612a44f389eb126624dc5498a47185e05f44ae8919143e1724618c6ab0dc530be2ef885e983b1a9c60e8ad2970b07c456181b9185e115412b82530dae04e45c28ad8985f2b0c0f881b918161a9c09d8254985b28fc615cab9137930a649b8a470dc52cf6565817701be07c411386730176005c44a845305d603bc4a2894718022464490897d138e258459e4c27984e12a260fc13117c302640054b3d967a104c60f4b3d967a0de40c0841b0bbe227c58186e8967b0dd41c3820109521aac5fe4311959605dc06f81f1044e19cc05d801716b62b5c60b8be1078a0e442298411083e0c4459e85cb0b9e1a942a180f1128a251c48c892112fa258410085c50cb20604257838f184f27b45e8889e967b05dc06f81f116b6305c1c8845308220f145638ad71596089c33980bb002e2cf43de8bf9959e1a7c34685d0967b2e0c22f8b3d125e2aac45088a50cb20e3c1008bf786f225fc54389ca970712a460989e5125e2aac4508bf711490c460bb80df03e22d6c56b8abf044e02ec00b8c0101e20c442a181bf17062fae2e585cf0d492f865688acb02ee037c0f88b5b15ae089c33980bb002e2f845fc85cb0b9e1a942a180f1128a24644be89c718022fac209845f183f08d410083790cb20e3c5c5889e97d702ec00b854301e2251448c891700062ef4600817701be07c41138673180e2b540cc817701be07c460b8ac716b62b5c11386730176005c60f87b317d5307e60b8ac716b62b5c6098c1e9803251c4908961128a24644be81fb03fa0dd42e2818097f305dc06f81f1182e2b1c5688b5b15ae2afc11386730176005c5fc81bf17063004209822d08be08d461385d10c8e1a341008acf12fe1ef449089cb06f20e3c5c588a4984f19cc2e9869f159e1ef45e18b2715a92f0e3718a41125e2aac45088a516df196440d8b6e964f2c9c5e14c25975e2002611ca7514e52c9e593876b158a0f7c3718c2183a22f8c5214c0182ee07c4113867315a206fc5c18c010ba21a345678c17181a2b1a60ec6b115b21f7c46f4c0182ee07c4113867316b62b5c60b8ac70d3e2b3c3de8c13183a300460fcc0f17d72fac5694c1d980e2b5260dc7df15a52e0e60b8ac716b62b5c33981f115862e3432e85d10ba61a7c5678b830f7a104c0fd897d123225740c08387071e30664528aab125e2cf260bc44b0872)) (q (ReplayFast.packedGroup 6 0x174434c8acf0d362b5c33980bb002e2b045de80ef0f7a324c561817d15b22dcc555892f13ca2daa0bec7bd002e02ec11588b511e62b4c5b589e5125e2aac0be8c13181d324e5cc81ad178e095c1c88c8d883e0e025e8c22b02ee037c0f882270d322b3c34d8ad70ce62b2c05d8017191a324c56987b117a22b645b98aab125e279464b846709552f661f18bd8992f02ec0fd4bd1845605dc06f81f1044e1a64567869b15ae324c56987b10d2a1a242e885f70ce602ec00b8c9719322b541f18b8308aa117c64d8c3d10662294598885a970712a45c189ed17a231e264cc62b1082325464d8b7d8722107c5be4c97845605dc06f81f1044e1a5434485d10d861a64567869b15ae324c56987b10ce602ec00b8ac3180203bc0fd89e5125e2aac45288a1071e21bc607845518822372649c22b157e17040bb80df03e2089c34a86890ba217dc34c8acf0d362b5c33980bb002e325c56a83e31932327456c8467095227944978aab16e61ef45638c170736324a64ec22b0b8205dc06f81f1044e1a5434485d10bee1a64567869b15ae19cc05d80170d861c0457c860b159a326c22a84a913ca279c49789331556281c63c8b830aa21ef4563835f02ea01942854c9b8d8623742128bdc993308ac0bb80df03e2089c34c8acf0d362b5c34a86890ba219cc05d80171586300436280ef0e021ef4306825708aa12a45c189e5083624bc55588a0992f17040bb81f1044e1a5434485d10c561b043804c9597420e5c4364c93987a309a648c9e3191f2ae44c34c8d845605dc06f81f1157e089c34c8acf0d362b5c34a86890ba219cc56580bb002e2b045de862101de0bac3de8c8d0e0217045698c8f15862dac4f2892f155622941c78c0f16e605f2647c1ad03ce059412a4c8d95ae2b2c0bb86c50d86184c5618ad9178e119c1e28391170610442294c6d840231b42e44c8b958a0a445644c898aa2142a5fbc5dd0a162fda638cb5b089e31c2643c28306352eee43688ab11b5247e48b891f123224844ae897f1775321648f80029907056c640cb85094911ee23d848107012bee3b48afa98ff1f8c4094c7986ee31e2635c003040231ac48f4c7d8faa1f6c3894b2595a62b3440987d50fb62c9261bcc370dcd31ee21a844107012616496898492fb28d43414413950e288a0bec41308be196448c895d02f605f41c785c5114a227c10087a5130a22044968aa68cb325f44e382010cb20de263cc41b187a227a63bc7e109160cda63ac2df16431d843aa871292eb2d0456283df00da07444ba893313ce2c82639c5330ad531c64218b5498c331840c04c6998d22b32637cad318af0f8c1ef8b3a984f119c0bc8c2698670f7c62b47d98fb230ca636ca2318d72a1c4bf4c698ed22b52633c94501e1315661e885e8b7f16fc5664b818ede2e02627cb171589310e4e383789773104c1bc89c713962464490895d12fe2ee40c042998bbe08c63748b03114908ae5688299045608c261ec38f0bbe06044ae8919138e287c1bc81f70b9108ae00b80bb02ee037c0f88227189e1114563843508820e040758acf18aa2b0c3398ad70d3e1a342e88c670bee0e6c3748a41148629144978933126a2aac4ba89570456019c0018917123e248c48c8921124a25744bf8a25188617142ef8c69040108ae0ad811f0456000c0e8891712460e1c48c892512ba273461e4c698836227a633c17715820fbc0d981e503d2019430586e91486291449989351346255c56083ef02b6047c09180031592245c23e89190786257413f829102f62b141c582ac98ab05dc06f81f1044e111456380eb159e1a7c34685d10bee10d422083810736313c56b86730176005c23f8b9f03722b0412b82530d4e1b5c08c8ad902f21b945208a45125e24d45558957113e0e3c2ef815b167f060403389630fbf2c1c00142a98da61f7c2c7423195a205dc06f81f1044e0a6456582a9167e19cc3748a47126e27ac25784ab038e08c462a4b1f8ebe2c7a632c5c912ba2a7c50f4b3f85522b44565817701be07c411386730176005c63247dd8fba1f5c59f4c6598062daa631c1e7076607ba5b5cb6b095e12ac2e281f7070e0e740be8c6186f2317e4ae8c5d953e271a62dc7dd0fae1c4a5b5c4af09560e1c2098b6a98b302a45624c578ed62b1262ac15b12ae24d44f48a45095608d437242a995a22b2c0bb80df03e2089c14c8c4f055202ec3398c0303f52fde3b48acc83f712bc25583c907aa104c5fb81fa989b11541dc8c4d04a9314e5c284aa98a312bc188cbef10010aa618882a8989f11443518ac701d62b3a61fc3e30d492e960cb81d08d4b1ba4329ca47126e27ac25742a9802e02ec6008ac315960a640bb80df03e2089c3398ad11582194c15483c507221a9456780f30d1a0bac2e88453095e06b45d246a58a8603ac3528ac70cba305c0d58c3e85532b4414c865315822b0c0bb80df03e2089c1548acf0d1a17440d681e903ca181c032825704aa1154626c119189712ac624cb8502b50aa656882990ca62b04561817701be07c411386730176005c2a180eb0d4a2b1c2e786470cba305c0fe81ab12fa25fc0f481e504ae2464490863d00ca123c4ae891f0dd202a4564817b0006290c5628387071624cc14189a30551194e5608ac302ee037c0f882270ce602ec00b85d30bc21a7c0be8acf12ba03ac48c8ac712fa) (q (ReplayFast.packedGroup 6 0x87c5658b5b182e2b1c43c88d7192a183430385eb04ad235e62086190c2217ae20f8499027209520becad5043e22d43398387078a005c0bb8ac102f625744b289191252245c4e38a1f14fe17ac323865d0cbe1a343478acf15ae235c0d581e504aa022c0be48d795822b541c38acb02f2005c0bb80df182e2b1c07287bd000600e446b863b159a1ba45208a43125e24cc5558a07114a177c41185c90e3a139c28048d796f6235c22d8378970709640b5841f0696126246bc3c503de2dec04b8379001621d44b9812d058a03722f5c9dd11ae174400485e10bd62e54436874110a12dc62f086a117412dbe1e283e307c22b045628b93014606b40f78b278bc2174246bc9dd0ba217840f481ef03522e5a37acad915860f14565821f0dea0f8c0e18ad511ae124c4218b27192a17845b785d10cba198446e4b6f89261b5c0dc8256964f1a8434788ad0ba21b5c46e48d7837e087c5688b5b182e2b1c46b88790cba1a345c68acf08aa2fd243cc8790ba22bd634f8ace91af19cc36b8841192a18345b8487995ae06fc3398ad10a861ef45f58b2717ea1a9c22a8b8c8deb2b645618673070e0f145688acb002e05dc560817b12ba259448c8929122e271c54e8a7f0dea214c5c983e1035a2b1405181ef0bc2174432e866116de2bb237ac177078a2b6410f8ac11706305c5638b5b15ae19cc1c38ad513ba1bd42e886470cba1a3456787bd15e91bd656a8177078a2b6410f8ac11706305c5638b5b15ae19cc1c381790bc21a7c0f481ef16f6325456781a901460de441f87bd17120a6c0b481650dea21e422a845704b22b2446b833c90f312ac4b989e510f22e664978b9897132b5c0bb83c515b22b045c18673070e2b4400b80df0a8603943de8beb000600e40fd8b890ba2191c32e8af5973224bc4f284ab08aa0e7412c837902722bd25ccc9b31556228445285df10461c1c38f888108320bda5c4c7bd15aa2b0433983c50bc217ac0f78b7b014a058c1bc8b8908aa105412c88a1171f1a9c5c54b8997e62e245694b83973206ac24981e904ae178436885d095db237446f874715d9277631381ad03d125ce450841d15522ae44ee46f5858a0b1c5648495066908b64de8ab914d908ae273850883f705c40ba817d825a2e5a0bcc01702ee037c0f880bb045605e411386730d121a6c34c8695088a31ec2e88ad7159e2b1c1cd8bcb0bee03ac3de8ac1157e05f45618c3d03f62e0c25d86f5114a05d45558065125e25cc5c7822d17992e3e032822f03a12e0e0bb81f1044e1a2434d844118f61a542e8891f15aa2b5c34c8acf088a2b1c3de8673166508b611681d096db0d3c1b38ac915a62cfe3e487f8923f18ac1f88bce83f707c40bb822718f61a5434485d117962b040fd890909761bd456a817502e20f940278c1f158907ee1e281f102ee089c63d86950d1217445e58ac108821a6c5eb8ad507ca2b141b085ab02ea05c40468c1e82fb11fc5db4179923e05dc0f8822b159605f40fd8b6d15aa2e0c05d801701be089c33986890d361a6434a8ad7159e174407585f7158e305c1cd8179187a309c56c88f315a61ec460c417982ee037c0f8817d0456089c34c8acf01d62b1c60b839b0d121a542e885f70d362b5c0fd86eb0ce6247c5658b6d15aa2e0c05d8017158606e45db825508aa124c08c84a915b227940bc892f1556227c1c785df167e320a48fc17703e208ac565817d03f62db456a8b830176005c06f8ac1123e000c11386890d321a543798acf0ba203ac5638c170366318c5e38065075e2edc56184af023e31225c1c0df078a0f8c56082270d121a6434a86f3159e17440f480eb03662dce60b8ac696db05f4565822b03f6241456988ef15b223ec56b80bb03e2005c0bb80df044e19cc34c8acf01d61ec45638b73182e2aac1cd892f13ca12bc255838717712dae3a88b8e968f056c1908c2b12a11f76569881315921f745624979949225e24c1ca3d130507ee5a38ac303f605f4565822b017607c400b817701be089c33986890d361a6434a85d115ae2b3c2fb80eb158e112c60b839b187a2dac56c8c27078a2f625b5c17701be07c40be822b044e1a6456780eb158e305c22586950d1217442fb869b15ae19cc5a38ac303f62b2c05d80171932212c64d8ad508aa122c1f18ac91706048c3d8865919052d1e0fd817d159608ac05d81f1002e05dc06f82270ce61a2434d86990d2a174456b8acf0d8a03ac5638c17176e11542498ad9095627944978aab16e61ec46268659968e2b4a20dc5bb159907ee0be8acb045602ec0f8801702ee037c560891f0006089c344869b0d321a542e88acf0c4203ac5638c170366318c5e38065078a0ed41d78bb719362b0c56c811f08ce320a0becacb045602ec0f8801702ee037c11386730d121a6c34a85d115ae17dc5e8817d03f6106c56c84670cb20f2461e817917bd1966115817701be07c411386950d1217442fb8699159e1a6c56b86730176005c5c184a90f7a279456380ef125e305c4a28aab0736246463c8658883705dc0f882270d2a1a242e885f70d322b3c34d8ad70ce623bc4798ad515a60f8c3d88b8308be30f460c41fb845605dc06f81f1044e1a64567869b15ae19cc05d8017180203bc3de841b155624bc4f281fa88372294450838f0bbe106c5b6417d82ee037c0f8822b157e089c37586950d12) (ReplayFast.packedGroup 6 0x19cc1c383c502f2005c0bb817b0d421a8c347895d159e174448c80e301d61ba448b89c7158e28fc5218a4500060de449d8933126a261c503895714e62fac5d08acd015218940f58bd9032e2b0c08f823e974301ac5c3cc89100122a65608673070e0f140bc801702ee05ec35086a30d1e257456785d11232038c31389dd0dd2245c5618a3f00062e1c454811f12762e825e8c38717a110062008ac897a319cc00b817b0d462574567891901c6245c5268bd1000521064208ad893af1d543b0871306b21f5c16f833705660c1a37ac3eb06f231744eb469f95a20a7c5608673070e0f1400b817702f6257448c89c70dea1a7c34685d10dd229145238935126e255c4f58be107960de42558beb88aa116422d8ac315b206b436b825b03ca0464032815a97c30e1c00b817b12be24744ec83eb073a12aa5efc06b0a12011c0ad46f5870e005c0bd895d1232271c48b8ad1158219cc1e28177159e038c0758003158e1bd456a8bdf07962b0c1bc845916cd1bd65688acf15ae19cc1c3876f159a01ac37a4bdf97d62f642f0863d01522f5e5eb81e497b307a45ebc1ab182d2f463b087550eda1c4c566877d00d61ba45218933140e142428584e909861c2a0bfc099159605fc5624bcd9792278a5e5c15b177b30d43724bb992ba259448c8929138e29fc20a4b899712257220ac41506f12aae2cf85350ad105fe1f08ad5078e2b045688387078a05e400b817702f6257448c8917138e0de455586a10d461a3c56785d101c6189c001806913ba2b0c22c811f170e056c0bf8b77991e2542555c387078e005c0bd895d1232271c1bc8965125229fc1f08ad10ce62b5c37484159482291c4978937155627ac255841518762dda5dbc4ab192208fa5d7c7590ede1d943898acd0efa1ba45218a45126624d45038a73170214243ff88010e661ebc38584cb149a2a7c4f845c386f224b44e8417f8482090c0218003122e246c48c891d12ba25ac0bf85c303492e864c3824297331efc3ff4b978ce61ba25cac6af0172090a5c8cb9110252c661af8b18971b000c4a28b89953e245a454c45508ce118c56c8ac910822d5c4368b691152236a5c3c6a70d622b64420886d115223643f28b68970705fc4ae8919122e25a44e38a1f00060de422c81a116e3261c577c93b16e1068622c81a115de17225bdc5fd03492dc64f184aa83431abc0d0824096df1ba4593cbaf0ff92bf63ff8a9d975e1ba20fdc1fb011605d24dbca43148a24cc49a8a0714e626265c085511001211e16f8ac88deb1dac3ac876f0eca2b4c56687130f621df43748a43148a24cc49a8a0714e62e0428487f70bba130c399863f83021c2c4ae8a9f149902665658ad101321bd41e481c307c62b541ef8ac5108e06fc33983c502f226dc2e7868f10f22b6431f8ad70ce632544218988936f2b2c56886f507c62b5433989b718662b4c3748a45126a29cc3518acf08a22b8456349b79596026437a8a9d06fe0dec56883c903860f8c56a83df158a211c2e881c70ce60e1c1e28beb179e150c3118acd08a62afc0bc801701be0bac1ab80f5128a251c48c8921122e271c4b08379030211642ee89b702fa05ac08c823f15fa1ba24dbc0b7136e000a54ec3e315aa0f7c5628b5b15a219cc4c48ad6936f1ba451f8a43127624cc4c38a07047e011c2814989982e2b1c4b9c76b15a6235e3d98c0c90f31ac423386e315fa0902423c673070e05e400b85d30d3e0604567895d12c21dac48c892115a6271c4a383790dd2116451f8bf3127603bc4c380b9047d1bd61c3801702f62584490894712ba24644e38917157e2b045688acb013208a4339817902ee037c4b988470d62119c37a868d0d1e2b3c56b887906f60dfc1cd845306f20bac43a80ef017202f4121841d13122ab44ef487982f2005c60b8ac70dc6039451f80031276261c121804304811bd656083c502ee1bd446b837b0bc22dc41e081e88deb0e1c00b817b12c224844a3895d1232271c55f8ac1078a05dc37a862703d207bc5bd81b10c32025c1bc887910d925ce5658229078a2b541f083cb17262b141bc80a3082207bc2f0860d0ba218f434785a702ea05b41ab805708a60dec0de48478132211c56848d78ba2189c0d981e890f3002c20880b7070203c4415854317d5211e56c8387002e05ec4b08921128e2afc56082290ce60f140bb88470c8e1974346868f0cc22b3c56b887906f60dfc421845311ba0bac1dc80ef03ca02dc457c08b172d21e64298387002e05ec4b2892914fe257448c8a9d182e2b1c3de86e917322902423c8470d422d6c45889b70ba1211e42385d10dea17844218c94908f189c4208c948deb2c9c60845eb93ba2b0204ccabf1586026437a41338266002a0bec08d17c1026645a8673070e2b2c0bc801702ee037c10f809907c60f841e58b6f158205ec562865d0d1a1a3c5c9895d01462b3c56b81ab12322e0c60b89c702722b1c1bc8ac90f7a116c43a82c712e5026610f88b5078a2b4456580df15aa05f40df81c307be2b1404c85cd0b9e197434785eb10f218fe3b7863e8bd72e3420f849902720d2c12a816b00a206ea04cc21f159617ac04c86a10d46114445885d1159e2b1c0dc884710da2fd43038b8681330dfc1bd845306ae21e42f085d10372181c12b8255076e04b4099800b04e60264161487986f632541dd88ae8bd7)))) (q (q (ReplayFast.packedGroup 6 0x2b5400583e1013a2b123b7c387023e056c4ab8935148a30ea025c0a301d62b1c071809915a22b2c0bc801701be315c02541a191ba0de2025c065070e05dc560817b12ba246448b89c7143e000c01c81a1158a02a404e8acd00160fac561817f023e30ec51f8a43127624cc4c38a07048608fc35786ab0096307c2e441a1870e05ec4ae8919143e271c4b48ac1078a05dc1f083c715aa1da4561811f02b625444aa893b1266261c5038bf703411da64ee8227040e305c2e881ab0c6607a207acad30ed22b32051cb2b1596028c1ef8ac503862afc06f80f5159e16844db8ac9157e2b3c2d0876e936f0d2c59640f595962b4455f80a301ea2cac62b8ad307be2b141f18ad5038e0f245c18ac3070e005c4db8c3b8dd21b9c2ec86750d5e30ce63281809713000c5c4818097072b445c18ad2826704b40994b83870e005c06f8b82984f1fa45644b83827605ac1ab834b16b62b1c56487b517061efc3fe8a73126a27a452284ab0dd2115c2ec8c60981f317c0c04b83981e12ac22a846515b21b645c14c0f93d227ac49a893714e6291c3fe86e70f921a9c56c84931707210c470498d92722632495c003125a24aa595cabf1596028c1ef8ac502fa026406f8b2b159e168429b856a96572b2c5688099157e028c07a8c5715a60f7c56281c703862e0c5618abf02fa04c40538acd02f205dc06f8c0f02d2089c06c80d708a22b1c3da8c2708aa119c2318ad916562b22613c4ab13c6279c4f489eb127624cc49a8937130e281c5398a4704821ff437486a70f7e153c5c68598981f2afc0be8131014e2b34607835706962b1c6138ac8981f2afc0be80a7159a04c46078451158d1fae3f58ad8981f05e43da8c271592303c3df87f10ffa2b6453686b108ce24ec4c38240981f303c22a833d05222d6a613c7b508c6303c3df87fd14e229cc4998935140e2914374854f0a15247648e89fc981f05e425589e313ce27ac49d8933126e261c5038a4704821ba4353854f0b2e2e36271850297070f7c562817d02ee037c1f54aef891e0e024c4c3790e162734497ca6b14a51dbe55f8179002e037c5f58ac308c612ac4f1893b130e08fc05c8127082b2e3407840f593122bbc5698ad101462b2c56b83df158a0f8c56a81c707920e1c3b78acd170602f45628ad5002e105433e818112c2258c4908925128e264407a87b3100229bc538892f126626cc50382f717021c84136441595aa005c3748973082a03d25c1c01701e2251c4908961030217642ee86e9148a142c504c935141126265778ad315a22b2c56b80a307be2b140e383e30cfe1ba4522893514e6290c4998a0713122b52534c92514d12c1e24a86d904b52bbe5658c57014523760018b07139922a619d8ac891130f040dd43eb8406089a051c099159622a41f58abf15a22bbc5628c0f15a20f145608acf184e028c1c38179002e05dc06f81ef03ca18344448ad507962b0c0bb88dd044e10f42e882130ba602dc5c14c278146037c52a4c1986962f82444c7590eca18cc43388890e25303e55f8177078a2b046078ac3002e0e1c60c48db91b62b6246ec647032e22540bb817b044e2d6c4b086690cde0f041dc892111ba28d456c88790bb21a0a52ac5a117d5249e4938a3d14a930660bd845112ba2b1c48c8bf3138e05fa577cabf070e2bbc60c8ac1157e005c45780b702f603c44b08a87128d2bbe5778c1987c22b5456083c502ee037c0f786270c66219c2e888b30cde089a5c3c933140e142a577cac1115e02dc60c8ac3078e0e1c0bc801715de2b0403280a5159a1ba45218a45126624d45038a73170d2bc631988290be9137639384dc937b2bc456743eb95a622a455f80991596037c1f58acf0b7226f456283651686204a4decacb07c22b5406f85b90ad62b041e28177137a2dac0f78539115d0fae56983eb157d304e4eb8ac8937b189c609440188ce118c20043eb98322b0c5608387078a2b440bc801702ee037c0bd822712ba257c2118b5b08a2246448e839b158e245c4e389d901ca000c0bf89bd03de07940cb860d07820ee46138ac507d60d94429816b0ed218f406885cd0425309e560838707c22b5431985d10cd219bc46e8ad910f22bbe2ec8b82937b2b0406f80a3115e2b1406889bd15920d4c2d68170937b0de409382c7190e2bbc4de4c1f8bba140a60ccac1078a05dc607c0df181d304e5b5863310ce22262e888891165303e5d08226915302644548ad098032bc43894bf595e21d5a5f5c13b02d92f8609c816a97b3178c01b41a183420de25e8ca95140d22a65658ad715822afc1c383c5002e05dc06f817b12ba258411389191242271c50f894717422b0c0bf84ab13c627ac49d8937130e291c45486e89743108c1018207115e07bc0f28b95835206b40d5800b0ba20e042f18393006d1da63b68769158a0f8456a48a982f2005c33e867f0cee03c45ca85c882ff0e7422c837881332b2c0bf88a9013129f61a0833d06760a4416d838091532b440e38c6f0ce61ba4522893514e6290c4998a0707be2b141f18ad50d46262456742998f7e1ff204ccad1159602640bf81c718de19cc3748a45126a255c0ad83e307920e1c56b8bb9082a02e400b81810d3e0a640794415928a251c48c8921138e29f420a42998f660a6234fc7b1053105fe5688acb013205fc34f8bd115a622a456a83cb1582) (q (ReplayFast.packedGroup 6 0x1545a7475386b22bfa0c9c5910b2e1e4c2a040b583a62f9425640ab815a02cc054824b0156061c0c88193016a002c02a875f0ea609ec3898c7d0b261e6c183880d0e050cfe4ab84631059093619f8ac8815702a405680b3049617344e680aa8497173457c862d016902ce0848924815b02a422885cd009e002c0158025004e17d43158af90c5a2b5456080ad044e092c126844515960f8c09d80b2926b09fc41983c28167013c00580250232019455f80b30b521bfc4798ad913ae24d456440ad8152013c00580270b9a0094055c2270872084a054c0fd015204c449240a981fa02a405680aa90130914121819918d5134e40b88a4815b061c11340ab8012001c05580ac8153305c07e80d909a602a22ddc51f0be9134e2da856a81530dec07e80d1124a00240038bb9015202ae3b680aa815316ec2e68af901b2034406b80fd000e11440c380a90e0617d4269851104f6164c4048306977300240038451015a18b40c38baf89ba17d2492c5c106be05c2228c5a90bca1c0c4828450902324944084b7796ee090a05ac0b5000a02ca228c72508a12e560d38b918b9225ac5508a20924f1c2c493800296f712a45e68b2a933f1a9c37d493588ca320a416c93513d212b2228c39708a220b2496c92d133d2cae46588cd10e221cc58bc837106a24ba574cc8102b9294e231824294a3282454b4347868e2b4a523cbc302b907a60f481ef00a228d6012800a943f024404e800a940f07a456049cd8d921bea497c5c90e1624bc51249878d96237a4b4c8df15b1259639d850892c31ef417f493b850211c41914933858e11ac190492985920c82490c433087e0e0248cc443086e0e041fc82b69023294c385468388fe0fc425e43fb94a21c2a1c3c3fb07010cee23c820504ad0ade23f84bc838f1d543b08c00825b05c40ba812d02f9070e34e868b0ba105fe3588467048505ee0b5881102d9028e049809f0015012e5688acb01460e1c0bc801702f6070c0e3804b158627340ad895112ae24ec49a8987148a08fc374817f0bb2303a0f2c181013324a44b2404b959605ec15b804b15a2028c04c81e515a60f7c56283e315aa071c1c380170676056c61b895512ae24cc49a8a07148a1ba42ec86490302257448c8a1f0b9217e42848b1686770f8c56a81c7070e005c06f80b9067617640c089611242251c51a80f312d2281c4998a4314e21b9c324868313bb1ecc400433b8dd2291c49b89eb095602e41ef8ac507922b3c1c3801702ee037c5958ac913ba2b1c079833b128927761ef8ac507c62b540e38ae8938f13bc00189fd1542246a4b4cacf0302257448c89170006011c2848b9083cb2b2c62b817b9596028c0f28ac3070e05e400b817b12ba24644b489c702fe2e544ee800116e22dea4eecb95070e005c0bd895d1232271c0bf891702f22774001803d176d2e5605c815113b9079656082b701320f140bb80df03c91d362cd8c72867724640a5834108aa245c4e3800306f200e422d8ad90db21fc44708a7d06760cf413882dd05be1d34005871309b600da5c8cacd1707166c5fa4b7b847e090c1d08b7a965b020c0ad469f8b3e31fa0f2c3eb044e07bc0f28205040e2e5215bcad11596028c04c838702f2019434f81c3056e2b0c4e6815b186e25444ab86af0d5624ec49a8987148a08fc374817f0bb227464e885c9125a28a24e6c387002e02e408f8003122e248c48c892512ba27340bf8017030212ac2ec8c02856f2b2c56880990146012c34f8ad107be2b141e48387056e2b1c0328017165a02e40ad8c3712ae24d452286e90bb219240c0895d1232271c50f83790b921ab456c8c4b08aa115c564814b0fe2112c53e4b2d80ca005c06f80f3128a251c48c8921122e258400181810bb21ba45218a45126624d45038957165a056a572c9cd06f10ade07082eb07be2b141e481bf00ca2b3c0a78387002e037c5c185d90302257448c8917138e000c1bc803908221dbc2cd80ad000e00ac572856d0ae614d41738b911896115422b82b715912e460908b2d1592281c49989e70956115415bc33b056e0cfa5c1cad118ae2b4c1ef8ac507c62b54032801715d12e06001812b12362a844a54b2d80ca2b3c01c80470ede166c2848acc9657048422b81a095d31ba45218933140e2ebc2ee8b808d3f01945658ac10d3e2b0c5748ac50122027400580b713b92ba6032838702f2005c1e38ae9000202e40bd815b186e25744a886af123224ec4b489c7130e06940bf823e95d301944eec387002e05ec4ae8919122e271c001817f023e312a34fcac102ee037c34f8091013a0fac00547698b3e1dba34fcac115960f140bb80df158a0f8456a869f0ed22b1a3b7c56f0ad600ac574476b97222b6234fcac1070e0f1400b817701be03840bd83eb13ba25741138919040a081c48b85d1000618cc01c81e9001606ac0158381072e17d2025cad11596028c1c38179002e038c0758ac700961dbc1f183c907be2b54562876b0d3e2b4a46ec8e115b11dbe5638387078a05dc560817b12ba246448b89c700062f5c561817f023e1dbc01e823f130e24ec51f8ac3070e30ea025c0a301d62b1c0718099070e2b44565801701be012c56988dd07c60f2434fc69f136f114456b469f8cfe1ba45dc869f030123760328387078a05dc560817b12ba246448b800300721dbc561876907d6) (ReplayFast.packedGroup 6 0x2b0c2448ac8890f2b2c561848715b11216565848515b1120e5658ac309062b2223fcacb08fe2b0a23ccacb08f22b0a5b0cad115b22afc5b08ac889b7136c56744cf959e133c5664aeb959e2bac56644d789ae2b3a266cacf099a2b3226cc4d9159d134656784d11599135626a8acc8a1f143c566490d912a214c36e88b50fea2432436c86d15a907be0f78ac083d707ac56041ed83da2b0225ec4bd159502c60df84ff053e02c23bcc4ff10a61fd414f87788ef70a7c42984ff0fea1dea183c307158d14462888acc812b2b3404a8ac4814f2b3455f80a7158905960b28abe813f2b3404f8ac083bb077456040a5959a2afc0528ac08137026c55f4097957e025c560409d958a0274560416782ce2afa5b1cc3d1599023655f808d158905a60b48abe86db0c243fa814f053e0bac1b6436b853e128c18482eb0fea0daa13dc29f04f51dde42984ff053e1dda206c29f0946214c0df840c8ee70a7c42987f50ee515762ae8ace8abf157c56745398a722b3a2a0c5430a8114de29b8ace815f053c27f829f015d045e1758543029e045a0a6c3090452053c0a6416b82d62afa12cc2591585097612e8ac284b7096c561416d82da2afa0b9c173157d13862a184e0832b06fc0ca44df89fe137a322c6dd10a606fc27f86448c472b343118ad48c3f2b4430f8ad4836f06dc56141b983722b0a0d6cac3035a2b02222cacb088a2b1a225c44b158d26de4db8ac6888f2b5c5658447158d0c061808ac6821f043c563410d959e2afc0868ac686af2b1c5628357157d0d065648ac706822b121aecac715960d74569435b95962afc1ad8ac686872b1c56583431591044e5638113159d041655f8105158d0d165638abf068a2b221b7c3090fea128c0a782eb06dd0da618484a3053e053c175836882e305c455f416f82de2afa0bac175157d04460888ace8b432b3c2d08abe8b3b2b3c2ce8ad082032b3c0808ac681f72b3c07d8abe820f2b3c0838abe8b672b3455f85b3159d16de5678ad10b6e2afa2d8cad3159a16c456745b5959e2b4c2da8ad08b732b4c55f85b9159d18ae56a862b15a115862b08ace8ac7158c56746a18d422b5a34dcad70d362b42349cad70d262b42345cacf0d162b5a342cacf0d0a2b4234ecacf0d3a2b5a348cacf0d222b42375c6eb15a11a5e5678ad10d2e2b5a347c68f15ad1a363468ace8d332b3c34c8ad08da71b4c56c46c18d822b42361cad90d862b4236bcad90dae2b0a35ecad90d7a2b4236dc6dd116a08a436d46cf8d9e2b0a36ac6d515851b6656c86d915851b4656c86d115851b2e5688ad90d962b0a364c6c915a11b1656186c515a11afe56186bf15a11c0e3818ad08df71bec56846f98df22b42380c70115a1114e251889505d6114a489c8950dba128c3fa88b51225243e44a8853094622d43fa890e9223225445a84a30dba214c488490995862b5456b8b6315a10d465648acb06a22b4a1a4c34915950d3e5658abf069e2b22478cad515b223c456547ef95962b544848ad086c72b2c569836315890d9e5698abf06ce2b2a3f4c7e90fde1c4a084cabf02122b1a65dc6e919732174549ca4311bf2a5454948d991be0eec46c4cb78f661ed4351cad70d462b3a65ac6c70fe231c21a4cac506922b22659c62d0c421742658c08300fe2b3431bc637158132be040815c995b220c3f288de9957168c31b8ca98e021c0c360869291c3238436686d30ba123862cb859511c2185429985d0994f18d431c8acd01022b025ddc43708860e044218bba994b1a5c31b87029947199c44943fd87fa0fc41c0429183560a441f983c299430ffc0c281ee993f206440b8b16993b23fc34986fe993712ec18349c5850a0a0c4934939927227123adc7670eb5326629a8590992f13c42c841e783ce2b02649c7ff19230564644ca7712b329244ac4c7f9142229443a887318f3206440d89d0946b032c51a4b158d222c52639c73f0e82238a637c70f0e221dca635c5af0dfe1c043428af893a327441bc4c5f8cfe1b9262ec04f01a6002a3adc75b0e25316603f8c3698af0bec17f82c7059609841328988989b0f84256438787de0e1a5ebc45508c6094e1298ac295df2bbc21983f8881f2f5c25e440d881e0dec206497b927225ea491c19d12452a0e54f8a82944b28942e4425584aa2b0a12bc25715853106485870081531a5405446c98d922b0a61ecc5915811ede0ce81d089a71edc26947d7897e142a16fc7d705bd30ee06f815c83f707ec5614c1f93da142c49c8a0c982f20542fa4c0f98a60572505c81302b924de4388873125d0ce649b8a0a85bf0b7c19c4c01856e24825fbc5a90ea52fd623184aa856f0fb415b4bd788fe24825e6c4c30ab52ee61f18ae8924717245128a6b0332248c0014baf8a16156c50b8a0496bf2d7c5414aff95de0fbc4904aef897a10fc23d49d787c212ba2b7c56f159d249622a833d867a2b222ddc9170005092e0038009016102b60038009015d02a605680b3015216a43a9824b0e051146564848915dd02ae1fb8403070102a605584510b9a08840548af90b7502a60558221015200940058055022a02b422885cd0b52064c3778bae905b2e140aa48139272256a247c48f159102ae2d480aa8edb0d6440940a18142025400542bd86722b22055c0ab015a172c3a983590ec20af43aa876d10061c4c183879b0b26))) (q (ReplayFast.packedGroup 6 0x2b12201cad508062b02204cad5158a102456041db83b62b021f8cad507e22b2a0ebc1d71581077e0ef8ac0880f2b54560840715952d0e5a18ace90cb219456a486790ce2b523b1cad50ec62b323b3cacd0ece2b123accad50eb22b123aecad30eba2b523afcad30ebe2b3259ccb3915a51d46569875115a920164028ad2889b2b5c2268ac6887f2b1c21f8aca88872b5c2218aca96b72d6c56b444995ae112456548ad915a2b5a458c8b115ad12de25b8aca887310e4563443d887a2b5a21ac4351595147e28f8acc8a331464566463b959a2b5431d8ac0983731a4569427984f22b1a13acac704ea2b12159c2b315890c0e1818ac68a4b14945664765958a1d9456a4b79989e2b52161c2c3158909c65628271158d09ce5638273158909de13b8ac487db2b2c1f68ac487f32b141fc8aca87eb2b541fa8ac4969b2b045bc8abe8ec32b4c3b08ac496772cec5694b45959a2d145694755958a1d545694b4195a62b6455f8b41158915a62b48ace8adb15b456741af835e2b020d8c1b11581023e566808f157d024e56680931581024656080911589022e560808b157d08361068ac2841f083c561420384062b0a097cac9025e2afa09bc137157d04c60988abe82930524564414382862b2209fcac9027e2b0a0a2cac9028a2b0a0a3c147158505060a08ac282732b0c5648139157d1a5634a8ad090532b544148ad68c632b343188ac08c672b543198ac08c5b2b043168ad08d8f2b443638ad889e313c456645358a6a2b3a2b8c571159d13d627a8acc827b2b2409e8abe8fb71f6c5694b4b98362b623f1cad30fc62b220a5cac902962b0a09dcabf02762b0a3f0cad915921f84569432b86562b22160c2c11589058e0b18abe857f0afc562434b95922b141a58abe86bf2b1c55f835f15a50d565638acb06aa2b121a3cac7068e2b22407c80f15a5201e4038ad2869b2b24569834d15890d965698ac506ca2afa1a9cac915a60d4c55f436195962afc1b08ac486b32b1c5698359158912ee25d8aca8d131a2456845338a662b3a366c6cd15b11aee35d8ad08ad715ac56745658aca2b3a2b3c567159d2b9e5668abf15ce2b3a57ccad915aa2d2c568491595aa2d3456c46fd8dfa2b4237fc6ff15a1078e0f18ac083c307845604637959a18dc56841d983b22b0228ec51d1599189656086251599189e560862715a91886568862115811876568861d1599242e5668af915a1148e2918acc8a2f145c566463995aa2b4431c8ac08c5f2b543178acc8a2b1454566450d8a1a2b32314cad10c522b3231acacd15a218d456a4641837e1b7442986408c7b1b7427f88530c7904565678115158d042e567810b157d05860b08abe860b0c1456340fd81fa2b1a07ccac701f22afa081c103157d057e0af8abe81ef03dc55f40ff81fe2b3a343cad70d0e2b42289c5131599146e28d8acc8a43148456645a7959a169c55f45a395a2168c566459b959e166c56645af959e2b442d78acc8b7b2b4456685bd157d106e568841b15a5169656985a51599167e569859f159d16a656985a915a117065698ad10b822afa2d5cad10b562afa2dfcad30b7e2afa2d6cad30b5a2afa377c6ef15a1233e4678ad890d321a456a44b389662b2a453c8a715ad1bc63788ad08def1bdc568480b90162b4a379c6f315a112e625c8aca90d721ac56a480390062b4a476cad311da2b62477cad515a223bc56c48fb95aa2b5c47d8ad091d32b6456888e915ad241e56a8ad3120e2b2a482cad315aa241456848f995a62b5447c8ad691cb2b6456a88e515ad23f656a8ad711fa2b2a475cacb15b223ac56b48e795a62b644738ad690c7218c56a490195a62b5c4808aca91eb2b4c56c88f5159523ce5698ad911e62b4247fcad315a223fc56b490395962b5c4818ad091ef2b2c568890b15a521465658ad111ee2b62406c80d15a5213642988b51099190e42984ff037e190a3b8c853112a1fd425186dd12290bae27f88530fea1dc213ec2eb04f904d65648135157d0dc6175829f029e1fd425183708fe722d4428477589fe1fd414f877489fb13fc27e430986121fd445a87f28fdb2b643f68ac890632254418482f90a620ba5aecad715b22d745684337866e2b223abcad50eae2b32571c54315c5124656a849115b1224644a889095bf2b7c55f4893916a224a471c8e315b12d5656b8ad916aa2b225abcac915ae2d5c56c46ed95aa2b5c56c86ed15a10b8e1718ac885cf0bac17342e586120bac1724847908e2b1a170c2e1158d0b7656382dd15910ba618482e8916722cc56b433386662b22196c32d15910cbe1978ac885770aec562429395920a4c562429b853e0a6a15cc2b915890c9e1938ac8853b0c2414e42b5856a2b12250c309045222d42504297853e0c2414b484f90a6213a0dec229037906ee0df81ba89172b642458ac88817214c14f84a3081510ee56b843b158d10ce563843315950b6e56482db158d10de56b8437159508461088ac289032b2c2408ad8849f093c56144b189622b2a24dc4a3116a08a424d433186622b22194c329159111de5648477159511f6565847d159112761848229116a128c24e48d191a22b62128c251158512d625a8aca893f0c2411488b50946127a24cc309094622d424c44978612128c1148496892b2b6456184951591123e2478ac2891b2b642468ac28913) (q (ReplayFast.packedGroup 6 0x19fc681844b060e342401a859f0add343e06f82b104be0c1a686c5350f39342e08c83170b2a1a9c4654d098e5209ea683cbbb0a8507ae0d581ea9a0b0f8c0408ae89a0719fc08a4d018cca164a67fc47719fd15062cb85930cca150267fc47d0701109e15e833d084e0b9a67ec66f042503f607e810f00150b6e16d830507f20b0a51ac04f146933ee5808799066d2e465c881a499f317c42b74c5d866e317419e4cf780a20f0a67ac08300fe18ec0f64cf38b3a33c63d887fc8e971d2c14d4cef80fe33b60ae8ceb99121ffa674c8470ead1a961ef86a499cf1ba4672ca4b13db27bc4f689d68ed723b43b54ce389ea164a670c7c90ffd337e5a5859699bb21cc4504cdb8db2165a66cc1c31165335e36c859499ab11942554cd3810a0ac43ff89a3152a29c2668ca4514e729d453987fe89f713ec3894ccf9482333655689b299970b244e24cc991f22c8a663c6bf158133163098692998706b412b4c4998923132660c11100152eb629a858e92af255c5d686e6985b1b9c616831a977301945dc8b62997f24e455e4cbd88aa118c36c88dc98b7197462d4cb596461f4c2a14cb38d2e32c65a18b22995b1d842d48b15164532ae5f68158995303ac60746a18d421a3c2e84ca7823222a2652cb2319471d8458a4ca188aa11942338139067932760b9805718f9326e35386b10276165264cc6b10276325264bc5cf0c0e2b8a64ac6a70b2d31f607b8103001531ee29a859498ef0e441c982c298e70ffc637c18516b1311e62386e698d7080c12c4c5b8da61742620c6a711b92e863af8ba0983313d42cb4c13906a233256cc4e30a112b5e3c78a6f155a298a50cca7514312b5661a81549593037c0b549c9954227241bc477b93d61de65fd86e68c5f164c2ca860f169d188e311862f0ba11c363bd870d0ef11fa63f48ac891b3236456c4ad195b22b5456b8ad1196a2b22560cac119662b42600ccb115a12eee56b8cad15b12b365608ad7159a32ac5684acf95ae32a456848e1959e238456c4acb95aa329c5684ac595ae2b6456a8bbb15952b0e5678ad715a22b046528acc916b22d465143fd95aa0ff4565429195822b14564829115852fde5608ca115892b4e5698ad1193a2b5a563cac719362b2a58fcad3163e2b323adcacd0eb62b12054cad3158e02a45684ba195a6316c56440ab958202ac56a468395aa2b0c3418aca957f2b4c5658c4115a1028656680a1158924665658ac515ae2464561499f933e2b4219dcacb06762b0a059cad1158e2afc0598ad29643325c5664b1598fa2b4a2a1cad316422b120c9c54303251f6656c87d915a507a60f48ac095ff31cc56c445188a22b0a490cacb12422b1a577cacb15b22b145778ac6943f2b1c5658ac318022b123a9cad3158a1d4c56349cd95a62b1c5628bf715a1261e5618ad1130e2b623b6cad3158e1db456242df95a62b1c16f8ac8881f2b1c565840f15850ade5658ac3056e2b12051cacd01462b021c3cac1070e2b2a429cac1143e2b123facac715962b6457f8ac089ff2b444e68ac2853f3264567424b959e2c5456841bf8fea214c14f8c6e829f0a7c27f81bf049502b614f84ff029e02b25c1cacf15a231ac566491f95822b0c5d08abe912b2b545688acb112a247a578cad515822bc456b4a7d958e2b2453e8ac496d72b4c5b58ad4960f2b4c5628c13158d10062008ad2915f2b645648b0715851dbe3b78ace8ed32b3c3b48ad282fb2afc0be8ac48e9b2afc4578ac08dbb2b343a68ace89472b3c5668b8315a9071e5698ac5038e2b3a1f5c3eb158504b655f8ac5025a2b0a025c6dd0946012a576cad910a62b045768ac2969f13fc5a74aab95a62aac567469f95a62b2434f8ace92e72b144b98ad483f72b040fd8abe911306fc4444beb957e2fac5614c11958a2b2455f8c1915852f8655f8ac917c22b0a52acacf157e295456145eb95aa17ac5614b6d95962db455f41c3959e070c56b417b95a605ec55f44dd8a8613fc26e4133957e04cc561476b95a61dac56a4b1995b22b4c55f8b19158d2d965b28ad084532b041148c1085532b4c1548ad895f72b3457d8ad2973f2b0c5608b9f159531d65698ac7159231d4562447b959611ec56c4c7198f62b2a5eecad9112a2f745684c6995ae2b645648c7115a9318e6318ac0979f2b5444a8bce975322545d44c4f912a325456a4bc795822f1c5684b6996d22b524bacabf15a625d456c4c3d95a62b2463b8ad897272b045c98abe8fcb1f9456c47e795921f9c56c4b0196022b4a3eac7d515a51f4e56c87d315a522364468ad89117222c56c488395ae220c56c484990922b62469c8d315b121164228ad4907f2b6441f8ad4840b08145614207840e2b0a430c86115a9209e56a882715ad22ae4558ad6848f091c561424984922b0a19ac3351591212e4258ad890872b544218ad8836b06d4561444f889e2b5a415cad510562b5a220c4411595223e44a88b5111d084e11482128317062c560418383062b020c3c187158106160c28ac0831b0634560418983122b020d9c1b3158106a656081a9158507560ea8ac083572b040d58ac287e72b141f98ac089e713cc566484190822b52442cad9110a2b5a3f8cac90fe22b6246ac8d515b1221e56c888715ad124e56c849315850fbe56583ef158110165608acb080a2b121fbcad507ee2b021ffcac107fe) (ReplayFast.packedGroup 6 0x25d244ac37b112928be3888dce923f086c48f49e192062b0a4a7c9e1129d259e4f08966932b27844ca49b193c226c24b7c9e112dd289e51e8a26945b28f451d4a13947a284a500ca3d140127de51e89f6929328f44a44941947a25024ffca6b13fd26465358990935b29ac4d6499b94d6266a1fdca8707f5250e543894286f32a1c1bc4a2b950e3212510caa1144124c6550893080072a840014a0f9542283a4f9caa113e5257e550895e93bf2a7c4ef49fb953e27ea4cbca9f132d196e524865a8c0b29243024a1b9492286a48dca951235008e54a80228f1f2ab43c74723955a1c8a4eacaad13a91076556841c81932ab40644a29957228a24e5cab913951e3e531878e945329843c7473d94ba1cf2511ca5f0e791c8e52c87228e17295c3854a21949e1c2a4efca4d0e15196e519865a93ab28c432d4605945a18124e9ca2f0c09272e51586048b9328a42e4494394461722498ca210b9110764ef841c875b27541d6491b93a60eb21bcc9cb06f103264a180c8804724c401140039236000a0fdc1fb01f21d346be4975833225d2685c3151a1538261f180b4936b1ee44da4ac591ca2b126f0c8e5116522562e788949b9f173c6f04ad191de2b42634c8e518d12f762e78bdc99e733cc2d446ed91ca1bb248fc217123d2f3e1bd8bce88ef11dc6e74d41818635026bfcd7f1af934c63058d308827193c2094d2391fa348a65ec46519792b260758ac8958716bc5614b198b5a2c62529c12314a52e4e1f18b92969311a45a44e0787c2217a6f1c59d1bc535362d18d4c9ba723ac6e94dd191d637426e4c3491b9135d61ab8d7492430d0c49043f18fde0fc26a2c8f11a892c964738cb495df1694592435586aa2bba484c8fb12112b364818acc8523123c1484a1f86aa287a702c10b14a922be0a588ae9c0716c45914af991de2be25aec8e916b90b7e1a382de8fbb0d343ee4b4191ce2d02700c0f707d5222630c88889bff120c4544cc38b26165436a84fc88ff1b5c66143ef98e20fbc23f84bc9bfb05140054dfb828e002a660c0ff198137e60c385d09bef060c1134df58356096a6f9c48302960cf26f8c141001537be51a8592912f225c4644ded8a6e164a6f5cc71073631fa6f4c81b10b5379e32e85d08d0f36fc56786871581379614082ae9bc736fc12586210d821c026f0c6c3109234ba6efcd931621377626685d09b8b0aa46e24d4d9a9235344854ddb858e273a6ecc33d01a60b9a6ebc261056137560ce86af0489374e6e7844308f53746221843708f60fe425e4dcf897a10dc1c34dcd832e09126e5c5f70ba137266c68dc787da31c26e2c58f1b871b342e84db587de36d26e0cb1710b936fe38186ff1b7b1aec5604dbb921614926dcc6bd121536de63883ed1b6b120425e4db38e021a5434486c30ba136c630484fc9b5f13042854dad95b2164a6d5c83910b936a66d2810701f604d46d3c74d02e536960ba8171025e1d326d1cd3f02b927d624289f511b60cf4069842f885e0b9a6d0c1ef16b231dc30682930379367e6c68d1f886a0e1a23bc47d08ee347a6cec6ff0e061af4560442188420b9a6cdcd491b3335345604d97810603ac6cac15d1b2730d45854d918286002a65fc5cd0c79296e33f86e5186a05624dac81704ca0bfc39189b5152a296a48ec2cb10e21f2c4658cbf064113b638584ed123a293a6c7c285050226226c6cd5d0979362e33f86e89b130464271859293eb121419b49ef94d627d24adc9ef12b62c426c1c593067a0af429b8d829a83047c6a085309b0f01fc0ae4d85886a084a6c1c47705cd354635f8d509b0321bc4504d7d82e635f40ba4d7f811e026c099800b01f205c26bac12d1aea35f608281329aef35ec3a681731aee05d26bdc0f9026205c2513ca270b9135e636385969aef041409b800a9aeb05cc0b880f902f935ce0cd81d0886731e4452440f8866103a490c921086710cc1c34d7182320cf26b7c1470b2d35b608c8592922f07443db81d303360664001891712362a7c550895d150a20f442d881b10320602390c7210561248625e847d124135ae24184bc9ad318644364d6780fe054a6b2ca1d137727bc4dd4d6380b20a6a6b0c2fb1abf33344a943f187e2357623e8c709ab709944d94d59850a0aba4d9c9b305fd332e66583209aaf354c31586891aab1afc37f4d538e061c0434a86891aa31b142e84d4f9a9218ac6a6c6891a971aec37f4d498e061c0434a86891a8f1b042e84d4587e2120463843f1897a0fc4638401f8bba007c0c04d43858e0bea4b0c26112c1273e4e783789a8324ac50a4d3f986a1ba2341c68318e134f65de8d3299eb019467a4d3b840e095a69cc6b11a5934de4218c709a6b06145034d3381d60572698c5cf0c0e34be58288dd08562242696c123186d26ce15889b3155a2682695c3cd055d310e54f8c428b772a7c2dd44138d5e14c42e48413142134a65058a4a99970c8c1658cca9a4f07b40138a069a4b18e43814d1d8d76174223cc4791a39348e3418d21886e347e22183809a3b11fc1c04d1b8d6211d4091824285cb1e6421782e49a33279c4d1ca951345344668889b69a2b1c443bb4d119a2219cc33f8d030b3e26f468a856a9a2f1a9c3bc4d1581b60ba621082e88e5b1cb426f4a75937a2c7a4e0ca75138134464db8d110ce619fc6818d138b3e071a688c673136e))))) (q (q (q (ReplayFast.packedGroup 6 0x2172741c17502e2025c533416f82de16e408586991d053a7e4fb8a7e9cab22cc72a85649d3b22cc2b2866b11271094449416f821605ba74dcc090dcd3a664f58bfb16153a4e2a187610a6a164c2ca856509f23a4a664ccc916022daa3ebc7d70add05be2dc816f02e13a56526853516d53a4e26f85cd0db539de64582c282df05bc2dc8e769d230f7c2564c55937a2daa3b4c0330add1916393856882df16e43228dd502623a54533800d027a04dc08c816f0ed231526eac907155b2ab45914c5588ea1ac43718a4b131a09141218a4311be25ec6ea819b02ea387c03283e518aa074a3b4c5b90ce61da40ba46458b723a443228cc9155b1d7458a4645827a16e40b7847514ce04c43588e9502320f8c25689e313d6323c5fd82450dc6065c339856f0ad626f426c84db0a66160c2bf864515593a4609e85b902de299c006813102322fd44f289e313d633346478c2b17f605fc74a84750d6224746ea8e930dc607d41648e910cfa289419087b90f9a204274bc3df188d3a563a681749d2709146ea81990dc61f7c33e867714493a4616480bb05f530665a586d918313a3e08380fb011e3a36533817284f70c1c1c9827a9d17098c17f4e719ce22172744c03505d13a1e36586fe82df042c0b74e858b2e01543b7416f8b7205bc741c56b0ade05c406a802b02e93a062778a01151539fe26581a712de27e273dcb1f1cf605d273ec37f053539ee047809b0a3e002c29c85689cd3118c626416f82de04342dc8e691cef04c4533813d02ea00ac0148aab05d30ba41834e6982de16e408681708a2304ec66b416f82de1442532cab7095d14462dc8b4b0276335c2b0817082df05bc08585b91696144458f8a670f0b1344555416f821619cc2dc8b4b164623cc4738bf90bee1b4c70f8e690b721dac5a583e113ae27944f189e713d62efc6158be31346237c5fd8b3710ba217c37188190d5624c45328a850f0a39dc09e816f0b2a019429b8535055e09fc2134e7987c22cdc42e885f199620643c28a69144939de2318e711cea05bc08c8a67001a332a3c2c7310f9e1e9c3c288a09ceb1d3404581311ce714dc3174e71810a074415783a7050a20f2097c17502e204bc0be4e6f96461f4c58f4e6d84c60ac2735c6210e0139a647a85b91ccf2d2c5914e6590a236da731c6c30d7a1742730c08319d9397e50989ae9cbb02042854e5b8e061bfc332862a9cb3016402b83c299ef014c67b402b809e00aa72bc0650a16023a72ac829104e137a729c6970b3a14cc29a88b49ca313c459086070a49390e3e387c3163528ce03f8a330246390c3578c369c9f166c26785649c9b1ca41614e4b8292024c2cd84f51625365603f8d949c9301945b18e3f02b9334666886e69b8704dc046817281f7041c07d800a88870524149833c886f26ec53c43fd888610dc1c0884307fa23f456287e50fd62da441386270c6622cc44285d0958b10dc1fe844308f62b143138dc29c8f1d943f588db11061d623f5c7eb0fca1c4a4f9c9f313f93916032817494cf04dc098800a949333443724a3b8b3a15ac2998e0b12161be245ac62b0df21b0436385d1105222cc21288b4946729241f28a3b0e3628cc53b89a70ffe0abc3bf87350fa31f441fd8a669b8710dc22183811086101c47e8ac50c66370c46e4e43824601fc52483e5147630dc0ad8e1d0efe30e438d86ab12aa1f1c5f18b1b03a617645134e418d621b9251dc07f147536ee2ed84ca814316742b585371686382c0508dbb1c1d38fe4aa8bed12b22f445228a770a16142437486e70ffe200438c87330baa1aac35787a3125d38f62cd8aa10b1d38ee2cd869d038638e636e85d08d3b1a746e74e3790821b4c5824e358f4638ce3e187fc9c631abc51242db82920b6a717c15d02b60384073811f0fbd38b60d78c709b0b36141134e2b8fde18ac7134e298d7614cc2c84e278e06384c3804e25976a13944ef402b8056002a711c17102ea04dc0988e218136002a70fc17102ea04c40be4e1d82461ffc644815a9c371b042c086bb0ba2178c2b24e198a4a1cfc39387729bbb1b042c08ddc9c2f1fbc315870080b7385c02d8dbb0b1e13c4125856b0aca032c018800a9b77016c299857f12162bac292405b80b6015c6dd4e178d82160c35d824b0ba213342b24dbb8b1e14cc29a890b0a4a1c9c2668aad8e262ab42e840cf9b7613d427984f10496385c06785330a6a157c005890b0ba21c4c01687250be9385e12585951bbb159435d8ddc9b77165c2c986bb0abe36ea3acc7650eb21c4a70ac83710b9384e360824a9c23092c2e884d90add383e70585970b2a13d427885370016092c706c4d10add382e36086bb049617446e7c4cd0add32162f0852485b70a4c16d82bc9627164c089c5330abe189429241018202044c005472d806a1cb2561c00500ae01646398ab985861ca413e46258c6218942e84aad8e82186a550c5350eb52a7e26686310a492a5609b8a8789ea164c535c5350ead14460b7809b011e002c29b85690a22164a531c149067a01842cb4a6182ba297e4ac8a77100129666cf84b314b1297629b8a4c94b310d45278119186d295e29a8d0d11aa1652527c8a9149a1e6c29b82e6949b15ac2ca85930c1e2fe2524c3e5100229e453b8a3d92f6204c5184a3b87ca0ac44d38a3392f22564518cbfb03a22c4c0ad497591ce) (q (ReplayFast.packedGroup 6 0x3b7c2a141b9948a282428584bf0ade06e45fc47558e3a36ea0dccc71043e06e412941eb82a205bc0f580830eaa045477a8ef3172e04646518d110db21ba466f8a4509c635c65048508972f07ac1f0816f0106054477a8ef30232328c24a87e1067a09fc3a282af0eee269c3938bfb172e15ba651c0b907c22c942574c7b80363a4a592c08313ce27a44f589a317a2237c5f68bfb056214242858bdf0dce00842fc8e928eab07ac0b78151164a31ec06f875498f70f84041815d1b462ba44aa8bed08ba115c4d18bd1148a0ac4284850b0dce09842fc85d50c9227423aac75507c2020c7798a65023228345a586d90a12138c2cb475587c2020c232875501be2ba2592c1eb07c205bc0418151164a12543f089d713ce27a44d18bed055e056c13f8d70964b020c3aa80df1ded1d561f080831dea3bcc07080e714ca28345258a9b0a12142c37385f9008e3a4a0f5c1eb0eaa045216fc2df0a851d560b781eb01be05443aa8ca30a863bec5928eff00ca020403580771e02292c37386a719823c0c4f48bed02b2046463d4f03835212ac2578455078a2b0c12d4f01956e204c76c8159023a2c3277fc15d1b4625545f686770cfa2f444f48a450a123b6437385f9144d3bee6518b230eaa05bc0f5815108ca244477d844f00ca020466a8efd81be27a44f58bed17f6056437381190d4e33040d48255040a08541c083f316b13bee06f815d15d22fb41e283e3148a33040d480910dce2b0c5ac86a71ddf085412a475583d605443ee88030eaa150c777849519823be6149814506793bbe0a888031222113c228814b1ddd3bde0ae8da3181e25545f6845b08c22f444f48a450a1612bc37385d507ae3bc635686a913a13bb610283809dcb096c21482548edb038458641eb994607aa16dc3c5095d07ae0a882db0eda07ac7728b0712223b76227845083d70b6c68886e91496291455b8a09095614e42328b2502de0b6c68886e914962adc25783c5095611543b6891102a2019404081eb17f21b5c0d6825704322d620f5c5430ade15ac3cd83070e5a2dcc2f185f103d50b6e0b7815116461d842a18eed05b63b72777c5350886330a76ec6a313790b6e48882db1de6046424a88a90f3615ac10f8bf90dae096216dc08100ca3b743748a4b156e12bc1e282db035a2fe44de4eed82de3bbc4738eed19a93bbe7788ef501c23bcc07381211ddd3bce0ad8ef318713bd60ae8da31de7255433987d797a21f5a778c06b00ee3bbc070811d05923b6c0ac87b912a62fb466689e905ea12ac257845d08ae0f5c572899104d93bbe5868ed91ddb27ac5fd8ede9db7047407082c91ac2056276cc4ab095e0e7422b83d7139d3a4e00185bb13fa27c42778705106a36ec42b4d1b8006266252bcb3710be2c6c4fb8dba8a73150c28584bf15550b6e5ac8c6f0306061c13e84df058615a41498539001505460b78a571daa2c2c5228a091496204c358815105b6020c5ef8c3702ba32be285811b0036296216dc15102de295c76a8b0b1496204c68d87dd10063a4c06f810105b632bc0484e9389662c1a68dc15102de295c76a8b0b1496204c4c681231a72346c0ac806b00ee360e05d8a599456251c079415194ae3b540b78edb02a2240434f415182de295c76a8edb161629145048a4b102626a43588151010630dc0ae85090fc6046406f84e31dd6360c13f82af07ca29620a8c16f14ae3b5476d8b0b1496204c3ee87610a86200c0a880df02b2046429a85950c5e164c307800517f23a4a0a8c77d16163b645228a091496204c5ef8edb1dd6056c0ac8065010210140a8845518e21104645833705861e6c13e80350ad10546040896d1616290c46f8a4b131a1ac40a88ee69dd7046429a89bd0b2a164c3078ee98cba1b6a0a8c08100ca05441228197074207b45ac81a5030e17dc31e4ee792da217442f8839106e206c64f8ae5034a07dc1204edb9616292c4c686b1024634e423a8ddf00ca0204041806b00ee091407084050006065c4b581ed16b2061c31e85f7034a0e6c6384ed591ea399a52bced314ad340e08c815894af05bc76a87e11646239c76d8d0313ae150c77288470202110c0a48a569dcb150c5838847091609c41834d0393ce27ac5e88bfb0dd21b9c3398d030cee19f4357856f1dbe24c425f87270e2627f4771c72f15b53b6e76d84ab095e116422f83d715ca273c76c86e90dce19dc770c67d0d5e289a76cca4b148a204c5048bdf1db13b7e3748edd8ce626f276dc9e713d227ac5e88bed17f62f7c37486e70cee19f43578a251db338bc03b87df02363b5e07081589dab118c76a8ecb1a222d9a76ac8e71ccd3b2e0918bf513d227ac5f68bfb1622056c76586e89da72c2c604c46718113b4629b85949d9f17fc41e4ecd966a27a2765c6e70cee19f407080e700d61abc5844ec997fa12ba763c5930a6a2c7a762c6730add3b0e34c856e9d83266c4b64ebf8c02142275ec42d05cd05be085816e9d772c042a1416f82de16e409d81709d7319dc66e4eb7874e069275ac87511953ace0ba8171013604d273dc8b30aca17bc1cb882e82df16e40b78e8f1cf53ac65a283e515f539ee2dc816f1cf5380e70187d5163d395634b8e549d5f1a646584ead8d323aae6a486ff0d7618aa754c1771c113a9e29b82e89d4b1c9c3928e9c9d47022c0b94cb391fe32ca750c85f193e) (ReplayFast.packedGroup 6 0x2ef61ed82a715ca0bd416487de95f711d446642f182a2306c58f875f168a05bc2d88e03162a14d4178890108ca03d462689e313ce27a44f58c8f11be2fb45fd8bbd171e163c35386e315f6217433985d7107220dc4de856501be13340a98d67037201a45298f4704892e3e2788b8e977b046409185930d3e2e3e28781c30ac92e2e4a881588347204455481a315c92aa6408893715ca20e446449b598563d4a178c151163e14d43af8b150b6205bc60d8e0312223d0c2c786a70b263d3c3be8b4515521f3415080df01c2039c2b489bd099a19cc5fc81b90bee11d415182f10dc91b6e15882af04ca2712178ca4114962efc49c8e95138a24dc18d82f111410a8e5c58f5485431f3458f85350ebe2c542d88f430b1e164c7a78c1b0efa2d145c786730cfa19dc4de8565198228d425f851d028e015c4da847510222c5c51285f70db6199c68682c50542054c6b381ed078a21745488a9b199a24e417a82a306350a865a2895312a225546668c2b11be0bd418d82a11ea12e3e3e68b8f1d2a20445de846b08e222f4572881b113d2ef65c78e95163620443538bbd02a6359c032807500d22a7c58681b905921b8c5208a4b148633344c688df05ea0a9c7734f5590321b8c44f8a43116e237c42b4f0590222c6c51281f516192aa635385351e0a037c0738569137a133433981b908ea2aa474a8f549e0b14d478286730cfa26f42b28cc1097e051c4da847516562af449c881319963d5e03a81529e0b14d47ab845508ea051c5de8cc11ace3c127a1cf43163d3d5e5548e95177a054c03a8f55999630a44e14aa9956a2aa449c8f5397920c8446582c510de1e727a8cb1f0efa306c42e8c9f15f53d3e58f85350ebe2c542d881190b263d0e27a850f19822aaa775c26304c2068274ac8170f7222924e0c119024606e42cb498b864627044c54cc383520a7234fc6d51641054634f81510b3e1daa492c45709551a7e0a88eeb1d2a3bac34f8f4302de3bac492815110162cec5b588030106211c66185351a1a052c21285950d9e223a7a0c45114f93ce623084ac9e5727a44f58bed17f6056c37281190d4e16526d6c6e91872291408c8a091b593bae0b78f41124a344404186e91872292c5228121023a204c5048f2b02b93a5647c869e90c320ac430848b16ad358e25784ab07a60f1c67dc45b139d1d463a88b6b11da1f8446e896910861e6467d8d63115124967a1816f1e723d0404181510b3e1f8c3b58b6b124a330e23384ab181e27a406f8bed1dd6056a492cb6b0a6a1d443f1859f02de052c6618e950b26037c0308925181d3d366078a4708c2116c1e985c29e9714dc2134f4991062daa6edc96b03492e465c88a271bb6321a7a3c64d172120165b5880511062c1443088b29e8b261450a4f3982de3d040418f391e8705442cf8dd49e83054459d4f3b88b63cea79fc8530016060c0f74f3d8406037279dc3d5139d3ce60b781510b3e1dac556846511f2335460789e913d603840738bed17f6056c090892b1dbf1b9c76f86e89e6f11d419141518b3e0542583c451160d3cd61388c75060d3cce0018b0d12d6273c0d28875106e2322798c3cb1e5f1174256448d891a124c1c04f2d84e20b0a795ca590036142a767c85d1d9e1422760c28d1d820692794cd1b051d3c9e1588f2593462552791c3cb1e43117c2564f1f895e12ac1eb83cb1e3b11645724f1b83062d6278cc3f303562d6278bc1ef16b218340de4f1599160cf2789cd7114893c465458e709e13206c7844f0f81c2039c4954f0d82320552785c08307c2291a784c3db10bd07ae165881082a305440f584449a2b1c3c68a4f059e0a3c1e0d58c709e0b05040a3800b03063c1401584d916b206e419d83869e0b15a42b78583043e095a658c1ad0daa096a527c4db00151cb612c825b040614e60d4800a83731b3c36a85d082a305bc396853903d6020c779811902a232c424181b90dce1a9c12c87e3040a293a658c1eb1daa1cb429c816f03d62b1c48086a3196139fe073815c958f020c7798121023a020c5638a4b148a290c4098a0911be0574284850b01ce12fc749856f0bee2fe2563c0830dd21b9c33986770cfa1ab42b785c9097e24ac28580e714162832396c53902de020c0a880df02ba25545f189a317a21424285872d07ca0ac4157872103a6074413180490bba0e9c3008e7e8e5b05440f5816f0a72020c06f815d12aa2f4428484e317da291437386a707de33044018d6e8a7307ac29c844481ab034c06a872d158d3c0e40d8f0190ea21c44c44ccf999e1ba277fcccd05fd3bde10188529deb1f8c6f94eef8cfa19dc2e4472d8ad215ac2f4872c8a7307ac0a8816f0a72037c77a806501023bdc525881302b204640f58151080a33040d48eef16b207b436a8efb8bce18f277bc6e70d4e33040a38eee996b23d465a4ef58a7205bc06f815d1b4625545e886730a1612fc2b285350a853bbe202809103523bbc5ac4b979202246229ccb970a713b7e33e86770d5a17225cbc1eb02a205bc040840500ca1d842a189bd15562fe457a81ad09be00cc5ac453982de2e5c0ae895517a214e2651c7a70f1d2e5e0f58b9711ea36da5cbc16f01ce03845cb81eb1de604843ef8ca30dd21b9c33986ad0d5232c4512867d1201328e5228a090a712e5e0f5815102de120c5cb8a4b1026056c08c81b8972f))) (q (ReplayFast.packedGroup 6 0xd41b1851d06ba35bc06f8b1112aa2f444d180831b4634b42858509198219f433b86af007228944f789ff09de1c141428a7509953de60dc82549adf00d406f8363010605745f68a4512aa2f44403859f0dce142466086a709c635ba758c6330c4e06e42e8820704a93a2636b85d08a3b147460d4b8b8da2081c69d805704b11ee640b87b91d1114767bc8123006a0d8c1ae80df0a3a01fc1f28d6712aa2f8c4d188df03a62cdc58f8eb1055e0ac43be881b10320a14131863e8a3b330427a8f790b62037c01a8093100e2c7c29a851d0a4a3714150c5b1163e14d401a88070b1e1a9c091835d08ea0a8458f89b51715147628e86250d1a15926f7c5191bdd3df60f38c6303793dee3688d3a9ef333042d88035028e13d4763c8071d8d3dde46f885c905b20b44eb4f759032217a543ca8719813dce22882529edf203401a4f6b8106303a067c0cf139d3c0659b8dc09dfb2cac757c7cd16353a9e17a830b05553a2613287229cab01dc3ef4d2981be377c2328cd5181e020477e4c4986d23b2c36c8c490b2e051c6604c498db2037c624815917da27a425584551982051c02f825a9893037c08c8cc100be0154624808104b631cc2464c49981e115412d4c1f85961e9c17d49378f9624da44bc89710ad29d613182ac8dd734a437345f18f9a249a198c26505fd05460418da2819f0b24586403582a216d401a8b230fc6033c0a885b5006a2c8c3ea8b150e4e1ca408a8ea70ad109ee0418c48806b307c13d81510b6a1bac34c856f0ad614cc29b8035000a1c9c26f816f8be2395201ac0cf183e05442da86990ad614dc29989bd0ade1bac4828e8902de020447b83e304f623cc2338a7500161f8c01a84db1c22150c18387130d8231342068b730e861d043a2859713ce0cc45f18ba507853a2660f827b02a216d474480090d3215ac2998ac10df61b042e881871ca93a2660f81510b6a1a642b585330a6e2b0400586fb0d82384253acc1f019e05442da86990ade15ac4de85371d12002a375cc1f0dd629d2689c1231a15307e067811484f7054448288f7019e16d40b78eaf1e02344c08a856f097e09ec0408c1e84f7033c26884cf163e2d14423827a85bf0a4c16f4d139e02054447b89051d5e0f8c47980cf08ca12b44f389a3022a344a7b1c207044d344e0b78a750102033c0a885b50ad626f429b82e904be0ac46894a7582a216d453a4f4b80060b4c4e44f0182a21a62375c1510dd6092c2da880317593abe0a880cf0b6a1a6408a856b1b9b373427f4bad89e22eb458f4ea58d322b047528207027e05140058cc11bed3a9634c86ef1582081c12a81d9035239ce66082269b9b14cc5604d559aaa2b026b6c2b718e11bce36486fe819f054406788f30b6a399a067c0cf0de605442da8ca49a17314c0ac4c1f87c6183e60f84ae819f3dac0a886f302de033c2da88030a861d8429a8f6f1a1601940408d6d0c1e05240a1800b0d323dcc2b5460f8c5e164c2ca860f00be1bbc35d8df903cd35b62328cd513c6323c65986990ad6159401884df0c5a17c427f86fb03ce1a9c6e64d158c2e079a685cd0b1a2a04640a5815308ce314a68ac62f0b26165422184e30dd611542b284ab097e279c5e885069a1733544f48bed02a632ce08c81230d92165249bc2cb0f4e21c43c7479386f6114a379c0cf02a216d437988ff0d2e32cc591873f1d4a1e4a379c6f3126e05442da8aac926f1bcc49b4ca38ace163c26c8d1c926f033c0b78f6b01060f847578a468de7033c0a8890502de3dac04183e113ae279c4d182af04fe27a45f689e3179230ac4f285b510061bcc49b8d150d32328c08c815301be15ac2c186fa9947109c0048e72926f0ac41328261055e0a141408f0119451bce7b580cf02a224141f0816f13ae27944f18c2b13ce268c4018083055e09fc158826513d22fb446f8bc90b6a1bbc379885d10be20d441b8819126e328c68a8d0b0232052c0a4814302a6002c06f8d6d0ad600cc7b24e559ec6089a685cf4b0b29328e158826504c611946518153199603843e586da99470ac413182af023a0c2c18b8d0b0db6149c65147938d2e16d45b587910f2639547b9c0310ac93a963bb8d151d493dc643888a09ed73dac0a888f70b6a389a7b5c15111ee16d459186991c37386c37f4ec38126028c701ccc107d5346e48586471ea10a3668d828c9adb037c76140cf9ed60544701890502de16d45a28b1f1006275c29a89e917da3dbc02d80650a3235b40a9405b80b6033c7074f6f81be3db634c89bc9a3b1b0468e4f6b82a223dc7014f698c6e1c0a757c1510b6a037c7574f6797061b1435f824b12161c0a687cd0f148d3d9611385331ec7108c1094f5f8296336a178c14b19ad054617881510b6239bc47a876b100637145a289d713d62fec7af4dc5963e14d42d884cd0a1e37127afcb1f0a6a16c42b286731ebd3d8608c812319ad3d7e58f85350b621b8c3538f430b1d3d7635c894314713d6e725810085370edc14d4f598ce63b2202cc8a900b20cda7aac4d11b2305246c84f5387be2992773c3df00fe291a178c2f102a21e1658f85350fc616c47a185930292050c6608785001530a635386b102961652178c15118362c7c5a2875f1dce0bc468885b11c062c5429a8901171e1194626858f13d61a9c6144f4790ea1072773c15105e2380c60d89110889) (q (ReplayFast.packedGroup 6 0x89c30ac16d0306299a214c4291c0a124c2068cf70edd180e1d586a3006a203c28e8603038d0eae01a8807075615c42cf8035101e201c40681a30a3a180c1a683590a863b2c36c89bd0a6a2fe47a3858f0c2a32f2301c5710b3e00d4407851d0fad15c601a880f100e20342cf81a30a3a0d8c1b3835101063bcc08c81231ec2121c36c85330a6a14dc470859715ea135c2b845b9907e1c4a1d5c03506ce0d941f0859f06be0d4c0d189d713ce2f8c4d188df10be3dd442e881b0b7202140e981d1055e0ac41d58603050a098c41e8a8512be06022dcc03506ce0d941af85b906a6068c28e842914ba1d340b6811914ce00340c18b6916f73d942b54b6983460f844eb89e711be118c4f18c2b13ca2efc3398bf91eb217dc3558e78885310a42884b2581c224aa3ebc08319ce275c33987d713cd2b1e2f4816c955706b412a4a758c4e21045b44a4f8cca293a52ac0a502d9194e1f186530dcd293e3358b04936b112c246478580fe30e22cfc1a3169614746e28aab163d068e0d18f6f0d461caa0d1c9b5034613e62cf851d18a9068e0d187e30b3e00d41a8834d06a61e144da851d09f126d601a81a306a20d1c1a9834d13ae279c4f489eb17a22fb45fd87851e162f7c7878ede8f0b068c3c2489382c63e0c099482f87c2129c4f388df166e3dd45bd442994aa14dc3a641a38346167c28e89bd16d6068c28e859f0ad6149c7b7872b085200d41b3835f08ca0d941f084a713ca279c4f5893711be2fec75086a90cee1b8a395c59f0a3a15bc2b589bd0a66224c39585ef136a20bc5b549b5872e224e44988b28853068c2cf851d18aa068c2cf851d006a26f458f854308522b1c1ae47a780d604840ad442988ca2c920d1c59f006a19cc0d18367085233544f58bfb100e2dac29a8c9b0dc517a60d6874d0b63080c12a4429834600d41b384650d4600d41b2836707c20d7c25389e711be217441c8e1513ca2efc3398f7518fe1e9c78086a91eb10a860478e2083471a8c0d18c1b0ce6167c28e8a7516762dac3ae8083155614d425f85e909be0014003862f029a06e415042a384b60954214849885431ba461c8a45023228245c685908347068c2328f468347068c2cf851d006a0d745638362834719cc2cf851d034611945a28c4d13d62fec53a8b1f155614d42878ba30b1d068e339859f0a3a29d458f8f4317f21a3455585350b1e134436a81a3001600e423a859f006a0d747a18b1f0a6a163c353877d1e9e0a8407080e70dca2c345208a3f177e2f244da8e9505463bf20d1c59f006a0d747a185b1163e14d42c786a71e9e034c686886f111e104437284750efa29045258a3f177e26345e489b51d2a227c12287cd0546206c0d144fb81ce249a26bca4f0ba2136426b84fb001513e604186731e56197c29b86a517f22bd427c86e51796292c08c8ab7095611542338cb089f31a9c3588c950296174427c86170c1232c412a800b085202ac6934f2b8ce615a46148f2b0bd22f2c255811908ce3e260dc85949eab15a47aa8a4c9f0f05240054f85830604ca5fecbfd19a93e0e0c181e694bb04c452e4f818352089c5038f7f884602aa64ac6b1029632527b5c1431bd92b7e0dc813b15bd3d360328a54964b0f8413d8c4d023a2c92527c4f709f2293c3894f478ce62d9a794c13303520952782c1b704b53ad623582c71e8d274643a887313a13a762358eb49b730ac415782831dd52e0e41485d086530ca446e45239082237228ec0350a46201c28e85b51ede2e0a517ca2f0d861ddc380870f1a612e0e3638e271e9a1bfa2f2cdb917061b0c1254523821614742da8f6f0a4617926d8c83510720a3a6a5c7431b61179634b8e270dfe1b0435d85d10bca178c45985650f2e3a72291c035100e14742da8f6f0a46389c3158f4d1a95148e01a88070a3a16d47b780df1c4e148c7a686ff0d921b0435d8f0508ce2b042e8808107c6178c70484ad0aca279c4f4853517c6268c46f8bed0a86074415882af10ba054c021819b003a20d4091811b1e513c1628e85b51ede00d44038e271e9a1bfc36086c90d4e148c06f835d06c60d446f183e5180211d4091864302a624742e9895112aa323c5f189a311be090c12281d30f6e0ac41578b37033200741428f049e9b092c2b086c10c12163a291c52300b53b1e57c824b0d86187c3804e7b80ee2c326cecd9d0dfe1c0c36186429b732e0c6dc87029c371a5c70d8ace9bcb09841ed82b09bbf048408e87de8a3b1474085468b8d162214459486191062184459451d9bca1a8c6ef8cc1006a14741a680df1836020c0ae895517a2201c4078b6b029214d473d4de59bbe330401a851d06a20d347b780df1bca1f844078b6b1836020c7b5815d08aa25545e8814911c214d457a8e7b8aca164c25f8b8c9bcb00d428e83511bbe0d3406f8c1b010605747a68bed148a3b7a58ecb1d0499377e01a851d06a20d3406f8f0b0f0934a610a8b58989318cc2e8476183522d6228ec0350a3a04541b48b3b1a522d2c2cf80350a3a04541b48de51ede312435185430ec214d44418e7a9a5300d408a8de50a3a0da406f8ddf08ca33046078065010234a40d48c729bcb147401a89f3022916c62d88ec7006927ce1b48b44915727cc27747d99156209c3ec88da9adf0f3c6f244e7976a139c2dd451d8a3a1122696c4e30b1d29d640380348a3b) (ReplayFast.packedGroup 6 0x15ce32485d50b910c3636b8f0485df1e342988e5f05b1058606f8b5b087a086c1108449136e0584177830d18c6281c0f48065146a065c1dc81ab077a0f0406680ff02ba0ecc4a88bed12b2323c4f48a770ae6239c5a5824d11ba048c23186a7048915ce3da8bf50ffa1efc126430d96b610f410d8221089226dc350816105de113c06f830d077206ac1e081af198215cc7698639158218dc77986bb14f22b84453c5a915a515ce2b98e490ba218942e986331de6292c53c86e70d4e1aac3578d9d1b5a1724453806b00ee23744958b4b0fe21ed476d4ef390262adc0ae81591e3e01ac03b8ea782361f7a724c8850d9a238c6ce87f114f238fe55b8bf49b5b05744ac8a770ae6367444288a70c4a237471f8401181d36764718bab0f7e36b44734573958223a435e888517550c3606f8b5900ca28d41868639158218b431b8e47076623a435e88851b3a19c42b988d89c8f331c12a43b388ce303a186c025146a019406f815d17da27a418683b31da601940ae8bed13d2391c2578bf507c21fc46458e49069a0cf2723c8e5108618ec67b80af1c8d0ece03280df08aa303a186c25308a2335424642ef81be0f1405583b1076a0ecc1f983af05de04645e1815885df037c12982ef17ae12944f48bed16210bbe06f82ef061a033400582e7004a1e540f3833d06e222dc587c8e716ad22de7858ed30c6d0c36126833506e21f8a177c0050012045c01a8371066a0cf43ca82e682c32d6c1cd89b70892088410d843d01ee040c63e810b0e9a06bc0f38b59078a02ac1d883b507e60ebc0b082ef061a1ffc5328a78861b04d478783531602108419a42ef8072037c5338bd700c6094c25389e513c6279c6668c2b1346237c177812510be3a9c58782631dd60b1c18e82fb0f522712177c4a713ce237c4d189e31856279466684f50642217c16382c9161e332c03e8db882c3037c3df8ef31e1e0bbc47388db11ba22143538ac1061a057c0b08b22861b2f5c62342ef8f7e3bcc78780390f9a1f2c23284a714ce27944f38253199a268c46f8c570f762174408870b116e3c9c18682ef05553c9e66682f504c609844958ae503e61072787c13506a60cf2779c7bf0f6a3bcc7878c5714ce33345eb8b7e9e1f1ed409a824d15c20b145378f01999a0bea779c73110ba2a5c6118ae09d971b342bc86d317f2174426c8566992332444004ebd860e3a2642387589cf31f240a545778272322c19e83350f2a0b9c5cf80cd04b215dc0b84e7589060d3c25e4e71829609620ebc1d70296094a735cdf10e15396e41c83cf10b93886786825a9bfb17640e94df18f5e20026e2c6c904b136f636486fc9b5b1ed43fd4d898f7e052c1264d478f821e8c3fd4cfb8bfa2e52673c6110c32096a368c6d11d1132f6515894c84bb09744274bad87ca2eb264dc4f5001531563b387e8979f019c0398b0c975b01fc0ae81d117c625525d1c7bf19a12e7e06b8ebc94af0f9403f8a57055d2da603f8da2952725ec0e84a57934e25640ae4a3b88ce313248dc1551b12142245cc0830a1520be35486ad144d1dde2f0863c8e5701d40d046419b0e2d12301c13f1bf916d608c82588a3b087c28e45b1828216c228ecc71044a2e7a283c07504c63c9c0ab44f98dbe2a4c59b43ab9172226a0d1c5e10c8105ee1e782811072246a0b7c3df056100d61d581a3006a24142da851d1cb615aa01ac3ab02f6068c2da859f09f200d40b78365034616d40bd83ab1b7e02141b383e106a60d7c3958465094e279c4d188df10ba20d415882630dfe1a9c364882f0a0e1f2c52b417b806a05bc1a981a311e60d9c1b283e108ca129c2da851d075615bc25f89e717a213e40bd80850a1505ee0d185b50a3a15ac29985370e9a2b0437d858302f513e67b7860309f11cbe6a986ff0c5235422f1c057001515c6103890a89bf2c342308cfa865317f40d341c78dfe36f4713416f875605bc0d185b50a3a071a0b7c3ab09be1f8c7b784f9010615c42f18035034616d428e856b0ade26f429b8533097e1c9c26b816f0eee1cbc3a083290a0f0f844eb89e717c6268c5e888df0f6e07440e982b10a0e3dd40cc801d071625d60c084ef13fe258a194c72b0d8e0ca466f44f9834613e20b7cac10df61b040b785d08bc7137c3f183ab034616d428e86c90296165c2ca85350a6e14cc26b856e89bf15c41f083ab006a0da44ba84631ede313428e81a31476020c09185b50ad614cc2b789bd0a6e135c4f189e713d2323c61589a317da0abc15881530506006452c80bd01760c8412187bf0d4e165c37c8727029a178c00284de92eb068c2da83ab0d923dbc37f46038346092c360860291c302045a2488d8d8a39aa12ec61904b91f5e2c8860f828e37c2301c1a30b6a00d44038bac8b3f1b1c37f45718756068c47b85b50a3a15ac2b785331a921bfc2f18d4689f3147451d43ab8d32068e1d581a309f110a604283df0c1d068e1d581a317f22104351803508520d4c2b88b6b101e201c40685351c6e1b4c28882a9111a23743048497075e2f3a214c3ab09f219cc1d58b3b0b3e020c5b58035101e201c29a8dac875700d4407851d07561a8c2b787270b3e180c1b287770e8215c41a9880d100e32f452e81a30ad6293c39783e1097e31344f38be313462f4446f8b5b087a10a410987d7010a07444ba819d0a0e3a0473847d79cea)))) (q (q (ReplayFast.packedGroup 6 0x21404180ef054a36fc37b835b069e020c7948ccd14de2d4e5a988009e530e6c04180ef07d20a9c038807d0b421ed47878bc197822002787c7b505ee033c22483891d9b19fc45246f796b212f437b839508aa107c0b5847b0702046423e87c91bcf0c8c116c22d0ffd36fe04180ef078a0d9c2d68d99810a020c25e80651c8a05cc37b86bd0772094402b83951e2d1bde1108b5887d3021407782a500ca0f141f481ed0c720f3c1ed808500ca020c5ac81ed0b5602146cc80851582020c038807d11ee1bdc377890310a236fc3d98de7069e12d45b680cf0f9229e449c831d08ea34ea6f3c08300ca39140b9802d14cd36fe0428083193b0d6c6bb47f392723cda1f4c085010603bc15282a700ca0fa431c83cf07b61fcc47b86f71206214464e835b1c8a05cc08280f90bc53276041807100fa1ecc6df8c9d069e2db406787c908ea29e449c831c993b020c0328c9d1c8936fe04180651b7e04e41a781729b7f1f243fc89db94de333442a47f3810a1fcc5604897869e11da3f9c085010616ac3f94855810601c403e82ff05ee037c067834f1c891fce3448dbe887f0d6c21f86bd897a107c1dc838087d3021403283c503de060c042808301de01941e281ef00e201f41f48133030a06a400581ab035a0f1423c8381041a09646a886cb0be61af43f7886d0daf1d043f946bd879e0f6c36b43e9810a020c0778065078a07bc35e83e907b61fbc2d587030e0217b43098de68d7b020c07783cf0fde16ac6a443e9810a03bc03283c503de01c403e81871e861744344866507d21122332c6bd10a21bf21f4c08500ca01f4038808301de0f140f781871e8617443238ecd18e206bc63e800b0cca02dc3d88b0d125620044ed89cf14de29b453883e910ea11b45df8bc911be227445088551032225c35a85c89d9b020c2e0836711ee39141118702998b037c0b646d7835606a436b4c2d835a1742605cecd05fd21e650d8a7682ff18e447d8d25198a1c02077c08501060f140bf806507c218e40f681ef030a060c03e8071078e0f4c7a786330ba21a2460582a701de037c085810910f21ed477f8a6e98171704482870281df18e4332864701dd199634485b70df619942b540ef81de2dc63da81a18f6226da077c639100229bc6668a17177e06844db8b73078206bc00580b7161a24ac2dd8a7f139e28544a280ef0cba23bc43a88a1113a1a044118707098614c42ab465d90da1c9441841a18f6a0bfc17b80e5058a033c5868135139e10441c0845307820ee41de88fb049a21b4392873f0ee905fe1e983e1078e0a9c041807100fa021403283c502fe19747a786330ba2081c6168b7116b206ac0d48c7d044e2d6c5b9867318162b845378ccd177e0bfc17b88a101ca06825b8c065010a01f4038808303062dc40998d9d9d6207b2616c06502fe020c70241a1883206825b8c1ab03523672407c34517c119760bf83d307c20f1c153808300e201f404280650cb91a3e5ac81ed0bce189c2e8465d878a2dc47a786330ba2081c616880f0d1e19741208f0f06be05ac099818316b2333e0d58b72901f0f141038c2d006a203c79487bd019e333c17b4f2986be04241138f8502d53c3e01a87bd019e0bdc4dc8bfb0dbe1a9c12085ad17d530b61a9813917c231f40d48c6f1ee52dc601a86730cfe3d3c31985d1101f081c0dc86698482089c0c18b5b026606ac12a424198fa040c79440cf858e033a0bfc2410ce60f14032808500fa01c41e383d301060f847a786330ba2191c15282a71e1e19a401a867f0cf623e40bf80df18fa04242d6813702e60d4c231880f139e0b1c2558ecd05e9203e5868a27024a0b243578c2c82ff3d3c31985d10b5a05d40b683530232299c09b846303063c5c5ac8227101e07c45b8817e9e1f19cc3238a7914ee2adc5fd86e70d5e293433d8a27139e2d9e22c84aa949b042c2998b668cd319cc31985d10ffe21e43df86691e1e089c0c18a670a6616845264f0f90f219b45b3c5a10ad519a633f8ae1136d09061e28065010a01f403883c707c20f4c0418f4f0c66174415382410cd2060c3748a4b148a2adc611880110f212ac231813502da05ac1a28b538f6a1682334cb59032e1ba45228c230ffe20043df8c0b0cd221e45ad843d07720f045b3487982162b840844669832e1ec43d9810d16a6089c21c8b7303e233f433483c1077221e2605cbf90f621a3a5b3cb53044e07c467e866910f321e44714633830e18cc0f7475d882e03140d0424180ca0f1412084010eba08d45b3475d8dca292c55b84ab08c60d4c2d6876a8803119c3588c0a848309045ac81830dd2292c55b85ad14ce05cc5fa835284833d3c0cb8f2b10f21d740f786330dd21744525898d101e3c5c002805f00ba015c7b2824108aa118c2008f0e9ecb1a9c2d68cde901f0dfc1dc8843035e31f43ecc7d90cc219745d547d9844e2d4c67e866917551d760cb88791e56061c0c281d9101e0ee4421886d0eba1f62407cf4f030e17443238185032e21e46ce838100ae10442e18aa716b600d45b5877d11023d940b6880f02d53d9606f81090f7a0bfc7b0c8a1166a2ac23aec86d0eba20c27a7c62703da07bc7a1c1b103663672795c87911d921f63c0887c9e4f292c3744f058d5e1b9a724c0b9161136b63588b4a85532c143cb82a89b3b06140c186d78702002c20880b70341) (q (ReplayFast.packedGroup 6 0x67c1a88897006a33fc2f187371b3e141c35386b11b5a237422488330cfe1d441f28cba8f9f2dac7a18b0e8a0f00d428384488e6f225c01a890111ea1ac428345e3833e0d4444b803500fe367c48088f50d620b4c52d45078cfe2f2a1d6c2d300690c9603f87f2833f225c01a819f05a703ac222419f85a6067c01a867b112e34fc58842d38d5e3d3c370889712b6292a0cfc897033e1964169889712ae0552169c19f112e00d43558a250b92289c2838b3b0bc602042a181550efa25444aa8bed18562f4446f85090a16130c2628b1b12ca1ccc27487370fbe0b4c19285c307ba2172192c19b08de0f441d642d388d20b4c192450792ce27fc01a807f0fe625444aa8c2b17c6268c5e882a50a0e170c3e783e518361424285801f098a072c0cc87df09de1ccc5a447cf83a6060400e82b08a0f0f640e9838b05610a961e68d72833f3ca444b8035054a36dc588895312a22fb46668c8f185629145c889cb0d56172428385c308de067a283cdb7054a00d44b08448833f3ca47a78035112e0a945888951191e2fb452289cb0d56289453489ef1856254c50b8db705020c8c18d82c9059631b420987cf047e1554382819f07422d4428384c89e9f35a401a4b9186ee0dd42348f4f048609140fb8b909e9f11a4163831b06421cd401a86ab144a29a43e787a905f536de47a83631b6d3d0e4218b5a98db031420b8c6c9e6f09943dd82f89e53225c6c981589e1f3444372443f88e610fa753c11f1d4d3c0e0658b1e9b1b13142854cb980d60552177c0c705dd32d627784c30a09178e1b186b10b4a32d2065c847115100b60f781ed019600b42f148c59c2a172244bc03507d2231444b8cb91b1a240433f86df14822efc6df4ed582e605c40478c7c9c8b388c63e808f026e05ca6eac7cb165536fe638844507361ef46cc4da782e203dc6d34d9989a6228478188a49b1b0fa465c88c506ce00d46b48d8d097a11246388445078a0e6c3de86e31482290c5df88df1c2a31fa6c6c03506ce0fa46b48cb9118a115422484450f7a319c36f8a411b1a2efc7b84d8d948228fc5df8bc91d72229464f88cc98cf1efc6334d698cfe112265cc5ad06ce3b52462c3670d6236b447a8c66912f23141f48367112e20d465c4897918a0d9c44b8cb991ea36d46384897806a225c51f89cb98be112244bc8c51792272c4808897177b1f3457d49cb806a19fc36f8bc9118a0d9c5228a090b5a272c46687cd0e6604f40b980650a1202924e5c5ad06ce115423a813d0fc6369445480cd1b4d23161f48367006a2ef448088f50cfe1ac43718a3f1486237c5e48835118a1efc57d87e2918b16b45e4883510ae217440d881907ca0f442a18b451396274446288c90f9a115409e844311521e6c31749cb833a13944e54bbd86ce2ef46d68c678b5a2c8a5dec3e9089200d433f836718ce2ef43748a45141235a439b8509010a32e26b4c3e908920d9c6338b5307ca32e62d68cb498cf00d433f86b1106a1b8c52188df10ba16b41f28ca4977b16fc7374b5399721b9a562c4c30a1529d62038a0703de014435e83b9037a0e5c6b449db880e12f21f4c36707d11fce091815a887f11b44e743e98b5a37521d1c639189e3492152c35d11ea1fd2077c065010a01f40388083054e03bc1f4843f054a00d4480836711ea241c33f83cf07b60e8c36f8a41199a1fcc2d6808300ca39140b9810302691fce01a8415086f16b46bb44158f7a3cda1d1c6b10b5a0e7609d8172854b10fc1f480ef054a0a9c041807100fa10543f9839d06b62d4c5378a7914da33345df893917920e8c47588f10f660f3c1ed8f3687471f241d1843707b6033c18e831f08d62b943ef80b914ea168221bc7c9074623f44ed87b305ee033c1648f2b0b7619fc633439d8fe610fc04180ef054a0194562816b023210dc6f3839d11e211d409d439d8fe60a9421b8065010603bc562816b02321ffc53c8939063e379c1ce807100fa0f6c0678444886f020c077843f0fe61054153807100fa1f2447588f10b420f3c1ed87b1088a200421b8f36958b020c08480df0fe6105421f80ef054e020c038807d16a629bc66689db079e0f6c067810b14eb1ed417c49db91fa1ecc17f4855827a05aa3f9c08301de0a9c20a8445069e01942d087b5027a20040b58a6f01be3bfa20ac08301de019420a834f027a05ca20ac085010603bc64e843f01de0a9c20a88eb11e21ecc1e783db13b6200220ac43f07d2020c07782a500e201f403287c90ffe29bc53c8a6d199a24e45e483a3082a23f41ed80cf063a0c7c235811902da037c5de441580fa01c404182a507d21f243ff8a79127229b45e483a314de2efc66682a70f661fcc79582f705fe19fc20a47f381de0a9c42a43a3873a0e8c79443fd958a0ff43f28a7503851bde3f5858509b615a221fc08301de0f1421f8d9906b60d3c6df8085054a019437b810b02da04640858e050262299c09b818303de2d6478b860d08920dfc1e083b917f21ecc6c288010fb229e43e487f28def020c07783c5087e36641ad834f1e1e36fa21fc08301de0f1421f834f1b1910fe1e2808301de1bdc21f8dbf1e1e1682794c93b119a0c7406086b11e513cde06782f69e570e244524f0f8f6a0fa407782a700e201f4638839b100229bc6668bbf1e1d105616484149e53000c4a581288def03bc6388065078a) (ReplayFast.packedGroup 6 0x1f240918c9316ee1f2423a812301c603ac7f181a10ffa29e45368813131a24e45e487f3064600fc5868a2b000626bc4bf896b06423fe41bb8419082e231c465823f0bf606927fcc2d70f16231c46585fb07521acc0d28201047d068607581a09fc707c43e4847505a63ec47c5422d845a0c820f8c1f119c229e440983250fe602045bc4f7f80fe2de2692c59d0dfd344e4b28509144227f427748958a6a159235ec37b031a08a20f8cfff0f9211d468981f10d7a1a6434487b10ba21ff453c8ab709561fbc44a8c708daf0eec36b4bb78f663fc45fa46bd9ffe11d468981f116ee1f2409186bd030a2edc2558d0b1896278c4f48c2b18460c8419187fd017a00fc3d887b314b12ede31c87ef080e111437e865d0f661a9c4198ff90ff91af631c8123176e101c2208a070d7a07ba5dbcd0b1896037c03282271efe07ba0f8c6390246172c34a81871a4a037c11381f1084602ac50386330452065c1bd8bb70d7b1fbc35e84449a4b061c31c81231a161fbc20384450882281c31986bd8d7a0db41604d139ffe1a6c47d8d250b3a2bc422484751a252bc607589b689bb1a6c6928d4d0b3a1aec36085d1030e137457848798ffa21e42ad4e5f8d6608024cfc6fb1a3a174c314899f16552aee7f18aba9c171a643d981151c1533ae3c682d71cbe14c25bbc7c919d6003e0918159001e1fca062c0bd018a2ddc0ac4fff8f923ff63588cd09ff71f2423a81231bcd3fe64668bc914d906560ca85d1158206cc0f642138cda084a7fbc0df0945146e2b5851b0ad93fd62ce8ec791de3b1a729c69711f6394c2b54ff387aa12ba7f8cbef0ff924f62dd893d011109c61a08847060e09c4159848b066d3fbe2d7805a9c1716bc70586dd12161bea7f6c45908be2b927f5c7ff10021eac7214fe987a20f744e74fe7833209127f2cab11fc7308c3fe43fb86420c8c16b89ab07f60a2c5154fe180ce1f7a7efc5f718fd3f7613f82c29fb713442b345e58b5e17927ecc5af006a386402d4fd78f3e1f043fc4fd59346237c1578db110b13f4e3e287fe9fa3134404f85249f9f09bc4ca870a9f9b1e7c493498b931608fa7e5c7670fd53f2652f815a9f8f01ac70e4fc586360c8c3c382d69f871c7c1374fc1806a1f244288de29f7f15a426787ea9ee31e7c7b84fbd8f3e1fda196c27305860cb41834fbb855e0ab41c2826e9f731eac4004fb787a612ba7c3c5931ed63e1a7dacc270ead3ece2558fb194e627a27d7c1230fe13eb6034815a9f571d8c3f54fa98f060b5a7d3c7bf1f4b334401a49c78e7601344e34aeb944a289c4f787df1516132c274871d15b928ce4aa818b97a214220a6c6b10d4e3e8c29985370a6a28cc31280a30eb6053457584f509e213cc00585d103161c4a575c59b0b2e14940a48aea94671a9c7d185350d6200d47d28e3d146629aa7d2c6b1006a13cc389876714661d5a7d1c59b0b1e3d2e2788bf90ad5053601a85330a6e14d40518757029a13d427884f3001617443b9818b831609e20a6c537014614cc31285350b36165c54f8525029a174426781b10e26212430d4ddb86460c8414082830eba3d2c6ed823e9f431f841a38b229f3f0f841ef863886631ebc1984e0d8d961bf23bac7450ee916ce08385b31c1924be2fd8731125d3e76032850905413e6e35887f0985b096412d820718590eae54b8ab10756215a7b0c8751ec2350a64dc5950b2e14fc64d4f99837216542cb853b09e217422a0c00909ea15027cbc67f0f7a156a7cac0a507393e4e63e81709833051c60c4f91828231aa7c2c6bb0d121bea2c5c8370bfa233226ac88b0f3909e626a8279006d161e2c3858b1f093e3e1ef84ae9f1b01fc5744f8b87c612b27c2c255077209627b7c363172d3d96002809b18fa2faa7a7cc0318993d167838d3a9e530c3c255412d86ca04b26fbc4631a2536b66b986fb0d1217426b9c6950df535867a28530949f1a247b1466b8cd6293c46c884e905b03ac4164d019a02165a6aec8df13cd32ee0e8823902b531b674d819e97230d7c5774b0f800a31f46fb4ad582b2056c07180690fbd29a633d86e494b71ac40cf877b8ef631324eccc7d02d9185605284f509e23df463e86149397299c0b649c988ce256e74c8c4c92370d7c21b4709833e00d438488f911da19fc2004709833e0f8438488e70fbb119c74c84ac8ea32fec6c54709806a1c2439bca4b1b151c264f6819e8c5f038c586443f80ea03a40ae419f912e067c0918d5d087d178e4b1801e887f112401a843f0f7a111221fc445112e067c09183510fc6046445482c5087e00d407585e31b3e35846c345e3912e00d4075819f02460d443f1811911520b1447a86b118be3c04520443f912e067c09187e3023200d42f186b1087e240462f8a4b148a204c50483ad0fc60d445a2854310161c24317891b0b26110c02f8065010231cc67f47098f3612cc454443f833e046444b81230fc6178c35883510236047c01a8d9f0fba2cec2d28543161602043be8a45147e290c5048bc911be142428584c3098a2c3458d88350e66233442e83dd087d178e1a884850a0f0cf41f3cc8b18e1067e224819f0a0e0d4401a867f0bc6367c6db89070d62317c63884451482290c1cd87bd177e237c6cc88a11d7222943848875103627244ec83e71d41178e01a867f112e141c1d68b4501022b5437445078882))) (q (ReplayFast.packedGroup 6 0x119c2528ae91a163b9c45b89e513c601d4034811b199a2efc5e48a2b05f60bfc4d581f51dd60b6441c878710e2231a0fac7bd10ea0b3c450889d0ce619e464f86fb0d4e23220f9c41b174203120e0c0230fc607042d280c508ce07cc74c81f483e7008c3f181c10b4a031423380eb03e605745f689e903eb313460d41f380fe08020e0cd9700461f8c2d480c508ce03ac041802302ba2fb44f487e30b5203147488200818b0d445914023824611d401f80350be20694041815b1a72254c4a88955199a30ac5f189a317a2070406280eb03ea008c14082af079a07ca0fac03508ea0dd41638933190e0c6c3e587cd1e6e2c6c04c82010a16344c00f819d0395008e01f85f1034a020c69c8035024611d40e080c501d6056c4aa89a312a6333401182c9168e1f2c3e68f37102207d46eb8ae4804700fc2f881a5010634e42d48035024611d40e080c501d6056c4a88c2b12a6285c01186a70d6a1acc1338df904d2155433986fe84cf008c35986b50d4e00fc2f881a5010634e42d48035024611d40e080c502b625545e889511856149c133850b04d313142608ccb144e382a133c0350e2a130c58a8d2d0a09008e01f85f1034a020c69c8035024611d40e080c501d6056c4aa89a312a2323c4a98a17199a090c01187cb0f9a36e40fa82650f7637e454b82f883eb204457283d90401008e23a81230be20694041803f006a056c4a88c8f048a090c69c81c1018a03ac4aa8c2b12a6285c5a3832305960a1454b8df91996008c0f9c12308ea00fc2f881a5010634e410081c1920a09ec47b40c58be20694041803f1a7208042f881a5010600fc01a812302b625545e880c50d6a1acc65281c1018a1acc35a803f0be2069404180350246056c4aa8bd112a230ac23a81f306460a0c68d41c1818a1acc35a85f1034a020c01f80350246056c4aa8bd1134625446158475194a07cc5a3832316920b541428b1b038224ec4e741f3807e17c40d28083006a048c0ad895517a21f2c3e68ac5163503162f881a5010600fc01a812302b625545e889a312a2323c4a98a1708ea090c122819b0332067406287cb0f9a008c16b80e303e607d44e78b1b03830f6413382b0804706740cc8bd1010603a426281f5163609a40e0802285af2c344958b1b140632d2062c475024617c40d28083007e00d40ad8951191e09140ce81990336090c4aa8bd117c6254c50b8b47018a105c1bb82d70c9a0fec0fa8559135e3ea21fdc08301d205e43ae83d903a50b5e1218377082e09140ce8199194a2d444d782d70f06155c074880886ef105c32b8cea834b00fc23a8123034a067c35880350956342c4f580eb17f60d6478740c5824603140718c93064106962f88bbd010200fc0d282018b52366a0d2c5f100d6020403b803f006a11d4091890511fe23dc68584ab01c603ac4f289e30fbe2efc6478c2b1792069435a86b3144a1a0440c84d3114a227c3d288bb10ea0fea0d2c7df130225b458689af08ea090c12283771f8a08041d385c703490dde1bb83751e65382e3e58eae9bf3130c3dd85569bb70d8c6564bbd807e2ef459d4d6187aa12920fac1f5194b36bc51341f583ea193432b8b0d098a15525dec123177a1ac461b4bbd807e048c0ad8bed13d211d42d48ca502b62fb44f48bbc9a372d442854ca59b363e2c1b18ca4977b12ac47b4a8f847e105c5474b778e76141254bc4170cae1e346b0820094b72c344d7482d8bb6215a2f8ca970be200fc23a8a5b183517c601f841b006a11d4091897f1a9a241447f8a97189a0f844f289e313ce27a46668c2b11be2fb468d8b1f0efa17c43f9806500fe2dcc6318187044a10622f8c0eb0f7a20b417d82ff00d201d416482650be2332a54bc03f1689278627a84f103410c96192898b87be32024bfc8f71a9925160f681ef030e060c2e881b1001521fe2028f3f03da07bc0d88df8873f20dc35a88cc845b20e41cf885c807f11d409187c9007e08b22c5c6990b5e18dc54f84199a3a1bea1edc9031a9907263d787f883433e14079cdf91ef900fe20c81a116ee1f2409183db058e00fc7e387ff0b7629e44a2881301e6056201fc3db082e0dd40e4841903422ddc7ff87c908ea048c01f858b14da278c3fc84ab1c1627822c5c475191e30ac12186b51bb500fe31b812316c600fc3f9895117da323c4f4823f0956065c20281ec807f24f401f803d13150f6e3e484750246379c0e4841903e22ddc3e484750246387401f8a2b000625fc4b587ff14f229b44c68bc9151e162c75b428b830e07ba144c2830502271458687df15ca26bc1ed828905ad072620c81f116ee1f247f182cb1ff6072403f83e5138a0a2636d87af134629c43fc41c99ff63f8c16582c7083207c43e4847502460a240338049051607244c1887f14f22634547c23f1cbe091243fc2890f923f1c01c8fe303423ffc3fc87b30d2e330405041c99fd22c6c3d787f914f2204c4bd898d0392054a144cffb1fc60b2c16387c903e210645bb8b0d1fd20a24586828d163620e43d787f91eee29c2144cffb1fc60b2c16381f10f921c1439c887f0f660a243fc8c23152d21fe7f48aa50f9211d45478bc9177a231c359887e951f2a3c42e4fe3888a11d40f88f8b1bd327a46118ce0839308fc0bc81c89927270c4ac815885133fa458d82890e7237a44e74419824602f43e48c928343) (q (ReplayFast.packedGroup 6 0x2eaa1fac841006a23943c8842510da305c1fa8759101215d43538f58982f17dc60b44258f2200d42fb8425182f12bc5f7c08513ce27a45f189a317a2308c0e882b1055e1ffc40080490e361dfc689480990822394443841f1755109647284250eb211542ba867318091e4642088e5078a0f7c43684250eb211547a38575910622ca212c8e50c0e210446e8bab0f221d62166cb270dcd09463f0848b16b9077e3a282c2806300c4040806503be08461cc82070515077e018808101060fcc77641899bd212b2018cbef03121b24040808300ca33ac16b80311582077c12b8c3107e632320efc1ab0352077c0ec8381044e312421a8b7300160dbc0178809058500c6032808119d60b5c5f782110d92020c6d686fd0b3a32d40d58381059a06a40d581410c1e09442ba8f3f03060f142028409044e2d6c5b984250062243c57088e30ce229c441985d111be305c42c4ceb8d9233aa5f7c6c9010201945f78ceb835a188465ac2551f06183a5f7c081010616a43648dad196a078c5f74cb58b521b246d68ac105ae019465a841f1e320e0265acd3b03560e0421286710a76150a50cca1d14322adc55884a707963662649c36309792fbe364808100ca0e6416b828b1862060c0d581a9001631241c04211810201941088bee990f16742b347498e9213f2624c1410a7a312412c4bef87321b2416b828b040e30c40d58bef07013126215867098632d642d88255030637ea145cac1051617425f7c425083e19c42c282588cdb060c3074399835a18840f642118d92020c040806507e60e041cc857b0c1e19b40c181e71582084420f82568cdb1b240d681df1b590e663648205059b107c12c42778ffe083e5f784ac83131b24040814b177a0204041806507fe31bc364814b0102019404181ad03520b340c4862d07fe083c0058277073230b2107c08100ca020c36481ad03520b340c48ac107fe052c10782590a730e4c1cccb4f0a7216620c4c3ff029607bc0c48399031a2d3c2e88599041e14e412c42cd810206b404183ff00ca0b340f78189031a14f42e842cd8a4e02040d481ad01060ffc1c1814b0d92019431c8ac10a7a14cc336800b04b209dc22a8483169e14e42cb85a90896020c035807715c21ed40758a6f14f2333450b8ab71bf2129c17d82ff079609b44c785bb059a310a29cc33306560b0a0c4c1ef03da062429c4bf3889e2ef6228825b04b206ac7764ba187963ce25b2cb4901ce1f7a5a4c15902ba00ec72a476d830a061c228842f837230b2122c6b10046292c52288131846351c7e98df1163610bc08f824502b6119c03480670692367c4868448885f10bc073876c848b2634409811f02b600f4122442f885e3b4c0ac815d034a00ec08d8075161910be35880231b2a1b9c2178a4b08ce2d1e55b8f8a959b38f42ca84f519822d220f9c19f03e52a5e08f806702a910be54b8b0b085d110e0ac815d00e63a9a217cdc70692121421788f1097910be24281a5152e2b343d983490dce1a9c7cd86e91b16110c3398cc1162a38f42cd84f309e22d1c42788e31692165445485370a6a10ba5a4c59b028615fc7ed800a968f166c242834919160cf42bf8f54962b02045304acd96160d246e84a979496204c0ac811f023606940ae80731256291461188010f661e8c3d7870b06921ffc3e28dd093571c2c41c85c28b17189c62441a58b1606946db858b088a2c444ac8a7713561ffc5708fc09407168c38049ab8b1611140cf8b1117da25645228a771e0a232445b887f0891232637488c78cfa112245bca2710021ebc44fce430ffd21fe33b8c3080bb0b0c02e88098e8a0a722c5c58b08891d763df83368be3067c47b458b8692162c0cf88f71959162e1a484050eba12f42f889030b16333453789dc8f0f0dec1ca8da08ebb10141a48cff08fa34841ca83930f661e1c32682931e2d17c62c58ccd14de26e45fd834913ba2c2c6e9458b869210142f8858b1ba117c61a484050be212f43ae89030f660bfc12f83e70f0f101432682c28ebb0d2420285f1097a1ac43c3890d0eba348464582c304be0bd41628d931a060cd23c3c349097a23f42c5c7b30c9a162a3bccc270eb117c623e85f10f6634823aec0650dd517c61a485f108ee240c332c6b10caf20043bc8a768be317c4326c06514c117c667f8dc917ee21a44868dc9120623dc3d984050b170d246388c8b0aab0bfc12f82c281af1a642ce80d71582142c29984bf0acd035e2208cff1f0a1bec68e81871b0a089c06b8143066910662ce86fa85ab1ec4224419585aa07bc0c281870306065463844178c6e10140f781830ece09f21fdc0e91ead09f61a4840517ee1114638827d1ced068631b85a3034227842c541a18c6e0ddc2d181f307f621fc20b81a1029213d470c81bf0a81105e2d186c109e238640df8ae287f7168c31b8007001206842e584f10a4a1c9c27041f391ee07ca1e6c5a308310dde2d18f8485af1a245b242d58d121992133cb210ba107060e082670f6a03ac52f81591a66361c08c8083100229bc53b8a1717f60b54167808300ca03ac60085a305ae156c2ac84bf0a4e149472884f503410b5e33986fb1f0a1b0468e81a1030e001400481171b090b565858acc859f1ac462f42698aae15642ea84c884cf119c5f941f5862231320e0c0eb00460704384890511fe23dc2d483e10f7a) (ReplayFast.packedGroup 6 0x181c2cb813d0232182c2fb8177001a19cc3b380350abe1d8c1f2871502c6270c5868a2b1c86251c3518cb701e21fe45378a7114ee333446f8bfb1a86217c0d186e2831f057c39385a10ad214dc1508533011e04dc27a89790a4a2e6c2cb41078b42041c07d856114ce338a0b1c08f02be1c3c3b1855f0ece0f9401a82350b6602dc15086730e521c9c38a85a102162fe434686a3196e15a42fb84f11c4605a40b685830a4a0d3c01b81190c1615fc0bb818f08f6238c437889102c6104440d81a30dc6292c522897b184607343fc819b0f861f1c4c441a390320f9435581a318f116ce01a8f59095e1a9c35889e711be2174419868d0e8908d60af810b15cd08be35187711a61068e0cd8281144e08d4721822e82c7217c598889a82bf023c2d0815f14d62a5407d856909a2143c533859282bf023c2d0897102c6016c2af81a30eb60d8429a83e30b6603ec0af8ce28b6714d42d089bd0ad23d6426886a714ce326a0d1c08f0b4225c40b1805b0b66057c0d145b38b42058c2aec10b02d9058e0b1846e8347157c01a808f12e21dcc27983e5037e15742d0816902da13442d9813b027a15a4292867306d6160c0d186a3196e2ccc2bf8819102e34c425a8aff10de22845588ab3155e308c5fd88df0ff21b8c42e87c30d5624ba4e1c199174d25e62668c850add25c62d08e8f0b42388a2aec5a1021a157471147458d461dc4697457f99321f245d8455d821a023c2af85a106ae0d6c1ef857f0aba12bc4f389eb11be2fec4b8874514d63d2c2c9474588de023c2d080350ee6217c27987450b26165c29b86a70dc619cc44c85b31c76002c309806292e3157c2d08a6709a216cc2b48673187e29aa2bfc5a100b6058c707455d86b6157c1ab83df18a200d228fc26505ed11be04785a1054214646f64469944e390a11ac3e5039a25dc4b88be312f2308c64789e715321fe411f8e6910be1f2422a846908de237463c88ea811f16840478a670b0a041c2688568811f168428f87270ec6157411a808f0ad214dc150816c811f157c2d080fb0ac2023c72885250346092a11ac5a102162d0a117c233046a08bc19181cd12f2270a28fc10b0e7e1c4c29a85a10ad2134428f81688abb168428c84f50a1e145407d855c8abf34542af810b0db9157e68a857f014a168401a86251a32133c26685d109e229542af8b130d3e2c846ee8acf0fd5346668a80a50b42149427a80fb0add345605285a10d1a189452a80fb0ac6336627a852494ab15fc2d08a548abb15a42be852484cf13342ae82668aff1684533810709a215fc7e88cd90c4915fe53384d1020e16842bf856899d72a7c2cb85931a0218942e88613006a29ac29b800b09ea018c2928745099e1dca66cc5330ad132d65ac8f17077a0b0a42ac34510a9323633f87b118192ece35387eb16092dc644380aa8def02ac436464582162b3c0b385a1164e19140b6817502d204c40c186f70a66162c4a28c6308120dac5b946f78dee060c2b58ecb17f2163c3138d148c8b1684085874d14ba14dc32287ea964f1684085813d0fe205b452e874c959f3ffc332813d09432dc42d0810b094205b41a2808b196e1dba53ac7b5136d29361a589db969a05aa4e5cc251c8122c61e38281095a3464155416781aa12ec0b34815824e0a0c6f345b7964e317a1fec0df023205b20b3c0d506ce0d6c0b387b30f6a0ff42db85f287fb03541b383fd1ffe0d3a1fec0d506ce0d6c0b387b30f6a101c1fe4619876e0a5a0b3c1670891184635887c9059917ce31c8ace8bdf21b42f9865c82cf03541b38611100229dc5fd81670776162a0b4c5a11395059e06a83670c2220045368bc914de2efc220834f080e22c430c886d175220542f985ef03de05a40b38ecd0add22c6203865d0c3318643588d368c3320cc69b84750f922332308c44101aa101c31c88b10b96197430c861103da05a438048b18c72035420382d70e0605a40f686330cba38b41e081bc912f149c2c843bb8dd219cc33f8a4c87471ecc32b40d588820e8c2f888fd07761ecc3d8810d112e02943a680d50b4205c206ac10d02ca035244bc5a102e920c633e8a2487770e8c3f788f10d6223f42f883bb094219fc5d944a18b4236a21ddc3a30fde23c447e85f10f921ffc53b8bfb07760b3c44b43bb8d62317c08543a393b633fc23d841f09420eec1d187c910623ff431c48978b423a0a418c9db19fe101c20f847b09420eec53a886d0e4a17cc41884488747101c44b85c10c721c0c1d188b110d9310617f8d650ab5234e0c38185091a30b245ac825144e29fa404c67f1d911e4655b8a1c8c470f1c79744138f1a104a2bac311095512460408a331a6510961e48ae487eb239421283f51082234c66c43f58922109422a8449006a0fd444285750c46162c3c887590d17021425689e717de2f8c5e88ebf03a115d621288e50ae90fd621288e507ea15d65be886c87eb12443ab844911ca1a2c459862b0b160fd40e14491884a112447285750d16070c34b884116fa21b431183f50b1510964728425092221b422488b5078a202401a48b591ca1a2c34b857511ca1a5c2ce88b4982f376419b449191ca21040e185750d1622cc4438490884b219447284250aea112401a8de1110a18ac2c58791101312bc4f489eb18462fec3ff86e70f7e31023c8c3df0eb110960e188ad0c0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x168434c802b0d8e1bec37f88511f3e042c01b819102ee060c013808502da162405a41918056168434c86c70b66042c0c88b7b0b421a6401586c70df6042c004813b149e165c30485d08323042c2d085cb0b9a3842015c69902161ca40158d1d0d9207ac003819109b21e0a0f5c10b0012168452e810b02d201945338729089200ac36484671a3a07ac34c80090b421d3439c8ea90e8900ae08580090b4216cc015878194ce002c0b4876980aa165a015c7690b66112408580f10b4200d43c0813d005605d43c7c36b136d00ae34c802b004e1e0e3a28c868f0316cc34c810b001216840b68595004e1d123b4c5a10d32042c004813b1d0a3812394c699021600242d080350e5204ec364865102e21bfc37d862b121e12ea394c699021616842b585a10d321ca4533813102161da43a247298d32042c00485a102da1ca42d985950b2e1d1402a802700151ca62d0810b02da002434c8d1d0e521ce43b9ccf90e8b089c21182128e73164c643805509b2002a394c5a10216002452e472187be02147c7819d17cd1a163e18fbc8abb14cc342856a867304f40988a670b420d6c0ba802b005215a429a82e886131b1c18440f181e21684085823884172a2456d8add0bb628920e4c70f0e220baa086cf130dcd03c6078810d0b42042c19c816d0b1200d40e48cb70ac107262ba803481e3168407884ab095e16241f18b4d0ab903c60788035021a16844f389e913d62f446118bfb0ffe20046f886e70d4e16cc0be870d0f8e390c50080370b42042c11a8e05097e3c1456d40f1821a168401a81c90d8e3b1c2d9817d06121c343d9810b0d3238140b681690df6118c09b800d0e52082c253872113ca279c4f48817199a237c611885d0ff21cc43e180f10e160b244ca826d05ed03c601a87c30f8e390c3858949132a03c413682fe84170f141f18b0f03062b0410587931e2d1ca61eb881b0e43129c6ae885e821b168408683571c3d1c3609e834b02e51a460cc81d08b1304ec231813c861323a434b86fe8393042c0e4428d8f92068a0e4c5a1061205b409d85a11c3e00240b68169001a07242c48690839304641a58465006a1f241ab85a10a66160c38686fb158218ac1f18f8b13c6279c4f48c8f1856237c6118323064221740e4822d05920b2c39c870b051a26140248a8e8e1b0d2c23280350f921c341ab46919946384c2c745898b4205b409b8e1f0696119401a87c906ae00dc2c486910e1b068c34b46919a961bea328c5330d761652303c2e3057916ce00485a102623b422c2c6511141160601a88010ffe1c5c3e38e4313ee28046dd8ada8aff17ec42e4561937a1d621d2c82907e90ce608583098012168452e817c8497280458d40098e7e002211cc3611c3d08d601a8cb70add08be01a87ff14e2237c1f28e1514f226a45e8850b0e42217c15880211b7627c42ed8bb51bca35bc2848a6f011e0a0c6898e93019e14bc43d878e83d7168447d8eac83471ecc5f887f882bf38ac3f786bb0d0a1bfa004c10b001103ee14282aa80a30c8c190828503d50026028803500121efc2d0816d0b0a1ffc0d1856a80a300242d0810b0d3205b42c2856a801303ec00486c900a103ee11c85a101f60234027800902be022c11a8037006a015401c80650f7e0e94117829f0e261c5412585610612118c25689e713d22f8c4d18c230ff20ce403281d3006a16842bf846f0f3e23a470d457f86d605c22b0c7bf0fe2119c25689e313ce27a45e48be31346308c46688cb054a0abc3fc87390f02157e147892d0e150e962d080090b023474348810b0ad508e6353823900a3168407d8055009e0a7c0048051006a096c085869902e20cac37f830911a108e62d080fb00aa013c353829f0e2608bc046800902be022c032824b0e2a1a9c2d08235006e00d43df833902e20e941a28463095a278c4f389e918562f8c61181d103a61fe411c83210f06268c237c2af05620a141c5801d1f9d0e9601a87bf06d61fc43598467095a279c4f48be311be308c0e987f90f661e8c7298c2f1b810ce601a85610df61c34315424b8b4203ec046800902be00dc1258034846b16841ef83e51c55002601a80fb011a00e400480650f7e08d47d386af0d621aac7cd87eb0ffe1c5453c8a7114ee26a45e88bfb1cae3e7437485d5144a27bc4ff84cb09de008414282ac846b00d401b87bf01f608d402a8051009e168419c86a71f490ce601a829f04b6121c1848482846b022c0468039001201941ef8cd10ffe1a2c53c8a7114ee25ec5e88bfb03a2074c72b8f9d0dd2180411d83a50bba19245ca40fb81f616843b782350ce6099e01a87bf15f9092e3868e2a846b03ec2d086990edd08be02780550b21068e3398a9c831f209c1fa415f8216057a0b1c33914ed057e29985cf0f7e168401a856b0ce62bf4125410784ce198c26884cf00161c4c3ca80dc81372f940e9408f87ca2f543fc405b8f16220201bc5a1011e00dc02d809b14ce11ba01bc15f0ece1d8c39487270e1e023c2d08035020e04345738569031e19cc299853700160a8401b85ed0ba213c42928adf0c0e165c09e82e906b639a44f58bfb0dc61ac4117410782be1ca4393870f011e168411a81070ad214cc29b82a1031e002c01b85ed0ba213c456f85a102be1c9c0478235020e15a429987290a6e0a840c7800b006e17b42e884f10a4a) (ReplayFast.packedGroup 6 0xb5c6a886fc934f06a407e498999160e024c2c6fd04b2081c315449f8b522c8a24ec49d06fe127a2bbc5770701041e08385948f0305043c049798b362b3226ec8fb09b925c66df844887f70fec56a4949809e2b0a192c463064919ae2e7866a8a27144c5c74947900223da496c59d1bb924563588bb28d7b172c35e48f98c12325a46ac0eb198911c63e48c6682f711c40bd41c78b3a071a466c7c91b1114862908dee912f16746e643bb86ba0eea184c59d06111db60a5876c8ca3167432840c58be20312016ca3500591fd62d38e448f07169c7b247758b4e3e523b7c8511d0d1d4642887f485e31fc4178474b8fe23d7a309c3511de910c62d78f6685c31674713429d8b4a3062109c59d1c51057e2ce815e825f0d2c09741af8b4e388a06cc0d9042503e62188cfc806f06bc01b835f0e9a03e404b82e105390c161018ccf04a50b8630982e10609184e06a82e185c22daa2e9c0d508a10826400875114ed00de3c1803682ff06ac101825281ab0e4c18340d184b622a419a81ab0e9500de2d581af014a0a74394874d01f2022c06a87750f0618e446688970412036406888d5140e05fc01b82d70c26185c2c8403788c6019457c86fb0f921a9c3098b730ffe17441cd876f14f229b453885d30f622adc5e48bd1006e129c46583d313a217fc28448d58c72061c10c85d10d821bea44bc0d5035e1d3407c829d0eea1ca43c18639119a118c052809711aa299c44b48d5940e089c5b981b305ad225e31c80b700ca061c0ea8d1d0e021bec47788fb0ce60b5c34c87c90bee1ec43ff881514de29b45388a1717922f4446a86b316a214142a984e3112d23563d885f70f9200dc465883310e6186c5a88b8c919b1d3404b81330406333c50382551167061c6a8484584aa061c0dc479396e608940d58a068f07002464689b68f0332c436c825901b2335c3a4859083f721cc438853081ab0d6c06a81fa8eeb0d146d247738266094a3b4c70912091d164778d52841f083c400418988ca06223a1c5a717d51ce63d08e32835f06bc394c43901551916611864510011c965e088a48e2b1b34582468f9106221444387570e2617441c087750e8606cc48a88d5078507ae42181ea8d170d7c2d68aac8c8b1ec400445b986be17040ba45b38e4a21b22d0c18d03dd148e23287c91f6510de36c848d1bea103e2468381077f108c12c43bb920e103a180cc231fd506be1df835b068a06bc0c181ef16b2162c31c8ccf08c626dc25589eb17f60eea0d7c3bf068a0d6c0848a6702da26dc5b98301086e16ac2318633095627ac5fd8523036606bc00585d10412037432f822703b203cc29e80dc8a470eec3474437835636721dfc10902d6299c0c181ef0c7226dc21b8c8d00110c166848306853b2cec084829d169a0d5c533816a853b0c142048b4d06ae0014082827303be0b0c13f829d077e0edc1de85230f92349c0b58869023212f42328de68a472d34204835704e61d640828d270d1e21a444583070f2a236a182c409169a0d5c182816b065a04d2182c409169a0d5c07c8105001604d414982c30eb20c1461382bc89ef1eb45e644db876e107c2268380885323e445941eb889a05de21c838081e31ac401bc7c915762bea015c7eb11ca23745dd85b8804f1fac46e8b0516aa220c4428887092e1c4c2e883b9085100260858037004e03c400485a1005600140bb813b1e9a136c0f5817102da0d3c01a84f70d4e165c271850917a2290c37486730edd13de0868cd109c61f2466d44db812e2faa0f5c1eb0dce12de7a98a4a83d71a9c2cb84e30a123d4c506417781e205dc26d84f703d60f8425b41eb805605dc2d08037004e001401a84db09ee025c35785230b66279c4f489eb11be308c5fd88010ffe1ba43bf8673096e07ac42e885f13fa1cc438b8a208b6712b42c489d88a47136c35385a10012009c0158177000e28345e88ab7148612b437485890ce616542cb856f137a14cc26b44f7804e1abc353803501e200dc00485a1010a0f7c5f784ad0b1208ec2cb81d109c635c44bb44db806e009c0bb803501e2195c66886e70efe292c522897b1352282426d808507be05a428581d1055e1c6430081991a25136e01a802702ee03c41fa86e714962adc25b8e69164d12de01a8645004d10a627b861a87eb119c3588c4707be2b3a19cc82b07e9093e369852283d715bc4de84bf09b63b8c3894177889200dc013802b001a001c078824f0ce619f433b81eb14f229c453b897b17a22fec19c80850a16142437385f9077628946c289ef13fe05dc26581cb0e0a06642774339800e060c04b81671b0a31c42e785cd0c7a318a127c1eb14ee2fec374802683d700d44ee85a106b60ce40b841918da61b345c183f482d3021408640b584fe018415785971a2e269a015c0090b4229740b4802b0b42299c0b88037006a009c078800900161d3402a85931a02149c29a80b503221b540dc8bf90ba616cc113824f03d610a4117c4bf0add07ae01a8027006e1d3403280f106b60d3c6388449096e1f243ff8cf70f6629bc538822f199a2efc49b8bd1108a3ae47ce8e570e261c5471281ea8b67168467c41eb93e2132c131801b05fd06467ff834f07be119c34540b58db21b4c5fc87730ba100ae53380090b4216cc05a402780121684085802b0d8e16cc0138780816b1da4005402781e2)) (q (ReplayFast.packedGroup 6 0x1cfc60b40d7809e03140d28dc912060d240ca80df18e2111464587b301d6251c5388bd101ad06861a4840503de060c13e8c71191639320cac04f018a101431b8b63082e008c0ca40c5818a18dc0d088510d8e280a0d0c04f018a008c1e787ef0c6e068404980a308ee168c34c8cc10a6e0f34273c4cd0acd0f3e6a680c5809e031401183cf0be217521e7c04f018a0f3c23bc1c108890f3e02784770236047c0628083088a378c0af89030f66298440080e714de29e453885bb161a2efc4d48bd111be27c46f284e7079e273c43a889d0eaa142a273ce15055e0ac47ba89c704ca139a23bcb2d12b229dc23b87d4914f1ecc2244477809e2cb4062802314be1ec43da8903068611da3eac4451bc6240c3d989468ee71ed4530463d9b1e0ab22eac3511b3d139e2658504818b020c02780c50fe6256453b88511bc6139c31085d516ea16a426c45d58d8e374c453836d088d139e041804f018a1fcc4ac8a7710a2378c36386fd0e0216a45ba869a818b21446f18083009e24843f880eb02ba256453b8ae1018913664288d9a818b16a4062447f8ffe0e1e0018b0d1296390c095416382c61422186c5f91449013e0278449088a1ecc31e891f08fe0c341c3867f09b2162c783820704a634ec73c86a7176113664008a6f14ee2efc5fd86df0d5a37aa1c3c91f0c7a3c1c36b430d88fe247c31e8445009e1dcc2248435070e3c1c07587b30dae3dec33f8625100229bc53c8a77142e204c5fd85590ab60c3436f84c10d4e193c2738e2088ff247c3b9863d009e11142248435070e3c1c26c847e89cf1894032807700d62d6449585e71b961722186cf7b0c4a02dc07084e702ae01940418c7316b20e040c185e700160c342e844e7823a22ba23fc6d70f663dec2c58625100229dc5fd8a7111be2f4453c881314de2efc666847f16b20194284850b0b0a17543ea84e701c2055c06082fa8fab00843ea45d58baa24a640c88a48b0b19dc2c286de89cf2bac27385ff13e21d5442b44d98c7a247c78386d7009e111422487b309b2096c333c6a70cad136621a863d123e3c1c36b8445009e1dcc1c38667097a13640a58141042e0db4425c85316b1201e3be875a8fab039c17f46d7998e34ec5604667923e18f40278449121a162c10384d88c7b247c7838435070e281c0c381b90a3b281c10b82568777199c1038252861b212c72c830c809f1114027814b009e0d4421a8387090631c40d58035089235ac47b867f0ee603ac3d9825b0d4e1b7c3de8a41058a3c02027c0350ee6112421a8387009e121c47a84bd06c6147433f83bb088203ac3d98381073618f40ab8953199a285c5df8d4312c2307c2ac88a10b86195455388808c7b046421b447f8bce085c23f863c877710d41c3804f090e23d425e83630ee6019404183bb070206ac18f86cf9ef618921ddc435070e013c24388f5097a0d8c3b9808300ca201c1ca81ef0c4a18c41dd451d809e23d422086cb086a121c1c081ab0a3a3dec56086fc83bf0e541c98c7703be330c5ac4397824232e2027c04f0d9e0e5c42946cf809e1b3c1cbc441000e11e430783968d9f0d8c21a83871e0e31bc5ac84790306002c10b894904a512c62598f9087df375477e439782fe31c20a8c53f0b25013e2248773006a013c1cb815101d61ecc7b08d8b1482292c4098ccd087e2584367431f83de07b40c281ab070105460a8831e872f054401a84490cfe0c7e47b89dc82a300d422481510cfe331c56088f71e8a12c41f741518ee61124027815111ee08020a8c03501d61ecc7b081510c620c7c40989bb12c20e5c03a86cf9b1605645218ddf11be396c57243bb963e06e42d2853b0a2a163a1cbc81302ae04642d281b9072e2c7c00687d519350c7e01a815101d61ecc50e8a4b0ab21b7c29386a70b4a2c7c28a87d50b1d054607587b31ec2020c5d784c502a2254c4d081571ade3794561415181d61ecc0418baf098a130c7b08ccd142e25842ac8151072e292c36f86a9063d0e5e40989a902ae35bc561431f8982020c356882f16a2273c0908d6f1e4a055a0a8c0eb023a0b2429681571b1e25445f68c2b148a0c6c18f88c30dbd02be2e78cbe809f00d43b98449077603ac02786390cfe02bc59d404f920e10d41c3804f090e11e41ca83970bd61b5a027c441009d02be31c81510c75013e21a8387120e12f41b18773070206ac027858b0d9e3d12027ca0703da349c10b8253009e02bc60d46d78dae21b23b9c773123f110423c488d991a1122381c88d05ae35543814773886a0e1c638851d123e06ac5878772909f1e2429846d5818624a2333ca0703da349c0c38185001617441c08ce719ed160e337866704ad0b963e48b6e841b009408b40dd8a7a03741728670826704cc005820d04b115e63a0884e89b33c1c12b82530daa06e42c18579028e183c5fc84d91982159a561cddf15c9226e50b8bbf0ab6226c40b84c89577363c15747bd82961f8c6ff45b78f6216da3d9c7bd0f6600d2557c0a30c4a07ba52dca5b05b11e1647b8c928b43174456085a0862f1ba45228c23149626a403f83e50f0a1ffc18b82ae955b3bc4370475d84fe1d7254ac5a30df12a3e3668b82807b07340e9803d034d2a261638457064103ee51388b51516098407d883c94bb06ac5ad4a5586be16fc6bf49ff8b52355a4fbcc63070127762d48d529387) (q (ReplayFast.packedGroup 6 0x684165823285ab03b40728b0c859f1f2435885b68513121c36c8f9084671fbc6a641a1801204143fa83670f6a0d3c111804f07ca0b3c6a683db10a21f245b68a6f14f229b45388ccd135224e45e488df05aa11d411981a1023224cc7848288834311d400487b50b4e05b406f8c7d12c2350c01c828910ba20e40d0423388ea1f2403282a105620abc6b78e6d016e09941418eeb19963a741198eb485ab1fd46a684b50b4e002409d86c90f0637147c88207001613d40c942cf820a1fd41b380090f6a0b2e4008a7717f6098e6c5844884470d843fa410586b604120f4c86f160906be23e8335076212f2082c1af0b4e35ec08282a11d19069627a81ba81f703ec1b988b482cf33440cf40af90a21792043c3d91bad01461328d8e809f013c02885f1033e080203ec1a505b10146028807d08921ecc0578009041216aa028c07d08921ecc02880af09b20824004407d815e002402880af06b622343a840518892013c057816700a22d3403e870d0b5624346e4407d815e01445a68361080a112400487b1009e11d43e487fd14f229dc49c8bfb04c608e40b9811914ce0c8c0178fdc80a311240578051193a098c3228a4480a3013c0578167089200243d8880114de29e45368a7114ee24e45e48bd117f6098c11184750f920e7c40a808705961a0433c8a2501e201440928b510fbe01f428540f189861ee2043c0090f6220045368bc90f9211d41cf8a7717f629e449c8a6f199a029404381e911aa1ac453480f112c2232c41c89d0859711d43e488150f6220045368bc9073e29e449c8a6f142e308c16586b30756205c40c8a2500a204945a887df01da156a165c4750f921ec44008a6d17920e7c5378bbf15f620e463f4263815e0024224804f059e16aa111c0af027a0d3c6d3408780121ec405284750f921fe45378a7914da33344d48939179207a40b688d512c2350c1448127024a021c18e82f905023baa043c009199a2584052830b0446000c067893f010e35ba111c63704c60ab41558015078a1ee40f78223133d0a263d887c90ff229e449c8a6f06420c8c49d80d70506363c06784c70f7107a63e4811914ce0c8419180d71266003416482830512000c49f808683673ffc0cf41a593622a9a0d0c1251dd60aac18582f8832b166c0808f5481b31e5c2c740d785961f0c19040d382b2057403a8ea6818b047c08d8b0c815f02bc0d28407009e034c01188f11a8a162c062819f08921114220836d1a6e0b04319865c81a702bc0d2858b018a013c0cf80d71b920d240d088fd11e2214c35880d9088a31c43d98c8b032a034a06cc0d70966372206bc0d7015e013c062819f088a112407080e701b217442fb81e9088206ca0f4c7b3139619f47778677125628944008069191238ba06cc0d7034a101c22280eb01be02bc2c5804f0b96061c57a863304523614113837f015a0364266856c8367035c0d28407088a03ac22480df015e162c02788f11a6e313c32e85ef0b6618cc6c287ed000e02b41d182b881af013c062819f015e06942c58407088a035c47888a70892110469b8a610cba019431940d783662fb452280d6836702bc0d2840702ba019467a863303650696222804f018a067c0d288a70cad06960d2804f018a067c35582d50891069602780c5033e02bc0d280e101ce07a41e18625114e303432b88010d561abc53c8a7110262f445ef892b118e17220f4c04f018a067c0f4844118e211ec45383cf0232048c7d783491e290f0e20280af03de07b40c381b38ba206cc63843c18ce632dc60641e9818a013c0f4819e8747166c27884f50ba203cc26680a30a6e159a15cc59b1ed6028c005814919d5035e0628b0b009d02be02780af018a067c06b81e9888a06f61228b0a81bb250c4be40af9a3e111406e88eb018a013c0cf864705aa06f424280dd11d61ecc02780c5033e035c0d2834901be03ac638868d191607a41e781a1015e0e8a0f4c1191f5e0cf20dec04f018a067c32380dd11d60b540d280eb0d1a039c07080df0f66048c1e7880114f229dc4098bfb0fe623247828a250fbe00e403583a30882173c02781ef03da060c0de83bd09762ae20e4c0691649037622480c5009e067c15c8c71090236d422287b301ba07a4075836d14c2019436687f10785037622280c5009e067c32382d5057231c424081c90d1a11143d980c5009e067c6e48123079e07bc0f682171c5a0f0479f86570d4e14cc46e80dd0af615aa1e7c0651f910f0e0f683c111b90ae6062804f033e035c32380af05721a3422287b305aa069406f83a387460b343df85330d9a166c71e850d0acd0e8e35385330b36159c28684cf0fd638f216ac7b31002195c6068a790d5e19f440985c9144a38bc03a80691d4e3b5c49542b9818a013c0cf82d5041107a602781a501d60d5206bc449009e03140cf80d703d23514222836d0f66195c35388f1090a1fc413ecd3711b907a602780c50d62067c1d1844481a70cf40698336839303fc11081e881af013c062819f034a037c22080d700461ac41a48dc9088a33fc3d98c71191621a40d0809d18ba06563df82cc81af110420385cd009e23c46a2847b1a6e197421a8c710fb2076415c83c2818b013c06281a501ae008c428835501d6378a06bc195018a10141a48dc907e223dc220844519fe31c406b837f1916019472681c905d6) (ReplayFast.packedGroup 6 0x29c433e881317a22f7c2848b6506191a0e4338de08c7f00d4075815d0c7e00d407a86e914962adc59d80eb02ba056408e865583423b622e3c03501d61ecc33f8d3f02b2171c374463f810603d22e3ca411496333455b8f2905f514be1aa80eb0f6619fc118804f0a5e241c47a86e907a23d845258ae510260e8a297c04f06aa03ac33f852f16d20d8a297c04f033e03ac33f86831b460f94470435586aa11141adc67f04620f243748a4b10262adc49289cf15ca0d6c074862f1bbe019c61c4355809e0d541e582311b16292c4098ab7124a273c1ec80f486ab19fc1aa8f268a57183c4694355809e08c44098ab7124a0d54289cae50dea10fc6ef83fa87b31e9c317815902ba04740d04355878e2cea118c3d9046104d609a8a4c846308c41aa87b107ae0f540998383078a144c27c88ee8a271ec431c83dd09f3119c2ba43dd8d8e1bf416b8841175104ce11883d307ae2cec1ec86c9070608c41ea83dd07ae0f6431c83c507a62d340f681ab070207bc2948183083e04ca1eec231078a0f541e983d707b218e429483dd01d63cfc29584f887bb08c43d883d907ae0f541c283890706144c17f8ccd14de1ff436483dc8a27144c295c3d90d91144e11883c507aa0f4c1eb83d90c72144c294c091035207b2289cf3f09f32dcc0d585b088f72ef41bac14506e90f763d887250c7219cc37e88ef0f92137a1ecc3890cfe0d543d8872486eb04fc79f435584620f4c1eb8b3a84630e141c4837507060f1402783dd07b20d5423d8b3b0cfe1ec4118447b88f21fbc25e8a1f0f0a0d241b087b301d60bfc4dc8ccd166a256450d8a6f15622cfc07584790fde1b2c23d86730dfa26145658f0c88f703ac3d9804f0ab2228c3c4865511020e8c5514355809e0f641ee8383078a144c3f7835519fe0d2425e4355809e0f641ee8b3b078a013c1ee85130fde0f641aa8361097a0e0c23d838509f21ec43e48fe51e55144e1c2804f07ba0f6427c8513033d0d561c2804f07ba0f641aa45138f621ba45818f2a86ab008c478812306aa1ecc07582ff1abe056227cc6730cfe1fbc6e484f9004636dc5bc804f01021ec401f87f306aa254c0758efe89f31fbc2d58eaa89bf052c3648bbc8857130c39142d3895612bc22d824b87ae170a064c2c9019109165e889a316ee0ab20d9c3c7095906563d980eb02b21cdc096c03b13762adc17f82fb095e12ac1c280130182137a02cc6a90dce171c0d9812d0cae334402c819514ea1e420fcc11902b204f20cac7c90f7e1d6c53a80090b3614d42898593029609144db4059825a1aa466887c90f7e195c0d985c70c8e1ec43d9879106821d6c29a8847032a343402c842b111d04b60d986a90ca62d1401a86a90dce292c409819f06c635b4405812d010207de169815c825b04b46e18c7c83cb01ec6c641b384961aa43738a4311be29146118a41142e17141f2885d10be20d441c81e500f201b40fb81b3071e07e438b871d100200d42a9852b171106ce35486e70496290c46f83e510ba217c0f28085048607dc0368079107229146118a4b156e26a44bd8a41142e171c0d987170e3a1c7c40082ab006a154c29587df000625b44cc803d1b6211b6734819e83671aa40f2806d00f220e441a83e5149626a44bd8a410b8e07e41c68653055628844b58999007a06cc6d842438efa2c7c3e08cd083f317144128a7b13be16ec621887b0a5e07e44ea41f78d521b9c1258a4311be0f9442e885f03ca02140368079107220d45228c2309f221cc78481f704861df47eb8b1e8487292c4c6897b1482171c5108b1b0e1625ac58685c3007a07e42368243018627520fbc5c50a5218fa0f2c839106a0f9452589a912f629042e285c703a6074415782b1071e012438f801d03ca20942948a210e1625ac4cc89950b86069c6d8826f03ee3ad20f2c5c503ca29fa294c87b148a308c5208a171fae00d429487a513aa05e42ac424b8d521b9c52589a912f6204c2e386730cea00d432b8cd10f7e1f243e087c50012092c3c8878300fe0f9462c815d03a6074415880b9002e010c1798a588f2300243738a4311be29145048a4b102602042848c3717be39740ae80b918f51e0e00480350b361d6c29a8895137a25e42668115048a06e2125c009049602047bf424b801229145048a4b1026057406f84a30a122f7c28584ef0e32092a3b9ca7312ed16fe2df83531da918be074862e8ea30f541e485c28e9f1d3c7f985c28e9f0f2479047399ea629e2387c48b14f91a3626384ab1e7612ba32ec3df17fd191616e8f3c8bdf1ec43e1873910ee14a456b439f86b603a4071839e8bcb011415745d581be303a2dbc1430579166635386b10fad15ee7e98b1a8adb0abc39a87fe8acf1f1c3ff450d8f5a200214dc8a9057a165c3a7829a89b31d8c01544c787923ce20a8c7630eae1fa40a844b581da3a2a240c9e513d2285c5f6855b0aae056433a80c3161111f633f84af0f22156a23bc3111f1d0f3e27883ce882f002401a87eb03e21fa2203c1b90b2110162cd87630eae1fac29a85690202148466c43cf97f2128a1e1c0eb0ee50eae38787e9028614fc2cc43a386b60384073839f9bbe1f7c033815a86b705740ac80731bbd0c2e5888e2f001e03847f04051810e0ac402882ae8597354c397861d05ad08ce5be8256834301ac73d4105820a00243fa83670f6a)))) (q (q (ReplayFast.packedGroup 6 0x12bc2fe85f907aa072c2818c4312ba007a170cc4b024204742558c0f13ce27ac52c8be317f6005c37486e70396074c33b867d074233ea025c08112260b8423283c90956312c60789e713d604840258be317f6072c3738edf0bfa25bc0d348818a4600d242cc4ab095e116c3a8472b82961caa418c9030e6b1674379471b90621ba2347c4090c7214a2338c2071c8d160e1f983ff0701141600b8a5889f711440a2825285c30b840408465095a311c60289e713d21aa43568be317da07446fe87a717290b860408461098e2ba46238c0513ce27a435486ad17c62fb40e881d31bfa056c02180171c91057e3e187c70e1504ae3d588170cae20046068a711dde237c2fd885680571ffc6768cd114f229c453b86ad10262f445fd8bdf02b6142c37480b90ae6253c0954019801200640af802b07c200d40418f0b095e26dc4f389e91346308c15882f310010a1e0c386d0803300240af802b003200d20f0c83d10b1071e34c8035112e1b240e381e3121e2b041038671119e160c5c581d91ce5006604183e11e16275c4f389e913462fb461182b1055e2cb44008fb90ada006402280b91f99062e6a88bbc805700ac004410d96e21a3a015c1e10106057c0158a79048a062a015c10d03c2057c55b84ab08aa119c015418b821a07840d9803502be1ffc400877f0106119c1d987c5189626dc0c5811b1be213ea0d9c339091600aa0b7c45f0365043601a815f03c2020c122810d1dce3e3c4f389e913462fb4611816f165a200400c811b023e1ecc52c42458246118c625410d82be07840868639048a29e455b84ab08ce23bc1704245821a1a640af81e1048a119c47781c6821b00d40af81e1050e04343ff428794f229dc4098ab717f62cb4255823d0dcd043601a815f050e020c4008fb90f661e7c1228459021a0f4c7db8a4713ce27a44d18bed056215b45968019018a2c6a086c08315ca264440887350e6614144aa8b2d047a0432122c03502be20043cf87b31f720a1c0418c4b0956303c08d811f13ce29644d1801900360ab4122855e8c7b266c04187ff1cc229e45388813135218f459642878106117c1e384ad15d2279c4f489a317da308c15882af165a20047dc856d00320a1c08d8fcc8c7b047c753801900360ab4122828e83c300240f0815f010a0f7c01a8ee71f1e279c4f489a317da308c0b782af165a1ffc400856d0032011405c877f0e36249a1ddceeb0c79078601a815f0776078443dc52310ef0ce4246802a877707840a58b5b087a0fdc0d5848f02fe3ac41dd418b8106057c62584ab008e062c4f34867892a00aa0f0c1e1001120fe6168bbd080618ca063c0c101720bea05fc0bf018e0bea415c6390c4d07860f088258c721a640f1462791de38320f1c59d09fd0786041803502be20940f087b31002298453c8a6501ce204c55b83c707a6056c4928ac283c3057c01a81150a461b6412386270b162fe4103822703c207640f18c30848f1ca408a882b0c1e349c0c181ad048e2fe4113482b889610da412c083006a0c34412450593462f447dd82ad00421412412c1150eda20944138227040e162a412c825104f052c57a876d17f206e42f584031779209608a876d044e3e041f5820500162dcc05581ab1a4d202e54d8a3d15311fb674f882482bf057c22447d781ce03120afc009009e057c1f280350fae02140da844514f229c44d48bd111be356473682891cba142459b885d1eea132c2ff88aa89df27ec27744e989d214223ebc04f02be0f9401a8085088a1ecc4008a7914e226a45e888df055e39b42858509166e21747ba8965099601341d489f1132e0a3a0afc7d702bd1f66409897b19751e565258a45102628240ad815d17be32ba210c2811a5506be09c8483069e111473a8c71076206bc19e879508411f5e0278085006a00243eac445061b1ecc186867718191ee61f28f090bba074a3d2c0df19d91e5e779879194f220023c4c7bf1cf216523c3c3411d79143e1f18c5083e3166c0048b790eae14d42b484d10a1e0ae42c981f10c1d1e166a38fd31cd51e0e0ae815b03960384021812a8ef31ffc6768a7914e203844098bd117be2d923a0c7c10f8a20420d8c1b10122018a27ec83f108213f215dc7f106821d0442982dd05760af23a0c7f10e1e10241a08759108e22a424a83410f0d1cde1498e8905791cae3bc8f40805706440c7802a8e4b0e2c00e8c328bbb007c2ee8c648e47118c6024289850601b415741b59f721ffc72187c90e461c9424386d905121cac08c871d04b6003400581b518e11cae7218725009e28b43e4807f02b630dc61c89550cfe19245e8827d0d721c9e2fc85088e4b013c03f81230fe630d443f8c371dc230e213ec59b1c8628b43e487bf009e01fc24386d9015e0a24392815b186e30e44aa864917c61ae42fe81d107ca23c413e47258f921b643df81190e3a096c2cb800d00be002a218c7ef08611c8e3e486c710a220043d886991a491c7672180c5023a04841c345679f72159c38585f58f861ffa2d9cab71f6e204c55b815902ba188c492811d02421caa0c6c3e107be0f14472871d110a221c34785b3104e1c9c42088430ba20e040c688ad0be91c761f083c51e861c7238fc69315291c764728e3710da2a3c582468f91061c4c3a088e510da16cc414882b0d1d0c363d98a611002303432b80e114f2) (q (ReplayFast.packedGroup 6 0x12ac257845508b20f5c2e189cf15020e1c7798a4b15360e1434b88e90b3a1b1c5ae8ac10df10e1e00b80e1034228cc71743858dd22bcc42b4321818a056218dc08107c6291a186c04b136d0c0e1ff8f2c809700d402d80170136012c3d987971002039c0708a7910262adc78f82378fbe01ac717409b81020f8c05d8a0d14f22a6c72e85090ffe200459b87330f3e097440885e3013502ee1f1881312f62adc0ad81d1046e3e2a025c0bb00960c0636386990b3a04542ae8ac10df5012e05d8019006a016c00b804b095612bc22a83c50fe20d042258b730e1e322c0a1833710a60c0c161404b93ce27a44f588df18462fec3ff88010dd221fc37387ab0f3e19f444c804a817700d402d8017121e3b4c6f1405b802e016c2318123006a02ec6fb84ab1896039c07089e900d624ac61188010ffe1ebc0af40279e86009a05ec463024612ac62589e9061a0c0205dc01700b6118c09180bb0102312a05dc01700b6118c0918035007e00646fb84ab18960e144f1806b00ee323c6158a59017a02ec190831b14a608fc3e386af074e3b021c2c59d00fb23bc6cd405b80b601f40d94381818a056a03ec07d006a005c080c467095613e44f487af0f46308c1c2857a80fb016c00c844d0682005c3b2841700fa040421d838119161e1c13983030b6e002a03ec34102921cda02dc05b006a005c03e87b309f23fd21c2c30d07661f5c625430d80ee068406280e11a1503565b3874e80fb016c00c838700321d9400b84170b3a0d0439b81010d32158202dc03501aa0e8401a801701aa0c343d9801910021ecc5378a7914ee33345df8ab717f612bc255887f08be116437a838507120bdc17f889d00b603843c5807c861b1ecc27c40d5861a00641c987f1070e035438743938102005c3ca8b0a870f04540a48143001609cc3c3430d80321d9400b8417061a102415d814902863cfc2c587590a66211c26a430d9da6005a14fceef1252172214ac48306c2111421a84410aed005e00b8008850f1ecc54483fd1a85097640d83d710bd091e3aa8857106e3a4a095c12b0ff908be5068a9b0a02217442b84cb07ae1fb20ebc14b0fe21b6424a833d11520a546458381110e10b412e88e28257006c53c40d58eca1fa41a0873702021d6442380d48037204c0968158802f005c00d86991062006c34c80170256214439a412b8036005c027803502561f2422287b30ffa29c45e88e5d088211e434c81d70222086c3078dc483af1674117412b8036005c02780810032120c1a48dc9088a10d463887b31916251c5388bd10a12138c0a586c90b3a3e4414f82e70669006e00b8449002e00d402780810fa9005e00b801b0256220418441c790861bb2095c12b00361a6400b803511021674763850f07c61ecc257811513ce15bc5e884bf1cb904ae00d812b0d3216740f188970c4205842b5412b8036071c412402b8d960fcc0d584930dae147200dc017006a00ac2c0887b0056005c282801a805700d400b80190056148c095844f03172d6c1f981ab091a10dc36c8f910c1e214c78d412b8a4619541708b73124a3cc425783f30356124c1eb85c30256057c66886a704ae080c10b884a817306ac2498f7b0b16281c143851c805700642048685002e00d429186d900560dbc05c8f9110a618cc61681470c1e330433b8f3e817310243428493091a061432881de80572dcc12381ab09263dec2c54017806a0064015818b0102075c28783e3013612bc523801713ce27a45e88bed184639745ef815b0ffe1c6405c838683af00ac30f418b8d32075c0c58ea50a523cfc66083eb072a061c6a8847a84431b2c46941d78d320ffc5be85830846075c1138cc1035213ea0c5c69902fe330411080910ec105fe0bf885307d604fc1ca8187031505fe1088399044e0a2c1ca81870d7e11444e181d904ad00ae0bf80350032052c01583e308fe12bc22589e91e82308c5cc402b82fe0064186850500550c36225872a82ff00640a5876d061a113c5ad845107e606ac0bf884a861b006429c82910eda052c01a87b3061a200432b806514f21a9c55b8bbd09560e4c6398bf708aa06a46168f9119822f64005429182962dcc2258291091e10dc7a08ce70e8e2132342cbf9044a17aa33bc58b03063d8a29cc0190eda209c29c86518122380c4294539803210243b685eb029618cc5ac81b90ba206a45de883f0a6614e22c0c0810ca60f8c04d84af148e005c4f389e917c62f4446f8c2303a2217c2fe8580805700ac433447f8102143c1f187af095e291c4f389e901ce03845e88bed18462f7c23f815a805700d43288311010212ac01588c30cad194604080350ca219dc4f389e913d62f8c5f68bfb02ba1ba437380e701c2192435686850bb20372342c1cb0f06010c65e46778f461ebc04084ab095e131c42c845b07aa1c2c57287c50ef119460408c371896230c015461f8d32052c36481e30c56187c10386510426095402f87488cab1ecc76d82e10caa0c32282c03507430204186409b87c6026c25742e193ce27a44f588df18462fec3ff88010d0a1ba437387ab113219dc33e804b925e215a00dc0350102012c170845d08ae0e8422b845d010200d4090811d06321dcc00d8a470a0a074a00dc08107aa273c58687ff19da29c400d8b86874302040ad8c37187225545f686770cfa2f8c5e889e91eba) (ReplayFast.packedGroup 6 0x7c41058625045e01a400c8017017a14cc105862507ca002403f81c5006a05344058c3719a2195c5a9885f02461dfc39887170fa1082e05e81f10a6e14cc29a81c50416005c2cd84cd09a2133c2e8800b0e261b4c424859700ae186a105c0bd03e214dc0e28019006a01a400480170b3615bc292867300ca028c18b83e50e963034405814d136e217459b8a490f3e1cc43e840bd817a071603481c50a6614dc0f88019006a002400b820b0c4a01fc1f2822f0d6200fc121422f8012005c2cd8019006a08bc2b78673173a0c5c0a585968417006401a8009047e1ac401f820b00fe0f94121cffd0dce316432b880b16a61f043e28a4b023e217c41c89a90e2e157c157423f803200d400480170b3608bc2b785250ce6028c1f2831700b21ba40a58c951486165c12188df03723a8434e422f802e166c26684d10372183c2cb41f18a6e14cc29a80170b3613c427984f509ae1744389800b0ade17b428c8278838b00d400480170b363e8c2b484cd09a206e401f8f870372005c2788ee91c7106ce7e58191802e13d4004859b1c7a164c35386d90292255c588418f8292008c0a34107802e166c004851b0ad2133426884cf0fd2008c0dc860f0b2213cc27a810680d3005c0348fcb00d2019c08a80bd802e166c7d180b98d9a1b4c5fc84e70ba101a6004803500d200fc0338115017a005c2cd8f5480d3045400b80690db22a8400b859b03e101a605c8069088a00d400c80e787c6062205cc0b9017b005c62a40b98296112c7a04069822a005c03380690db23f2c7d1406980d22204027406985220062033c01715410066004801900cd009e3d987fd059a29e453b86ab0d5e204c5fd830b0e35006601381b30032005c01a8d4506da2de2033c445004f009c004404b87ee02e2013c019002e012c123804b0366005c31d806711ca0e940c783390322009a033c1c500ce00d400c804b0246118c3d98bf51bee312c76d89e901ce308c05e856700d224aa0e2c0170b3606cc76340678032012c0918463045e19cc15c8c050dd230e4525807300ce0714409898d047e360c58842b9845e06cc00b863b0eae10143f28535099a158c62d8fa2848f0c945bc404b8366012c36c80170b361d5c3f285350b1e08de2788bf8809706cc43b822f0f6602f401a80190096037c2d98790845f045402541f19f7e3e8a0d9c009045e06cc3398019006a1f240118afd03e108be4408018836700240d9804f017a01fc00c80350f921e9402541b3803211940d98023002e02f411b84a31982005c1174237802e01fc1ef8ff715d108be0a3809309ea29ac54f84068367005c2cd40e188e62b92025c0170945006600b80190b5e1d5c29a8c271fde14847b6401980120064025804f002e02f403f80e103661a8c3588ff70dd5038600c804b009e00d407080bd00fe1ecc117887f0dce1ba4357867d144a297c717422f984a00d2070c4450097002402580191da606cc0708f8f07be01fc4f389e913d62f8c5f68a3081c3038400c80170f663b4c3f8822f0d4e38f42788bf914d625e2117c657006903860258019017a0f7c3ee80e082df05bc2558fb71e39012e00b8fb5002e012c00b863b017a0f3c105c0170b363f4415c40e18fe203820f8c017086104d60398e7e82572ca437440bd802e2de200cc0190d92052c00b859b03e229ac2ca4019802e166c0f880bd006a0064224812b0f66005c2cd820b026a0b32105c0350032112409587b3009e120c0a58667002e166c01a87890b2e096412d853509e213d45cf81bb077a2332095c12b03e3005c7da412b80320d0c241814b002e33a44544019803204aa0e1c7b30ffa29e453b8ab717f6216476f412b802e166c05eca6b05e1006601a8019001204ac3ff8a7717f61ba43398017017a3fdc676412b806a052c3df812b0386005c2cd86a3150e128a0e1c7b30cae20044618bf0826b29ac614412b8f7e038600b859b022a29ac7aa40bd8012005c7bf4019806a002405e80e119da038400c8009006a052c00b859b14d61a7c09581c31c9e15943f484cd1f1104ae3d9812a81c3005c06f8827094502f601a80170f7e07c4025ce4b1981006600b8fb5002e00d47ad81f0802f012c2248009017a1ecc025804f002e00d4040801902463f2200cc0e1006a02f40258019069204d473240e1806a02f4025804f0102005c3d98023026a082c58a8fc91002039c070811f14e216ec5e888df13e23974123850884170064025834907e104d61d0804e817b012c22240bb8b9e17343218f848097012c004400586ae0f141f18b4d026a001402dc273030632d2025c017006a016c02580bb017a38fc01a8017007e28345258a79153637c471a87ff1c860c243e38a011e0a1b9c40886ab041502ee00b803500b602ec04d89b68177005c0258463006a00fc02d84ab136e0b84180404b806a016c00b830d009602041f180bb141a29e454d8e5d0a1237c43ff880110be1ccc3bf85db13be27c426580e7148d012e186805b002e012c53c8813156e3bcc78f80e701c208da025c03500b620043ff877f061a37c400b810100961f443998731070a279c4f489eb156e2f4446f8bed17f60e1c0ae80770a0220b41174387806a005c02d830d0202012c0738309045e1ba42eb8856870b00d402d87ff061a37c4400877f002e04043e887310e661efc0258f231e3e))) (q (ReplayFast.packedGroup 6 0x234a09ac0090036025406e810b026a0286050867f12e5028631c868f0142114409f41358012006c04a87b50412002404a801b15c229e455b8a6f177e037408587b5026a115424a84a7121e072209ac095003603740858135045e05fc48787f080370d342a18b010036113c228814b01fd06161a688ff195903fe454833d05c6262200dc0090a862c041a6809501d61ecc07f867f1b16368c5208a4b199a204c00d82fb02b212541628ca681ff002459d834d012a150c10980ff160203ac117845508a2303c0c28065149e0e642d0422f9df204fc56086d703b30764527421380120f8c07580b4841700243da80eb15c229e432b88130d4e056408c8bf283e3113c5ad845103561b5c294813e83c7096477b883e81431a3c31c81851e7e17ac05041c982fe0f2c3398fdf05ad07163648e70827f04d479f813f04060fac4598258836719340ac82110b6904d634a86891aa230b45608374822b00243da80eb00360f0a088c09d18b9042e004809515c229e455b82da820f2b8400440ff801202543d980eb0b06122416d89e513d233345f682fb058a03fc3f188a881ff002404a80eb1a0503763d980bd94be02ba05ac081148d02be00480811a65028616b83ea812b26dc222800900d21ec404a80af108e02843ac40af86820c1c13982b30c06174c19a40a1900229e455b82db0e7e0d0428782eb04ea0c1c16e832f10a60b0a04ac44b001201a43d8880114f22adc16d83411e82180c09f827316e60c1c645884705861d642878852812700242618b3714a2142a034cb0706823cd2033cfe91182217201ac27f0499009e41a89aa80331f047eb887115ad005e4088b17144a067435a87b712f6274a007c89d103609b2004c0271982042c0078699002e16bc27a8069015e063c109890b0df624b403380350032005c00785af004e330427a810b00d202bc0c7821312161a640df81e30df600247ec80531a9a03fc08a84bb084d01a600b8027198213d4088810b01be019c007801900d218dc48582130232183c0a48d67170a39a2034c03500ce009c08a810b06e2006400b8cc109ea03fc00786991fb228d402980a10d9200240df892d084d009e013800f0d32005c2d78dcf1a39009e0078699002e16bc37d8017001e009a033c01700ce024c6608095002e003c2d786bb1a3a13d448584cd0a490026007800900461b1a033c069002e024c0858cc109ea019c71e80231f95019e00b800f0b5e13d40a480670b21028600786990831024e0078699001e005c0504069801e1a6400b85af03c61b24485853300d2330427a81470b2101a600b800f0d32078c013c6dd1215003e049803500d2009c00c8009001e0f9405a807f102626a43ec8d8705620bcc32b40b5803200d4013800f07ca024c034800900fe202c42f8a4b14f21b9c78286e910021aac2eb87b301b9003e0048093006a01a40138019009e0f8405a8a79153637c43ff88010f46003c11f87d10e62217205cc0d31449003e01a801900d2009c05a8a790ffe37c40498e6902be27a45f68b11001e07243f940b5803227b40134093804e006404983e5006a01a4004807f016a0c5c05c8a79102625ec4d481350746074c04389630bb2060205cc093001202d405c803500d2009c00b8df104fa1ffa05cc019006a009c18b83e500d202e43248a6514f22a6c6f88e350ffe381c42e85d7125d02e6013801907ca00d46688c590632311a05ac0270126002403f803500d2052c05c8371016a037c77340b9804e006404983e5006a01a422484830f66200432b8a790d4e25ec5d2825a816b052c00b859b0126009c03480b5092a1b64178874b0fe20cf4454822f14c614dc2798e7d05cd02d6013800900fe005c2cd803500d200641e083e5020e071429a8537084e09fc05a82af0016268c2688a71046a2002049c035009e006401383e10366062400b859b0db202e466084f5028e024c05e85908173005c2cd804f006a01a401380190172183c2688235037b20040c8c9ed14f102e601a804f0032009c1f081b303121b640c888d3017106ce0a580170b36009c3b681911d8602e466081a91c9613d40318333153e10ba0c8c04f006a01a4013801917f232dc658845503e902e60278019002e3b0c11383eb040e18945578c630722102a013c009037a06cc1058023004e019c35180170321009e1058069006a009c3df80670416008c12180170b36008c05c8f4b1c7906ce10581bd0046005c0278067046e06ca0c8c1f101be33040c88e4f0fd508de034803517ea27a44f58c2317f63c1443f86e90cfa22da0d9c1f101be06cc66041bd806a082c0348019037a019c3f88017046e02e4121c0df0322330211bc979046e38f205cc0170b3602e211fc069006a06f400c422f802e166c29a8c270b29082e1058cc1002e00d42cd84f5028e019c2c885930d4e2e8a105c067002e166c0348035078215aa0f8c6a3038b005c28d414d97420b4a089c3d7095d01a608a8068817b005c2cd811280d301a400b859b017a041c3f584cf1d8a099a083c035003200243df87ff14ee2fec53c89a912f6005c2cd81070a6614dc2be814d1c32189466886e900fe0f9435486ad03a60ac42ec8724829b00d400c87ff14ee2fec53888df14f226a44bd801700ca028c1f28cd10dd2074c158885f1c2a1aa42eb8724817b01a400b80bd0a66) (q (ReplayFast.packedGroup 6 0x202400441c1838200221bdc49100110dd62a0800886e723e4004436d887e00221b1cd8b00110d6646a800886872bc4004433992e20022199c3fb00110cbe62f80088653105400443259ad20022191c96100110c5e6998008861b34f4004430b975e0022184cac90011064e0c98008860f134c00443018a8a0022179c551001103ae075800885e3152400442eb8a9e0022171c68100110b86260800885bf19ec00442dd8cf20022169c67500110396072800881c7038c00442cd89860022160c52d001103b6076800881d303a400442b9898a0022159c67f00110a463dd800884ff1eb4004427d8f52002213cc7a1001109d63da800884cf154c004425f8aae0022117c55b001108ae571800883bf1564004416196a2002208bc4e1001103363d88008801b003447f80cd0d9607c2066c00d0d3623fc00d80df019a119468280310dfa18840b040318d8a0582006c00d11e6080410989cc801b033400d80df08ca34140068065006208041bd83ff101a077a006c01b01be03342328d0504be1ecc36485a9045e003408b8119043a2b043168207185a098c12a421d8d9213fc6d6821d1555045e004846502ae254c4a8895517da2efc6158bd113d20c8c79889651b31003600486c901be119468286730cf21a0427f8ac10c5a081c00681170456046472382638356093620f84988457055c4a9895112aa33346158bd1183e0c8c4b2822a801b11946828ac10d9224c45128a370d6e093408c8ddf04b2391c00681a90356002c6248498849b119448e815712a208ac5e48c12845f002412f87b308ca006c06f87bf0f961f34117824d0ab2149c659815712a608ac5df8cdc845f002400d80df1a0a19cc33c84ff0c422b0431682070456055c08c89c11c8e06a45a7422b80121ecc4a98bed199a285c4f48d4305f6129c79882c9026608ba08bc0090f66037c6828f91185a045c08c800d02ae254c4aa8bed199a2f444f482fb094e3cc4099822b019d097e00d80df08ca341408780fd03521b24085860f04873b942c140cd8486084c066845107fe052c3f186c90b52042c2cb81a9035a2d3a126ca19001103361218213069a006c126814b0fc6002477c88a9019a083479f8211198e0962126c24304260ffc26f4243803607de08780fd0c060b7a00dc0090056006c12181f7048e291413141f78056013c040824300123dbc6c58a4b102607da121c009005607540278081078611120eac36311ee35b20bfc08103a500ae004801b005605fc12389e9048608fc25584af08ca115c4db8b5b0f6a012c7f981d4848f00245f68c23178a0f643d6889e847f00243d8823f0ae9090e004823703fe148c5068a4b14f219d433d86e710023d742a685f90a0107fe11b8f268397074c0e8801f0c02140a0d0c503003e072a0bfc02b003605fc59d80c98012115c22e8237141a292c37486e70cea19ec04a80eb0486091c3d487bb0a8e09344a98bed13d23b644c181a103fe0474064424d8012292c374867b0cea1b9c23283d902b22c6c7ae83150632139441d8a22848f002403b806b01d608dc54d8edb034224ac76c89cf0b9227941eb85fb199a216c1c682fe848700240758a4707ae273c3938a2682ff2cec004817f0056006c11b81c7149601dc6c586e90dce19d433d809501d6342c08c8ddf144a1ab4227843682ff00ac00d817f167507660048ae513220bfc28581e5098609b20e3c009181e12ac07589eb06b22fec68886e882ff301c0ec809586b23442015c02b003605fc22a8465012a23bc6ab869b0c4e071c5ad4095812a00ac00d817f047f115c22e80090f622f144f484af02661bd40eac4250012297c1cf417f801205fc22789b7006232a20bfc009012a1ec42ba402b8012006c0ea8465012a00ac0bf8081078626da015c009012a1ec400480950036200453c881314de33340ea845d08ca143c01580eb05f60e5c187815700ee00c41c180ce846f002455b881307b23b620eac0950036075411b8b5b07e606ac085423780122bc468241d580121ec44008a6f14f2333455b8f8b0012129c1e2810b035a06ac66782d701d60dbc17f825f00ba214c0ea83ea846b08142c1402b80562dca117c5c315ca204450a85311bf1025604a820b91fe082636481f18b5207220ecc0af07c632020e4c69b0dfd05fe0158b5a812b025459d40a1920a18e44ee4095812a084c050815591e60802050c009012a084c075801b08ca16a436480a102160f142c183ff094e3b9401889e917da3c32050c1ad1b5a07645604095812a028209fc4a71aba3a8209ac0090a92152c63f40a1999e02845be810b8d9216c442982111861028621c858316e606ac36b831f0a3a02a46a840958012006c05080e301d20254004808107c6024c7c589e313ce27a45e48be317a22fb40e881d307b21e9c3ef896d12c627346d788f303020fbc1b9832881430f8c040801b15d20256232804791e6273200dc0950036002402387b5009e03ac58a404786922e5c00487b3009e020407580a10cfe362c5208a4b148a285c4098a091f2e0554262810b008e1422085c0090ab2030c5c040a189060d2447b84bd07f2108c0e2401b8012028400d809515c229e440980af0216082c0f840a18012006c04a80dd0216028400481350582006c04a80dd02161ed4104839904220b5c145822702fe1afc0c1890f0c06) (ReplayFast.packedGroup 6 0x3e84479865907c6005409184631f1627344f389e917c6268c46f8bed163e1edc6ac82890842054c157877d01c603a420289c51516205c0f040b98c6e36cc7b44017802a02e41258b4501d608ac0ac83e1002e08f41c2424b817203ac00a87b30456056408c85c70fc20acc2d286d90b2a149c211422b97da009a05cc0b9086e08ac3848b448457125411540f5813e028c30183048173005415983550e462d1400a835505663d3c00a8455004e2fb44d280b900fe056c18a82ae81731b642608075013e2dcc0d586cf18c5009e5228362802b26dc05c8449004e005447389f315dd02e64db8015004e008c224846501d6169417c83e1189a0da405c8ae913d201945f6815902322bbc58f88031f32061c227863118c6092a044c2df0dd101d6307872c804f26dc01380150892022403a80f5095a27a45f682f480eb0054075802700ea11245a28017989a27a44f58bed17f6034c00b42f9802a2d12044c08901d6009c00a8449168a0f8405c8ae90eda0194187843d05f10c3e0a581b917e50be6318844f13ed022603a8015089227245a24027802a1154044802704570d1c3f1814b1e05009e0448015045627a45f6802705eb03ac320846e804f08ac4f48bed13ce237c4f28a17199a0054224845b08c22d1418b80eb02b200ec22483e106da009c13082ff05ea09f40608a5a804f2b944f787df0182030c1ca826904fa009c42e424b881607ba115c0150892275c5a240b981d63b9a044c075002a112423388e7086e112422c845f002a03ac04489e913d62fb45fd81591e0a08f41e786e5168a0b4c05c408981d600542248f1f0226273c2658a4b1026034c5a24075802a2d1420d869b11fe3da403f844907c201d457480eb086d01d600a841b0d3623fc224872f08aa119c1154015889201d453c8ab70956005403a8a79102629bc66689b701d609d40ac830f05f501d600a8075089212d412584c5099a27944f48ccd17da26dc25a894101d609d418b81590ffa07d401d80890626004c17c44cd8892092c25544cb9e0a128e37386e90d56128a262c09907c63e2c6038c4713ce0b4c16f8be311be289c2fe85fb039a074442d807306330e3c0c0424b802a11244db80eb04ea092c3fe89e9063232aa125c45708ba09d46f887fd095e092c0af44c3835a079a260c6d9030614aa25ac80104fe227a251c2df144d124653c8ab704f1123e0a58bbc802b00544db447d93d227ac6118bfb08f6053637386e905be20ba00ac015025b27a46118106802b112425580eb002a112422a847d01e605640ae811900ca04b40a68631030e12266318b5a829b1b44616412d84ea05340968a7888df1b640a58bf2829b05343c244238dd22cbc0ef40179e0a11ba00ac3430892005c20c815902ba005421189b688df1ba4169846e884b0f3c1698a268847046c08f827503ea24f40098c0b095500562248075083205640ae89b7047a116400a8f1f13d62fec78286e5079e0b4c512401582363a9c00a801304ea26b40838a6f199a285c17c842304bd10664db80f392b229dc083401780ea11241a180f307c61f7400b87f1088607e420c870f07063fb46028c4705a60b7c718441981e6056408d815d00e62a5c49583e304ea10946028c471f160b7c35785730831109611e865281e70f8c5e140758d3603cc218834301e601d4224847d13d22fb40ae8d4d00fe1094474447d889209e61f184ae81e701d422483431bed01d6240844901e611f41f0846700ea31340fa827701d227a413f82790f8a2fb458d8405018a3eb2079c0f3090323a46a640f3868603ca1c0cbcf070111ee7e9847a81e703cc23e447f9fa611e43fe447d8d363b741e6c5a30d9207142b886fa81e71a6c2248467177211f431b847f02b204641bb83cd0b9603cc14582930b061d6c15f8c270c0d11fe31b846717da27a425683c503de061c1e6447d88ce0f8c7c58ae913d201cc5f68c2302b23f4c062847b900211e613f8279163511ce39282b088df0b7c512444d925610fe16482fa802f01fc1f28bad19de368c530843f033206743e287c105a60b7c13f84ed002d10fe0ae8a6119da25544ac827f04f2268c53b856d0fa110ee23781d284571fc41154437868e2bba218c5a3086d01d61f0846703ea3134574827704fe09e44f480750f8a2fb41908b1a884b10943df846517723ec421844258b461b2421d88e9045610d422a8f8b13d22fb40ac8119196610942cb443b8d92168c3e48465177210c44f48bed184605740ac85f51fa61ff408c811d024209fc2cb8b1b09e22c343498073086f18dc27f44358b4618dc6a944318b463e2c256863709fe0f141cc8692845723a4115442d8b8610ae3ff880104fe057a212c4f109e619ac485871e84571b1c2d18bbb16ba08aa211c78d05b108ae485822b09e21c7a004c5ef001110662408008882f21e4004423184620022099c13300110d6e1ad800886ab0d5400444158a1a00220cac19500110b3e1678008880f14bc00444058c5e002216ac2d500110ff6289800887f73e5c00443d987b200221fcc42b00110fae23e8008879f29a400440f181e200220f2c1e500110f0e1e18008878312d400443a7958a00221d2c4f70011083610680088747226c00443a196ea00221cfccf100110e5679b80088727329400443899bf20022134c26900110e1e6208008870b))))) (q (q (q (ReplayFast.packedGroup 6 0x9a2055c2b307be01fc61c836300872e040218c20806706ec00a86350b4602ac01986c903c236b2019c0070b46366c00a8635007603a40868065053621ac3b1852503de18cc0198116821b03343c88813156e056c0628d628157168c00a86350076001c055814b0d920ddc6d684f102a2064a055c0cd0f2203a40718813156e0e04346403b802e001e00a8c1b0376051c153803b000e00540ed863b021a063411d86d909822f0c055423b867e2c420c6cfab031904363f8810d0d4208ea16cc8e50d9a1744414843d1e861bda086c63b11ca38dc3b1810c84772394430875683b70f7c03f8b6902ba2ba416f82d312aa2fb45f18a4503a21b9c2fe823b1eb9051e01d8007002a013c15381bb00fe05745f68959148a29dc37384150d4e136424284870dce1abc251889e8077005401d8c1a81a70534346403b8376051c0698007002a00ec4ac8a771dce3384051c63b02961db416c80a30406076c52e8a0683b7100c0ed8f7285b31db4244403b8376051c0698007002a05640ae836d0076019403f863b05b21f24232811d161a11fc53c8ab7095a0f141e383d3063e10441fe42d980ca0b643b681ee85b30fdc5ad42a7800e005447d8d4c828f001c22440d3854e364c153814703760b6433284791fa6034c53c4147854e00540278b0b1496204c0a342a7800e005447d82a708ce168c0dd8d9b07be3e3216cc36d06410a9e1ed8007802a001c60d424f8f660acc117838707d628741538a0a82a724146ab400782a600540dd800705662da431d824f05b21b642608d3f015705640ae811900ca07bc20180ab091a0efa04fc6d90296125403a809f107d0b661598b69019a297c172876d032a057403282698e5207ba127c1530376001c11ec2b301a63c9a02cc2b3019a272a003c1bb019a005431a85a300b2366c7c280070d9236b427881ad0b62186c05188631289078626f876d080617aa003c0150b4603340dd80591b3618d47c281e100ca0a6c292886b0ec625143198007022d089647786c7049e0b5c37c415382a606ea0f0c0cd14c106f61598da281a7204c55b80d302dd06ee00a8b78828f3dfc0ae40e18f8a1d040708aa880e724ac4fc8a1504d214c200ac225002a005e0758444802b07840a3823d002a005c06681bb152e110c0ac815d023601cc5e78003145616ec23d89fd142227c45378a77142e06f4382870709d609a429881df05c6289449188370d6a1812134c5c505ba21cc1d141bd837a201c0a38017047a06ec54b815d00e6056408d85bb13e207845e7847b14de285c00a80cd04d229c446f8b1b1a820b6416e87c5082d0bd60a1818f001507861128015002e03340f082f484f3112c3874147828e03ac2228225802a005c066831104f208f20ddc015044a005a0a3c01505f20acc36486730b461bec485861d1a9a08f40de8017019a0c3c48783050ffa29bc53c8ccd1026051c08c81a50a761d6a0a3c2070d92055c03284b31b8a34ec0a381bb07da0ef422284bb0aa90c3e00a82f905661b2433985a30df6242c103861d0c52353411e8017019a0c3c08c8c90861f096412a849311a206ec7cc8374860b1efc3e4834907ce37ca17cc23d002a005c066880114de29e453b8a1710262fec0ef815906c6149c08c81a485eb21446a642d99636132441a882c847b005c00a804f05b219cc15986370b4608f46a642d985ea005c0de801505b2168c31b8b63009e033414d8d4d0eb6149448788010fca12fc3638a6f0b1e285c293826685eb005417a8673056610c217ac017009e06f45b1801505b218dc2d18435121e1b2426084c31b590b6600b801504970334606423d8df6243c3634225819a297a0dec015002e03344008a7914e225ec4d488df037a0f9403f82b1055e3c2459b885f10322984024c0e301d203ac137898f132616ec04c80490302073a0d2c6c90b461a7c6d68571034906f60278017002a03340de41f3819a07861598c0c82a70334027805980fe298200bcb45002e07840f9804f002a0f940a9805883e7008c0f94153809e089447b85a501d601fc36486f3157e242c30e86470cbe198c0d2811902a6255446f8f50834b165412a85910b0e0692112c0eb009e0acc5b4405983c2013c1f28017002a0d7457788f706c6290c46f80591ea107860f08b44801f03144c989af05b21c1c438800e83c308f40f082250496070400b429b8c6e2782125cb1f0fc6106c364814b0b2a165c3cd84f50a2a0a6c4068d52844b0f8400a823d0f6603ac0f0841b002e008c23286c9094e27944f38ccd1346307c1e082fb05921b6c032807f180210c46d68225098508f65a28017047a008c0f0801507c2275c4f389a3049601fc1a38b1f108e343a125c7e3068e106c31b8f8516e610e458f888f108e1e74687853f00ca25145be83b1066d08f65a2801703c208f4232841b05960f842538b1f101a200c4f389a3049601fc6878bdb0f3632ca125c6c90c6e10c46d6821f0f2606b4119423d8d92106c3f1814b0b2e13c428a8dac83c3005c00a81e1045606560ca831683c3005c00a8911086e005c00a891105660d5423284ad17fe27a44f586a90d5a2fb45fd85a50ea602241b68a251bbe0cca02bc0571111005e00a801712fe013c1598db7088a03ac5b44017802e23cc20d82cb01720f8c0f084af13d22fb45a280eb1b0e02e20f0c41b11e6) (q (ReplayFast.packedGroup 6 0x25544d18de517a22f8c1f281e505120dec3db81d30a1635641708974803f003c003801701061fcc5f689e91cd2003c00b800701061fcc4aa89a317a22f8c02783e503ca0a241d385091ab21edc0e982b1071609bc277898e802f003c0188007002e067c0ff8df701d6025200bc00f002e03ac5888bed13d22fd40078023006223cc6ed4017801e008c0188046801f001c00b804f001e007c1f08049095e279c4f58bd117f61ba417588b88093012400b803102a9012600b804f003e0f840038083001e03ac0748467147609ec4f3811f018a268c4ce899305623f541c68fc2803f00c400780eb068e007c5b9844b191631d461e403f81c6001c0b0850a803f005c018800f01d6007a007c017009e026c00b804f0062001c007844f007e239c24580491de6292c37386a71a0d01260188017069a113c24587e111ce1a6c1288ac116b61bf41f98c8b0d860444145403f802e013c769800f00620612007c00f06c6292c4098ab7002e013c0ac815d0236001c03b810c801f005c0188155002e013c2338031069a001c3f1801f0f663bcc2558c0f1a162ad44f280770232046c66682ff05f60b1400788a9057a1044645849a803f1f8c1a68b7307e6322c63a82bd05ea063c04e805a802f00fc0758017009226da00bc03f01d626dc01f803101d60d1c00b801f11e601fa00fc01f08ce279c7c5401f87c603a4071800701022f8c5e881d30f6e07440bc81990fbe258c28582f305d60c040b0801f0d6621cc60a865b156500fe01f83e5000e02040ae8a5712aa2f8c4d18bd1054a074c0e882b1117225940cc838b051e007c4af899881870d4424287e1097a31c42208445076a0ec461e88db0f3227d203fc7e3093d0126018819f07c60d8c5258a43156e015c024403f806201fc01f405788b212a2024c00701022f8c46f81d110be066c40d8c4312ba015a01fc5f11b9100c601f8343009200c404dcf0b000d0246121810a806300c400380c30036045467683c30f9203f408786d9013602440d48144822b001c01880c300360194040811512b229dc08387ff01fa043c3e481a90db20516639848d00e904560248031000e091c4f483d91db1030e0188df7009100c6018803f022900c600380c3003600fc03280810062041c3ff834101fa1efc149814506063d02018c0070102006c53c8a7710262fec0ac811900621b9c3538bf2806300c45f940c3807e030c0268275136d0136606865710020b7c16986af14f22894409804c818700fc0618115878626da061c03f018610640ac40c3807e1a6c04d80c311d23ebc36386fd0c422b044428b0511b215e2061c00700ee0314024847b1de629e204dc04900ff0c6c0034049889200fe00380cd007e026c03f880114f229c44d48bd111be030c06f802b01060f8415780491ab235bc141840515163b3a024c0c301d6026c0248ccf007e22ba024c007019a01fc4008a7111be026c06180df00560f847ba8a791352020c15882af12f6024c12e80488187001c066807f100229e411b8007019a200453c881302b2046453080830182026c01f81f30d9612545de83ff036501fe04d80cd000e013c040807f01be006c1f28801012629e4538897b1352237c15782b11e123dd4024407f800e01fc027409b819a026c027880114f22adc06180e301d204347e48ea71e3d0436003806b0fbe3c7a061c09b009e001c06687968137001c04d8017018301fc003403f800e00fc487804f01020f0c01f890f0889027e16e853104bd015e003808117c62f4446f81d303ca3dd40c0403f807e013c06183e1031200fc02780c307c207cc04f805701821db40a5810d1b7a281c0d682d6821b2b040ee8670818700fc027809f000e006c0f980cd100229e402b810b0352045407e40c1819a00fc027880114e2237c7ba8e15013e07cc5368bc900ae0e64108828b0c8e3a844a181c50f8221c451c84550d6e232a04fc0cd09f10136003815902362d2201fc04d000e00fc00d80df00ff033458a404d87ca013201fc007013600fc6e4405780ae0f1403f804f03e606241c884de80ff015c1e280cd000e013400d80df162901360038081012603344008a7914da29c4409897b13522f4446f82af056207942848e151eea3c24116804d12ca01244e8815700fe1c743e0855e80ff001c040850903ca033415782b1009a01240ab8d13138e03040618a2880af0f1406680570972001c06683c500ae013c0408093007e01fc3e087c51636001c04080cd162a3f2408f840480ff001c0278081019a1fdc53c8a7112f62f4446f81d103a607947ba885f0336206c6e481810c7a258a02bc467041d00ee12c805704ad00ce5a58714802b0bec17781de800f001c07589b70066005460d40338066001c0758015007606ec03f809f008604340a3c04b16e5010e1598c030085027e1598a9d036901fe019801511de3532021c35b095d00ee0dd8033000e03a407180150fe200ec1598017021a027c1ef807f0dd2010c61c410d800e06ec00b80cd01d204340998a5f066605ba099cea702dd04360668310807718d447786c70b461be416b868909e2210471b80d91a5d00ce00a8c1b002a033401d803300461f2423287fd14f2204c55b81bb01eb3a44256892502660f1c1fe4033806600ec0dd8059000e03ac07480e3002a02ac07a844b08a103d63b6863b01ea) (ReplayFast.packedGroup 6 0x9c054809b801a23ec04d40a9801a009c00d8017000e0204057895312aa2fb44ac8ccd134627a453b80a907be129422a84670f9e006c075827506e20bec15787fb058a1d72054c00d1676001c00f801680930b8428540278152005c0758007010605744ac8a770742003401388ef00920802054c00d009218e400d8017000e102459d8101078623bc0328bf707b9012600d80170f6603ac0038081015e254c4aa8bed199a2f444f480490246118c6a18c831ac20f241ef81d88093001c00b80dd001a2cec00b80eb000e006c0578953199a0c8c5f689e907be129422f8459188625744e7845501ba020401387e112aa2f445f1800d0b52089431581cb0c8e0e4a013c01b002e03ac1d94017936e009c074801700360acc05e800701061ba40248c38804f02f400b823d0035005e0068027017a1da4054801702aa001c00d80bd0106118c4c587f28153009c011800d017a1da400b80a901d226dc358801b000e020c159832f179601260248a4a815302a405ec00f004f02f40748027136e001c041801b019a0e847e48a7900932adc099402781fe02f406f8049001a032408689b7000e091c013410d88120d0415d81490286002c429832c819303244db40ff801a012447789b70192102431c844b07b9032600380810036091400d8007010202f407480490fe20e8453c8813156e056c08c8ea70e1e12ac1c18fec817b02f4003808302ba256453b80c3874226da060c6c711ca1bf431588850d0502f600d8df70092030405e8341001a239420482bb0292050c429800b0eb209cc0f582c309b62d5a060c0bd009203340608a5f1621030600682bb14be07e205ec0c1136d02a600380830766006a024c049136d026e31c84090d361bf468e84dd013a18ca04ac27f14c1012606684f90037006c224401f81020f0a00dc44501d6001c0278081001a1ecc00f88f10036012415980c31b6e101c0ae895312aa2fb46668a1717c6291419183fb03be07440bf86e10bfa193c2ee406b91ba210401d82d7040e18ac3134049801a007c00d85a900631b1c57c86891c2d007e22280eb000e013c04081bd001a006c483801f004627fa00fc35107e1006e222804f0f6602f4003400f9676003600f801b07c2007c006806b009200c40e3801f0092003400780310192001a00dc01b01d601ac523801e803701ac0248007088a006c1f0809501360bac45c8a0d102626a455b815b055e0c54626409b888a006c1f08049001a01ac3748c391e9e292c18a8bd2812b111404d801b80920034035800f0062001c00d809501be368a035c049001a003c01880070102020c027806b17da27a406484aa80d701240038081009e04341e58077015201ac1eb80cf01fe003c041801b01be0034018863f07b2056416f82d3154a273c08e8ddf019208dc76c8981144a292c4f281fd0dce333420e86ad10fa0bea086c0070102013c5e1800f000e0204041801b01be0124027800d00ee00c40ac8ddf019208dc0ff8c4715360b7c169857f144903fe00680070102013c02482b303fd02a600780070106006c06f80490102013c0068065006202543748a4b10262adc0ac811901fa06a403483c50b0612b41028bd680d306a42948b59042a179c7bc4049800e007c02480eb1e1601a400f804901d60034007844f021a03fc0ae8bed13d2291406980a90dcd03fe018800701023aec02480eb001a003c018834d00d2113c05486e71496204c0ac811908a203fc2a1410d80620d34034844f001e075a054c6a7091d01a602480eb001a001c00782b306c61ecc6d18a410456108c0358077199a056405f8b808093007c00780310092037c03489b7001a33941b14049803e001c785800f000e006c01881f6803f00c41d68449009e001c006808103790036018800d11e6003c36581f1001a003c0188046801b003400f80eb000e020c018804901520f842328d05018a23fc10040c58f6626cc6ad84a704c227944f38ccd1346307c6a18aba8153003c01888f70412003c00f87b3006223dc02480eb0d9216a405486ff0ce63d82054c00d009e0f94007803111ee007c075800701061b242d486f3157e02ec33982d70c1218342d881930232055c4a98955142e268c0ef805b9ade36e41608050809300c402488ff001e0822024c00f003e1ecc00680eb000e020c01887e302961b242d485970b2a138c29380a907c2084c02d84ff1ae619cc02481df08aa311450e405b800e18b42848bd100b502a63f185a90d92052c2ca835109061ef46e2879b173d007e4db800f0062007c023c8f30d9616a45a58d530dfe0b5c3058609055234c200fc00f001a111402380310d9216a408680df01d2007c66780a9018a183c0c18a4f158213fc693821f0465007e23283e1000e020c0078f8b003e09ec4f381211bbe2f8c46f896d03a238540d3410d806216a40078007001a020c22283e1008e11946828ccf0152031408c8c8102ad0316364825b1dca095424c8207075e2b042e88bc7043213fa054c62d030e02a40f3405b93ce2554253815708aa0464024cd511859011e006844507c2001c041800f1e162f6c25780e301d2279c5c089a30bc9007e26388391eee279a00bc34700fd00360078031000e0034007803103a9003e0188007001e005c04187f317da27a4236800f004600c400f8155000e005c041800f0fe6))) (q (ReplayFast.packedGroup 6 0x16b2059c007016503760038b1881af001c1af40d1800e0d9a064c00716810306003834e817f001c09e40b5800e2f82057c0071c0102b60038b928157001c09440a9800e03da04bc007012d0286003816a813b001c0b94083800e05d203dc07b00de2c3203bc53104ce0b3401fc2e1104500160038445007e01dc002891b08ca0acc6034005800e001403b835f021204e42d681708103001c052874280ef07cc01f406b800e295201fc007000a00fc09d80b2800b001c002891b00d60acc03b8444800b001c03582b3088a1ba452188df147e2f245228c2314962adc08486b1019a0b3c1fa825d000a3dd470a87f700ae2cdc3e080e080ef119c603407587c62ffa035c007007e17041af8d77000e00fc08485b906be1704222802b093a001c1f180651af605f42068e6913ce2dcc5f189a311be01760e882af10ba065c49a403f888a243c01f8043800e16ac6cd403f888a0f8c017c1890057001c08483450035008e1e88daa803f001c082401b800e04f42d58170802f001c2de8eb2801f092c0cf400d977e3602003c02b003e005c006802f0096008c00380430036003c041831712b229dc08385c716b500be00380430036003c041831717da27a466a802b802e052c00f876d007e010c007800701060c5c5ad8bed148a01aa007c00d003e005c00d800f009600ac25589eb17f601ac5ad402b803e005c00784c1001a012c36c80810812006c003802b0086115403a809d005e2d6402e836f1675003e040801b008603ac011800708ca003c16f82d301421ab45128c0f1a1601dc6ef40a18046020400d84651d35003e040800f0086008c13a82e48103007c00b802302961db401f80a101020acc5ad40a1802e052c00f800d0db212540f14081802e007c006876d029600fc04086a703c611545ad801b0086008c62981948103005c0a5801f0eda00fc00d804300461b945258813032a2d6a021c01f002e00340a389b70102010c00d846500460d5425689eb17f601aa040c0430a46006a021c01f002e052c3b68b73007f005c00f800d03560fdc7588a06803f006c003803f015e2fb44f48f8f001a2cec003801f007f26dc00d803f0086008a035c363004500fe011801b00d60204075803f03b50206003806b010200341e18b3a812b0acc4db403f8046001c040801b014201ac23280a907be02547488c4713ce27a435486ad17a22fb43d3803e8153006c050806b08ca001c04080170baa00aa050c0230036001c0578bed13d22914069406b80d626da04acee7003501ae011801b000e020400b82b306c6292c409806b16d20db407180aa80d7005c00d8007187600aa016c7b305fd008e00b8023001a0284003802d012a09d40418023003603ac4008a6f14f20324666881313522adc19181570662031c0358d43183e0e5c31183ba80d7008c00b800d00d6006c003802d012a02a40118275100229bc66680eb010629e4409815702320bec1628371001a18e400b80bf0de22ef43b680b506fa100c0d4831f01a202b4124820d044d02fe00680230c72005c27f402d801a008c31c80170036001c0158409005a02fc365882b11a617ac16b40bf803602fc00b8023001a102431c868f1e7e1b2408582631f2102fe00b8023001a102431c868f1e7e02a405f86f103c203041d5875881832d3c00340bf8036005c011800d0c72001c0158409005a087205ec12d094d02a600680230c72005c6de806b83c20b5a011c095002e00340358023015223bc3658d57017a02fc34d8804817f006c1ef8007015e25544d18953199a020407587b300a3350c02840bd8036008c1ef806b000e025405789551346254c666808101d609d46ac842118ad02a6011806b000e02540578bed13d202a2011c00d167600340118095000e037434d80c080d7006c0358007012a02bc5f689e91f1d01ae04a800d000e008c03580dd15a1008e04a80eb001a008c59d4051983e014204ac00d012a005c2d481528153006c2328e9080d7005c00689050d961f8424a806a812b02f400680a90c72005c04a8ccf017e032406b804b02ed035e1d08a79156e204c00d8017001a119407a40c9801a18e400b88fb0d3636f205fc4031a6902f60548017199e02d60068639002e1db426f8403140d02a604a89b700361ce41d040958036001c00b802b012a00340544095801a2cec00d80070102005c01580df001a05744ac8a77004623bc07e8d57136e33cc607823f0f7e11541a08ef88047006c003808102ba256453b8bed13d2303c05a809508b60f5401140a98d1e03f204dc45d0859008e00d84c715ca1d043ff40178036005c0758df7004501367a18f491609008e04d80bd0152005c07580070106013401187090036003460784551e862d5c5b540bd802e03ac003808302ba254c50b8ccd0046006c3d982b3049e0bec18681df05c202fc20940a98382005a04dc00f009b008c00b827501d60132013c2750cad008e006802711f602a4011809b0c721a6c7a186fd1cc62d6c41483f710d9026e05480170036026c0758b1117da27a42318e908137009c0068b3b0136006c00b800701d602a45888bed13d2118c6b0895914ee25446158953142e3334091827501ae129417d8edb07920b1c1bc875114221fec0af83a50712192c29840a9801a009c47d80a90402005c05e80eb000e020c079815c817b) (q (ReplayFast.packedGroup 6 0x200453888df14de2efc75c82b31ee201cc50b8ccd07a60f1c00a407387c23a8202cc123021e05e41b5876d014a05d427a81a903ce018c3188327085d00b615983df005a3012028c021000a002415987b3009e007c400808514de29e45388a77177e26a45e88bfb010e142c36f82e10d5a014421089d11141014600482b3009e008400287b3003e200453b8bfb0dbe02145388bd10a160b844178a7f0d4e0e9c53c89a9010e29bc5df801909063e440d7890d1046229200cc0590013008400280510012006c095801908ca0f8425389e513c6279c5df8bc911be01cc7ba8e1501e2054416e8931144e28dc35b83ee80e7044403982ca80ef13c428b8dac803304ac36481230222013c00f80d1017604c40bf814f00aa064a004c0510d92048c088800900321c0c48786391b5a08740ad4019801200841ef8189004200241ef800500a21b2409181110f660064400808514f229c455b8bd1094e11547c881c5040e2b640c940198d92048c08882cb02f2243c31a8f851b5a13c42cb819306563e42004c021000a014408887b3009e007c00c8801010a1f245378a7914e226a45e888df010e108403b83e5011e03c470a8e6d0512344c28580cf126e0024160816080ef1fbc6ab405180420014028846700ee006c095812507c2129c4f289e7199a2efc46f813f01e238540a882dd10ba3a8441c8c1f026a24da0a8c8df1eea00143d988a110e221cc6e0413f80e60802092c077025601440108f8f13ce2f8c5e888df027e0b7409280850e421ee4285413f80a200847c789e5177e01dc09f812b822224146a741259a9a01ce4068178807300143d98bbf114221c40108ccd0782285c06f811505f6077c01c82c900e5006e08880e3017e1f8c098801b015204540298055057a109c3cd859280ef01442338005051a01442338005004204440928043121e18e40838a6f14f2333450b8bbf156e129c1e283d3078e04ac00a86730df6347436081870d7a08a41bf8452802b00143d988a1114a3dc44398875139e310c5098a7b002a039403b412b822218e47c280bf014a06f40a88944824b014400280210f6611da028c111004200143d9804f003e021409580d111ee0524591807f02d60f9423a8093024a33345df816d0ce60b8c37f86a70b1a2cac0758abd01be26a4028416d98e20e6c02780050f6622844528c7f067221c44398c9f0d6a067427282850c0a1cf2092c47507ca02144d089bf140a2a4415781e50a1238546658125138d04ae0278021003e021400287b3100229bc53c8ccd177e26a449c8087003211d43e48421102a0f04067832905f60c7413280e5138a24dc1788f7081830b540ef84170daa0ae45864019804200143d9880114e2237c5e88a79135229bc02780850222030400d83f1026202a408a83e51cda03c470a816d00720abc68989c705a20b0400c402182560084097c0e101ea0232010c00500420acc46b406980d20452095c02103b6071a04fc1dd025d00b600282b30f66070c45e812a8043071c00287b30222078c36481e108ca023401680f5167e1f245378a79199a285c49c8ab70042129a016c0ff1f2216c41dc824c804308c41e281230f6603cc0ea80df022a00b460f82fb007201a416483c90ea2033c50a8021013e105a046c123026202340bf41e38222078c07a8131011a03fc08a80e901d504c6041809d0262045209fc3e308ce00143d988a110e221cc09f41e3800a071c0f084670519078608880f7003607760da808d0229071e00287b30382046c0c7811101c20acc0f081231ada071c3e487fd14de29e453b8a17177e24e45fd858511421b7c35386ad117e077425880fe83c3063c08882b301c200143d98e41148a308c59f80050f66063c08882b301c2372405f8b6f0f7e12cc08d850683bb02841848115045e077c01c86d502c1059e3e48166831f046c0c780a9022a03fc098809c800b077400280d701c2048c0ebc10901d5001622280cd03ae001401b8363148a308c59f811d021202fc0ee80a1096e03fc322853f0eb107760eb844503b730241b141d7800a075c48281b283b3168c053808283af111400280370212044409e802b0f9203342328ff11d2104f608f813d01fe020a003c0071821075600382868397001c4ed41c7800e0a520e0c007044506be00381ae837b001c30a41bb800e16fa0dac0070e1906ce003868a806f001c01b41ab800e0fd20d3c00710a9066e00384a0832b001c2c4418f800e08e20c6c007159d06160038b0e82ff001c7c9417d800e3b520bcc0070fe905de00382a082eb001c4ec4173800e1dd20b8c007073905be0038b9082db001c7ce416b800e11c20b2c0070cd1057600385e882b7001c5634159800e203a0abc0071125054e00382408293001c1f44147800e299a097c007025d051600385108287001c751413d800e35ea09dc0071aed04e60038da4826f001c6be4133800e35d2098c007026d04a60038bea8247001c09d408b800e022a081c00702050486003874c8213001c084411f800e0d5a08ec0070689046e0038360811b001c04640a5800e0292053c007014d04560038c7c8223001c2d5410f800e169a086c00702c9042e0038b60820b001c6504101800e2d3207fc00702f903de003834a81eb001c1b240f3800e05b2075c00702e103a6003813081c7001c1a940e1800e) (ReplayFast.packedGroup 6 0x1ba416f8472802b000c0008021002a008e07080e31991006e00d80031835006e00d802100160114002801506d602ac0b9401b800600040058c1b004200540c680a2802b002c13a804500b62002005c04500060014000800b08ce005400d8e9113d2308c083812a8037044447d85f2802b0114000800311f600140d9803707be00ba001c023004e0054022800102460384001801b14ba014c35385b104b63b9412a8121093204a41d78d288037001400d8045002a11941f08085180e38246268c4705be0b4c4f386ad134611ca001c02701c2008c0918015000a000400180a5010229740ba84f500c600e430c829704a60ec4694403981c21c443ed83748007008c013806b0246011400a8465000a006c1f08c4d13ca279c6668be311be014c35386ad00aa00e442f885d071e207c41a8002807300140228023002a048c00d8465189a279c02986a700aa1aa435688df17c6279466683e110be217441a80390bbe20740014039808a001400a83e1000200e445a82c70522147a001c03d03a625ac03c806d1442000c13e801680ab0e6c0bd81970545014e022801b000a0054232877a804f011400283e103120056011801b008a0054071814b000a0f8407087e3013a05fc0298055020a32546234015800a008c0a5804507c2019c0cd880114f22adc25380010036008c00a8067136e001402283e10296066c4008a7111be217441c8e1514ee2fec53c89a908b62304013899d139e09846f282ab00e236c200ac023015e038c00a40af804601140028067014a0164084815880cf006c002804508fa3e3a011c01b008a119c4ad80048037000400d820b000a01141f08189004501460f380af0241008e00d814b0046001402280010d360f8401586c90222041c37d8a7914e226a45e888df1c2a019c08880850176079428482af09c6271c05b81928047006c0008045000a008c3c7800500021a6c00d805080bb242c377820704b101460a580230b461b2421883cd034a1bec195890b017a14f40bb401b8002014447f80cf008a006c24e800508ce010c7c589e717c6268c46f805d16b5033e00080cf11fe3532067c0cf008a001400d836b02f1033e000805111fe05ba028c01b0f92014200dc02b00360114015800508ce031e13a81f481830b8470385d7045d02f62d180f3017a045202ec3e1081a021402e40bd837e0dd2028c005008a119c1f08276808b00042244005800a01440974027884a1b7a00ac5a50029008e2d18014800b01440008123000a008c080840914ba3672011c00100a2001400580270f92008413a87fd00b6046c691400b82222422002c0510246009c0008005009e04040228a5d016a008c0f68b59030e060c77d81b9185a182477285b10932002c1db81b080470144002804f004e11943e4802304ea1ff453c8ab7078a129a05ac101024605cc0408069022a0ad427a8062808b0144002812300021b2408880450d2613fc033cac1040e0592022c101035a090c1cc40238246047c08481ca800b02d400283e3004e119405e4005804e1f2405a81c10002014408d8919120609d43fe8a7111be008c5e881e514ee2fec53c893912f629bc6668cd1029a022435686a90b9225bc4b3806701823fa41638933063a011400280e505f5030642f83190079019e2358066816b009c0738001088d014605a8b3b00a2040405a80f501c204c2028c051004e02d423a80011f1627ac5fd8b0b11fe03d465640b5804e1f24010827500a21ff453c8ab719a902ae13a86108153042408f81d8813f044409d408389ea03f2028c0010236020c02889011959020e013818f02221ac40b34073824e3f9a028c19f172d009e01380e1013d009e0108001004e11240f08051020e016e53c8a77156e2fec0694051829603dc08080b514ba04540348c73046a13ea01fc199039900e62e188c4804f07843588027004300044db401985ee03b4136401781ca10fa00ac17d0282183c0bb8103010500262d1801702fa040c6c84005945625340554001802a008402883d3078e00143d980090566006400086a5080200b4077805b177e228443a85c3150228544e788a5199a0f0450b803908ca00fc5068bd11272290c36f882f11760b844108ccb04ce031c0fd403f874e00fc285405b93ca3352028c0150002008400482b3000a1a94200802d08ca048c00c80e10f66129c4f289eb199a285c5df8bfb1d722284438805b00a21ab4370405b8f66129c4f28ccd0782279c4d180c501ca1b6a028c06500e20d6417d822f0592058201cc465000a0acc3d983e1094e2ccc4f289e7102e2efc0a8402d81c2038c09c81710152048200cc0011836008400482b30002005400c86a50102048c0dd846507c200e45bf40198d622ff405f81ba802b000407080090566008400287b3009e067c00f80d10292048c04280eb026205fc06f810300a60154185861305c23d8400c81df143a285c4dd8323002900661f285270b321b7c52589a900b500564d08a411ade2ab2000c0090566008400287b3003201440168059100229bc53c8a17177e26a449c8ab71d7222847b88875002a1f240c4862308ca0f4c07785c3139e030450a8001050614c4156831d05da077a00ac00900a200143d9880114de2efc15988a114ee2fec53c8ab7002a129c45f86de802b00840048051000a006401680590f66)))) (q (q (ReplayFast.packedGroup 6 0x2408881230032009c1b5814302fd009e0008015024604443658005020202440d4817480330004002800302221efc00a81231af200640418080803300540218005009e044409983e100560334400802714f211546224015800a013c0048463022200ac00a802f018e00140808053005200140018009005e0444015804f002a0334231810714de29e45388ccd177e2adc5e888df002e129c79883d700320b3474a881705ba0b8c1fc826b10ae142c28080410bfe2c2200cc0cd02be26542e182c70032350a017c001022201f2015c00111d21a1a00ac0cd000a00dc004809f023e013c1f08463041d0026000800903c2001402783e1002a09d400187bf020e29bc53c8ccd13522adc25384550d8e044405f803502150056002811d013d0016015802f0222001400a402f800200ac00187bf005e04440918d7909c60114028817909ea0dac08a80a701e5014613a810714de29c46668bd10a0214240f282cd00de057c72182d50899011600080030f7e00ac09181111af21b2c08480f300ee000400187bf0056048c0888d79021203cc03284e30a122f4453880c28087000400187bf022205143a28af90cbe18aa017c00100561b2c00187bf092a052c12c802f07c6081c1028043020e29c446f885d10661cc446e88e311d2224459b877d0fa1010e00086cb0296125412d80030f7e047419e83bd16e500be00086cb092a052c12c80030f7e23bc4c388dd0cde210431585d10d2a189a015c00100061efc01588510d8e04446a486ff05ae182c304837301b22c12015c009005e00ac73489e91846041c000802f001200ac73489e717a2268c5f180030f860f8c0218d4d11d2000473489e711be268c5f184630f861f1c1f18b371e12217c42e815f144220644ca8967150a10ec03c818104de0734458819d1079010e04283a7087500ae0008009005e00ac08584e3008602140b181068087000408580bf02221b1c00187bf00ee02f2017c1e10222010c13a800908c600ba009c01304d900fe04c80ed05aa060401f4043821204f2017c02f100100f639c8106807300043ac886511162c12018c001006100260008008806323bc6a7401d81fe0434635401b892a052c3ac80010fce032a001c0010006002647781111a9d000e000800311d200e2001c0010036011c000804500361b2c001801d001200f4018836b008604246678a4f1582079c0ab805102ba0b5a022c01b0006007400480f501ee047c06687f914de29e45388ccd156e2f4446f8017008a040416d800100861b2c1cc821105ae054c113404580023cc41f181e5094e097422b85c315ca273c54687df00f613a4767402780021b2c08880450242022c3c0401b8002000c00e800900360f8401380d701c61ecc23184a713ca279c6668be31346237c1e0801702aa02146ac8916804f009c00d40358b2a01540328121055e036c01a405582ea0d640308b1c803b000400e8480808b048c09489a704b50076000801d0006275c4f48c23073e23cc6a6401d80120074014c2bf000218dc05385a303da07bc0c381831cc61bec16b86170051007600480f5019a3fc400d800307c6029c2538455024600042d182cb0d9603cc12d805d022a06dc6d6401b8006002408f80f5176e03da009c013003a074a004c0010006002447488f3019a1fdc53c8ab713ae006a021c0010cda0882018c3e1019a1fdc53c8ab7135229bc6668031010a005c2108af71b71006e00d800100060024479804308c623a40d1804480a7044409840458002000c00488f30086118c47480cd0fee29e455b8f8b013d010e000800911d223cc01ec0cd00061fdc53c8ab713ae0782003c0010296125407f8007022a04241498ef9066a1f9c17340098002002401cc0390b5200ee34d859e8073010c00184910ffd00be5a38a7880531d9c08b85248013000400180090d9600bc1f080270b521c0437f807f05961c0c16b80850c1a182c04980290072115425380c513c6037c0768c2b01d60464665403980021b2c12b820517b900a600086cb0b521bfc16b807f0166042409b8a2f0282183c3e9802905d100c6000839f14e2237c5e88a7913520f840428cd303ca0e9c12e8d591ade09bc5af8ece805f002400dc111011900260008009003600bc2d481550d8e2d2c6a486ff145e1784321402f8036009e00180cd03221fda00dccad0006078423180cd0ffa29e455b8f8b0085002600085a30036002473780010006118c2d1839f14f22adc74880b88037006c0548b45176e000a00dc5a3014e06d2001c1110002000c018401580021b2c42881c88017000408d8dd0800b000424386cb10a2013c3b787010bc200142e8860d0c160cec5ee40058002198c330803b1755000e00088510d8e044437f869b0002044442886c70dfe1c040c785e1009e007c32185f70c12042c00180d11ccd000e000808507ca03343ff808f14e20a0c142828117a2237c7678e810a1100060028045000600540058001003633544f58bfb0dd20086091867314ba3ac402882171089006e0058e99000a2fd40224005800a01140018015006e002c0008023020e06ac0108a79156e12b41e2876d0bd6006a010c0450002000c00a846708aa02fc658801b817e29743b686a11d62014200ac00b0036011400283df010a005423284ad188e279c4f586ad0d522f8c4d18bfb03a6) (q (ReplayFast.packedGroup 6 0x1400082d880d3001403440bb8226001a001c4cb000502e600285828167000427e40b180023d0a057c005199d00de0028036815b161400140ab800203ea054c00514b9029e002819a814b3c1400140a380023d72050c001000a234a04fc1f5000d026e002858a813331b400140979e46001a04ac0050309024e384800281231ddc001408f800a0592046c00502a5022e0028eb08113000414e40879db2001a042cbf5000d020e734800681032994003407f800a04e203ec0011a5d01ee00086d280f3000436640778002239203ac00111d901ce0008c6880e300045a5406f80021fc2036c00500022bb2035c00516b1019e00281a880c70014639406180021b6202ec001115d016e000849480af00042494055800225a2029c005011501460028120809f0004473404d86d6001a025c00503cd012600281ee808f0014052404580022c12021c00119bd010600088d8807f001c3b88002807b0014080403b8002032201cc0ad000d00d6000888280670b7c001403185a6000a017c45f000d00ae22c800680530f8400340278566000a012c4ab000d008e2318006803f001404b401d8dce000a00dc6e50005006600280010812040436c800903de162c3b288690fd600e200bc00104ea3d7435c82e1146e283c0838a6f199a285c5df801704ce213c4504015800200140c54013800a00040258b5a801300140c3800880231ba40014009800a00040c186d10a55001e0278005800200140038009090e1b64091825b002203440708cdf01d6027402f8519004a02c2008c001000e00441f280050db20024243812304b6065c00982751002007c53c8a71010a25ec4d48bd111be073c00c8087055e0124284885d03020ea439d85ff12ba2a0c41e401380121112008c001000a1b64004848711e205242228275005611241d08c7114de210c5df8d8117550026000800502461b64004810f00220a7466f81150a3203ca004c0030002002416982df000a048c36c800707be021400880e119be138c0b485091eba28342fe8a928023004401e80068023000c04a80088017000447380dc8013000c352800780020014003848702361b64091800911ea0adc25e8391081d0026001800703e6002a003c0010006001c00483e3000a04bc32984af13ce27a44f58be311be308c5fd84b50dd2022404c8a2d05a61ae42fe85fb03a2073442d80110631001e00080050db2001a004cb79002a2cec004812d1fe500260008003000a002400a8b3b04ea006c16f82d3020e195c53c8f5d156e17f42fc84af0956115c1e482750026310c4e78a6f14f229c44ae8ccd12f62f4400b807b0341006e00186e90036292c22b8b3c8037000c3748a451846004c04d8c04802b000408f800502461b6408481d7014226d400e40138ea210aa004c00500121a9c003c00101ee052c24a8259040608140034009800600243738a451846041c59d4009800203dc00d800580060014013819f00460f8c0098709002a39a44f289e7199a2efc5f188df001200a435586af005e00c400187b3053e0f0400b892a806300040018b1f0ebe21744418833122900be001800100521abc0118027033e004c00a8e6913d62fec4f388df13462f8c1f184cb1e2100a60018013004e067c00a84631d2d00560018001004e2d2c07080130e120052009c0010006004c35786ab000a009c0cf80e101921ecc15980230dd2301c520845908be2efc21940138002000c0028027033e038406487b305662d2c07a802307c61b8c03a8a411496115422c845f08c606546668bbf12f622a418388a5058a206c40c8fed139e2644014801305f900a60018027033e008c1f1803f0009008e0018001004e067c00288ed00462d2c01487b316d6220c01786a7183a236420f8496805f000401388ed1696001401487b316d6220c71b80350ce63d0c2148033170500a600080310d4e009c5a5802f11da00a40264031804e00c459c8003033a009c0cf802f07be008c2318be88063000c01a82d305be28940018027033e00bc1ef80050046118c0184035800600bc013819f0046118c32e4031894a00c44f18c8f00e500c625289e5199a005c1e087de8047009c01780230053000c0138029033d00be59d80278006009c0028275064a3032015c325000500a600182b30d49009e001800504ea041c606865714f20b7c16986af156e03542e4400f8006118c39181f5188e09dc16f82d304fe1abc2344005936e000c0028028801301b43484005800600141ef800901ae003c384836314962adc02b8aef00060d8c52188df148a2824525897b010a0a940e98f7503ca3c24630400f8002002406b80e10ed500164db80030566003c0018005004e0acc2318c06800b000401587e1000a150a015c00100060acc06686e9148a308c14c80bf04f100a6004819e804f2cec004c1f300050016000810904e1000e00080050b52002447986cb0e02000c3df802715a6182c582888306e5009e0008005008e00260048001000a0552004c001000a16a447980090075006603c8e6c8013000400c8009004e118c00285a911e6000c3df87b300620f8c25289e5177e1b1c6a486ff0ce60b5c450860b03d1009e00080050b5223cc00187bf01a22c8a00cc001000a16a447980030f7e00560718b228013000400285a911e6000c3df80d716450016002804f002a) (ReplayFast.packedGroup 4 0x15c0088043020e006c53c8a7113522f4400a8065007a01442858509005202dc15c85f9138e0aba00ac011001e012c02b810714e2237c5378a170086006c13a8123002a00a4026885d061217ec05e81df0c9e028a00ac04b00c2048c00a8017011a01a410280b8802b02a40318014802f0044007804b00ae041c53888df14de2efc021801b04ea0024030803f114202b443780170bee17ec42e83c50072012403680910492089a02bc05900ae2dca02cc061024602bc12d4043948a308c083804280a7043c023805902ea019c05a4043948a308c0614011802203840258123148a28240218047011205d2021c04b00c2048c070804309c61424032812904360232025c04b00a6004402fca45184602fc053880080a7012c009c0e301c202fc04e801300fd012e011801114962adc012403b81c200ea020cb1f006a05e407a80930046026403886a7004301045ad4019800612d453c8ab7010d003e0088a4b156e29146118021006e006400780591835003e01b8107001d008601b8085017e041c07080e301d60274009c0530229003e091806101c201c403a80130b2a010c007805100a614f429f80b300f9003e0918061014205d402f808b0095001e0078006800b001401040bd8182001a05ac005016900b6002802c80b3001c00280588003))) (q (ReplayFast.packedGroup 3 0xbac0408a0d0a15002600a800b0246018400480a904b62df4035400b8032006c00b800b00be02942e48021025a025c05d85c300560092010c109034d006600580191496004e55b80848017004400a80710026013c011800b01d2051c04c80950d4e03e4010400b802a002c00980e106b2010400ec017002a006c009803b010627ac5fd89e711be268c4f28a17005203840058071014a007442f885d0d4e02ac2ca85270711006e019800c802f00c40064015804e0032008c6730019003e01a8b6a801b003c025812300c20044037805b00ba00b405380a9100200fc537800d00a9004602581230022015c029800f0096) (q (ReplayFast.packedGroup 2 0x2c400780448003000c00a807900f6026c00040098006005403b40058006003400a8004800f00dc001c011002a0024028800300c2080c0474003801200f4014801f028e01940058007014e017c04f8801000600bc0158a7914e2273c4d488df10be0e34158400b801a002401e80470052007c0a38065003a) (ReplayFast.packedGroup 1 0xc00080850009000e55b8a790005000603780008007001c083800880030054001800100e6001c0028009020e004c53c400980020054001800900e2)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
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
  intro h14 h16 h24 h39 h40 h44 h64 h80 h94 h116 h118
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u30 := (R u94 Z1500 94)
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
  have u103 := (R Z3909 u39 39)
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700635 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z2866 u24 24) u40 40) u52 52) u64 64),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z643 u9 9) u14 14),Z3649,(R (R Z643 u9 9) u14 14),(R (R Z643 u9 9) u14 14)⟩,Z1435,(R u41 Z2185 41)⟩,⟨⟨Z159,(R Z3131 u57 57),Z159,Z159⟩,⟨Z941,Z3849,Z941,Z941⟩,Z1586,Z2346⟩,⟨⟨Z283,Z3305,Z283,Z283⟩,(R u94 Z1123 94),(R (R (R Z1839 u40 40) u44 44) u52 52),(R Z2486 u80 80)⟩,⟨⟨(R (R Z484 u9 9) u14 14),Z3446,(R (R Z484 u9 9) u14 14),(R (R Z484 u9 9) u14 14)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u103 Z2017 103),(R u49 Z2686 49)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2963,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 (R u78 Z714 78) 94),Z3699,(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,(R u94 (R u89 Z1478 89) 94),Z2256⟩,⟨⟨Z183,(R (R Z3182 u30 30) u64 64),Z183,Z183⟩,⟨Z991,Z3868,Z991,Z991⟩,Z1605,(R u78 Z2374 78)⟩,⟨⟨Z306,Z3322,Z306,Z306⟩,(R Z1172 u24 24),(R u116 Z1863 116),(R u49 Z2532 49)⟩,⟨⟨Z530,Z3509,Z530,Z530⟩,(R u25 Z1344 25),(R u103 Z2060 103),Z2737⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3031,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z747 u16 16),Z3759,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u94 (R u78 Z1538 78) 94),Z2272⟩,⟨⟨(R u1 Z206 1),Z3230,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u116 Z1034 116),Z3896,(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z1723,(R u103 Z2413 103)⟩,⟨⟨(R u103 Z341 103),Z3357,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1228,(R Z1922 u97 97),(R u116 (R u113 Z2603 113) 116)⟩,⟨⟨Z567,Z3540,Z567,Z567⟩,(R u89 Z1383 89),Z2076,Z2789⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u116 Z3080 116),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z894,Z3801,Z894,Z894⟩,Z1560,(R u105 Z2308 105)⟩,⟨⟨Z250,Z3262,Z250,Z250⟩,Z1078,(R Z1763 u97 97),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨⟨Z383,Z3415,Z383,Z383⟩,Z1244,Z1959,(R u116 Z2667 116)⟩,⟨⟨Z606,Z3613,Z606,Z606⟩,Z1412,(R u105 Z2144 105),Z2822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u78 Z653 78),Z3656,(R u78 Z653 78),(R u78 Z653 78)⟩,Z1440,(R u105 Z2198 105)⟩,⟨⟨Z165,Z3139,Z165,Z165⟩,⟨Z954,Z3855,Z954,Z954⟩,Z1593,(R u78 Z2359 78)⟩,⟨⟨(R u78 Z287 78),Z3309,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1148,(R (R (R Z1843 u40 40) u44 44) u52 52),(R u49 Z2495 49)⟩,⟨⟨Z499,Z3462,Z499,Z499⟩,(R u25 Z1292 25),(R u103 Z2021 103),(R u49 Z2698 49)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2984,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z724,Z3706,Z724,Z724⟩,(R u89 Z1485 89),Z2260⟩,⟨⟨Z187,Z3190,Z187,Z187⟩,⟨(R Z1010 u24 24),Z3873,(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R (R (R Z1629 u16 16) u30 30) u64 64),Z2385⟩,⟨⟨(R Z322 u39 39),Z3326,(R Z322 u39 39),(R Z322 u39 39)⟩,Z1182,Z1879,(R u116 (R u113 Z2552 113) 116)⟩,⟨⟨Z543,Z3515,Z543,Z543⟩,(R u25 Z1356 25),(R u103 Z2064 103),Z2744⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3042,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z762,Z3763,Z762,Z762⟩,(R u94 (R u78 Z1542 78) 94),(R u41 Z2277 41)⟩,⟨⟨Z218,(R Z3234 u64 64),Z218,Z218⟩,⟨Z1045,Z3903,Z1045,Z1045⟩,(R Z1736 u33 33),(R u103 Z2417 103)⟩,⟨⟨(R u103 Z345 103),Z3378,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1232,Z1933,(R u113 Z2613 113)⟩,⟨⟨(R Z586 u16 16),Z3555,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1400,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),Z2796⟩⟩,⟨⟨⟨Z147,(R u116 Z3095 116),Z147,Z147⟩,⟨Z899,Z3822,Z899,Z899⟩,Z1567,(R u105 Z2315 105)⟩,⟨⟨Z260,Z3293,Z260,Z260⟩,(R Z1094 u81 81),Z1775,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨Z398,Z3422,Z398,Z398⟩,Z1248,(R Z1973 u118 118),(R u116 Z2671 116)⟩,⟨⟨(R Z614 u80 80),Z3617,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1417,(R u105 Z2148 105),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2886,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z660,Z3665,Z660,Z660⟩,Z1447,(R u105 Z2208 105)⟩,⟨⟨Z175,(R Z3156 u121 121),Z175,Z175⟩,⟨Z967,Z3859,Z967,Z967⟩,Z1597,Z2366⟩,⟨⟨(R u78 Z291 78),Z3313,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1163,Z1848,(R u113 Z2511 113)⟩,⟨⟨(R u78 Z503 78),Z3493,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u94 (R u89 Z1315 89) 94),(R u103 Z2025 103),(R u113 Z2718 113)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z2997 u121 121),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z738,Z3735,Z738,Z738⟩,(R u89 Z1492 89),Z2264⟩,⟨⟨Z191,(R u94 Z3203 94),Z191,Z191⟩,⟨(R (R Z1015 u24 24) u52 52),Z3877,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,(R u94 Z1634 94),Z2392⟩,⟨⟨(R u103 Z330 103),Z3332,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1188,(R (R Z1897 u33 33) u39 39),(R u49 Z2586 49)⟩,⟨⟨Z547,Z3525,Z547,Z547⟩,(R u89 Z1369 89),Z2068,Z2748⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3051 u121 121),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z767,Z3769,Z767,Z767⟩,(R u94 (R u78 Z1546 78) 94),(R u41 Z2288 41)⟩,⟨⟨(R u65 Z231 65),Z3246,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1052,Z3910,Z1052,Z1052⟩,Z1751,Z2424⟩,⟨⟨Z354,Z3392,Z354,Z354⟩,Z1236,Z1943,(R u116 Z2659 116)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3561,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,Z1404,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121),(R Z2813 u39 39)⟩⟩,⟨⟨⟨Z151,Z3107,Z151,Z151⟩,⟨Z920,Z3828,Z920,Z920⟩,Z1571,Z2326⟩,⟨⟨(R Z269 u14 14),Z3297,(R Z269 u14 14),(R Z269 u14 14)⟩,Z1105,(R u103 Z1796 103),Z2469⟩,⟨⟨(R Z403 u80 80),Z3432,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1253,(R u103 Z2004 103),(R u116 Z2675 116)⟩,⟨⟨Z618,Z3632,Z618,Z618⟩,Z1427,(R u105 Z2152 105),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2958,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u78 Z704 78),Z3675,(R u78 Z704 78),(R u78 Z704 78)⟩,(R u25 Z1465 25),(R u105 Z2212 105)⟩,⟨⟨Z179,Z3175,Z179,Z179⟩,⟨(R Z985 u81 81),Z3863,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1601,(R u78 Z2370 78)⟩,⟨⟨Z300,Z3318,Z300,Z300⟩,Z1168,(R u116 Z1854 116),(R u49 Z2528 49)⟩,⟨⟨Z517,Z3500,Z517,Z517⟩,(R u89 Z1322 89),(R u103 Z2029 103),(R u113 Z2725 113)⟩⟩,⟨⟨⟨Z88,Z3006,Z88,Z88⟩,⟨Z742,Z3753,Z742,Z742⟩,(R u94 (R u78 Z1534 78) 94),Z2268⟩,⟨⟨(R u1 Z195 1),Z3223,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u116 Z1022 116),Z3881,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u94 Z1645 94),(R Z2408 u39 39)⟩,⟨⟨Z334,Z3339,Z334,Z334⟩,Z1197,Z1907,(R u49 Z2590 49)⟩,⟨⟨Z557,Z3533,Z557,Z557⟩,(R u89 Z1379 89),Z2072,Z2752⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3074 u52 52) u64 64),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z774 u80 80),Z3776,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1556,(R u41 Z2295 41)⟩,⟨⟨(R u65 Z238 65),Z3258,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1068 u17 17),Z3916,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1756,(R u103 Z2428 103)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3397,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,Z1240,(R Z1948 u40 40),(R u116 Z2663 116)⟩,⟨⟨Z595,Z3582,Z595,Z595⟩,Z1408,(R u41 Z2124 41),Z2818⟩⟩,⟨⟨⟨Z155,Z3115,Z155,Z155⟩,⟨Z928,Z3832,Z928,Z928⟩,Z1582,Z2337⟩,⟨⟨Z276,Z3301,Z276,Z276⟩,(R Z1118 u24 24),(R u103 Z1809 103),Z2482⟩,⟨⟨Z475,Z3437,Z475,Z475⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u103 Z2012 103),(R u116 Z2679 116)⟩,⟨⟨Z638,Z3641,Z638,Z638⟩,Z1431,(R u41 Z2181 41),(R (R (R Z2862 u24 24) u52 52) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u116 Z2871 116),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u78 Z646 78),Z3651,(R u78 Z646 78),(R u78 Z646 78)⟩,Z1436,(R u41 Z2186 41)⟩,⟨⟨Z160,Z3133,Z160,Z160⟩,⟨Z942,Z3850,Z942,Z942⟩,Z1587,(R Z2354 u14 14)⟩,⟨⟨(R u78 Z284 78),Z3306,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u94 Z1126 94),(R (R Z1840 u40 40) u44 44),(R Z2487 u80 80)⟩,⟨⟨(R u78 Z496 78),Z3447,(R u78 Z496 78),(R u78 Z496 78)⟩,Z1288,(R u103 Z2018 103),(R u49 Z2688 49)⟩⟩,⟨⟨⟨Z61,(R Z2970 u57 57),Z61,Z61⟩,⟨(R u78 Z715 78),Z3701,(R u78 Z715 78),(R u78 Z715 78)⟩,(R u94 (R u89 Z1479 89) 94),Z2257⟩,⟨⟨Z184,(R Z3183 u30 30),Z184,Z184⟩,⟨Z992,Z3870,Z992,Z992⟩,Z1606,(R u78 Z2375 78)⟩,⟨⟨Z308,Z3323,Z308,Z308⟩,(R Z1173 u24 24),(R u116 Z1864 116),(R Z2548 u52 52)⟩,⟨⟨Z531,Z3510,Z531,Z531⟩,(R u25 Z1345 25),(R u103 Z2061 103),Z2738⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3032,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z748 u16 16),Z3760,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u94 Z1539 94),Z2273⟩,⟨⟨(R u1 Z207 1),Z3231,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1036,Z3898,Z1036,Z1036⟩,Z1724,Z2414⟩,⟨⟨(R u103 Z342 103),Z3363,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1229,Z1924,(R u116 (R u113 Z2604 113) 116)⟩,⟨⟨Z568,Z3542,Z568,Z568⟩,Z1392,(R u41 Z2085 41),Z2791⟩⟩,⟨⟨⟨Z139,Z3085,Z139,Z139⟩,⟨Z895,Z3803,Z895,Z895⟩,Z1561,(R u105 Z2309 105)⟩,⟨⟨Z251,Z3263,Z251,Z251⟩,Z1083,Z1765,(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨Z385,Z3417,Z385,Z385⟩,Z1245,Z1968,(R u116 Z2668 116)⟩,⟨⟨Z607,Z3614,Z607,Z607⟩,Z1413,(R u105 Z2145 105),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u116 Z2883 116),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R u78 Z654 78),Z3658,(R u78 Z654 78),(R u78 Z654 78)⟩,Z1442,(R u105 Z2199 105)⟩,⟨⟨Z172,Z3145,Z172,Z172⟩,⟨Z955,Z3856,Z955,Z955⟩,Z1594,Z2363⟩,⟨⟨(R u78 Z288 78),Z3310,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1160,(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z500,Z3464,Z500,Z500⟩,(R u25 Z1296 25),(R u103 Z2022 103),(R u49 Z2699 49)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2985,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z735,Z3716,Z735,Z735⟩,(R u89 Z1486 89),Z2261⟩,⟨⟨Z188,(R u94 Z3191 94),Z188,Z188⟩,⟨(R (R Z1011 u24 24) u52 52),Z3874,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z2386⟩,⟨⟨(R Z326 u39 39),Z3327,(R Z326 u39 39),(R Z326 u39 39)⟩,Z1183,Z1880,(R u113 Z2556 113)⟩,⟨⟨Z544,Z3521,Z544,Z544⟩,(R u25 Z1357 25),(R u103 Z2065 103),Z2745⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3044,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z764,Z3764,Z764,Z764⟩,(R u94 (R u78 Z1543 78) 94),(R u41 Z2281 41)⟩,⟨⟨(R u65 Z221 65),(R Z3235 u64 64),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1046,Z3904,Z1046,Z1046⟩,(R Z1737 u33 33),Z2418⟩,⟨⟨(R u103 Z346 103),Z3384,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1233,Z1934,(R u113 Z2614 113)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3557,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1401,(R u105 Z2101 105),Z2802⟩⟩,⟨⟨⟨Z148,(R u116 Z3096 116),Z148,Z148⟩,⟨Z902,Z3823,Z902,Z902⟩,Z1568,(R u105 Z2319 105)⟩,⟨⟨Z263,Z3294,Z263,Z263⟩,Z1095,(R (R Z1788 u33 33) u39 39),Z2464⟩,⟨⟨(R Z400 u80 80),Z3424,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1249,(R Z1974 u118 118),(R u116 Z2672 116)⟩,⟨⟨Z615,Z3618,Z615,Z615⟩,Z1418,(R u105 Z2149 105),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z2890 u118 118),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z670 u73 73),Z3668,(R Z670 u73 73),(R Z670 u73 73)⟩,(R u25 Z1459 25),(R u105 Z2209 105)⟩,⟨⟨Z176,(R Z3157 u121 121),Z176,Z176⟩,⟨Z968,Z3860,Z968,Z968⟩,Z1598,Z2367⟩,⟨⟨Z292,Z3314,Z292,Z292⟩,Z1164,(R u116 Z1850 116),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨(R u78 Z504 78),Z3495,(R u78 Z504 78),(R u78 Z504 78)⟩,(R u94 (R u89 Z1319 89) 94),(R u103 Z2026 103),(R u113 Z2719 113)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2999,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z739,Z3739,Z739,Z739⟩,(R u94 Z1528 94),Z2265⟩,⟨⟨Z192,(R Z3205 u118 118),Z192,Z192⟩,⟨(R u116 Z1019 116),Z3878,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u94 Z1636 94),Z2398⟩,⟨⟨Z331,Z3333,Z331,Z331⟩,Z1192,(R u103 Z1899 103),(R u49 Z2587 49)⟩,⟨⟨Z548,Z3528,Z548,Z548⟩,(R u89 Z1370 89),Z2069,Z2749⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3052,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z771 u80 80),Z3771,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u94 Z1548 94),(R u41 Z2289 41)⟩,⟨⟨(R u65 Z232 65),Z3250,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1056,Z3911,Z1056,Z1056⟩,Z1752,(R u103 Z2425 103)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3393,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1237,(R Z1945 u40 40),(R u116 Z2660 116)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3575,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,Z1405,Z2117,Z2815⟩⟩,⟨⟨⟨Z152,Z3108,Z152,Z152⟩,⟨Z921,Z3829,Z921,Z921⟩,Z1572,Z2329⟩,⟨⟨(R Z272 u14 14),Z3298,(R Z272 u14 14),(R Z272 u14 14)⟩,Z1114,(R u103 Z1797 103),Z2473⟩,⟨⟨(R Z404 u80 80),Z3433,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u25 Z1256 25),(R u103 Z2006 103),(R u116 Z2676 116)⟩,⟨⟨Z632,Z3633,Z632,Z632⟩,Z1428,(R u105 Z2153 105),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2959,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 (R u78 Z705 78) 94),Z3677,(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,(R u25 Z1466 25),Z2221⟩,⟨⟨Z180,(R Z3179 u64 64),Z180,Z180⟩,⟨(R Z986 u81 81),Z3864,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1602,(R u78 Z2371 78)⟩,⟨⟨Z302,Z3319,Z302,Z302⟩,(R Z1169 u24 24),(R u116 Z1856 116),(R u49 Z2529 49)⟩,⟨⟨Z518,Z3503,Z518,Z518⟩,Z1341,(R u103 Z2057 103),(R u113 Z2726 113)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3007,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z743,Z3755,Z743,Z743⟩,(R u94 Z1535 94),Z2269⟩,⟨⟨(R u1 Z199 1),Z3225,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u116 Z1025 116),Z3884,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u94 Z1647 94),(R u103 Z2410 103)⟩,⟨⟨(R u103 Z335 103),Z3341,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1198,(R u103 Z1911 103),(R u49 Z2591 49)⟩,⟨⟨(R Z562 u73 73),Z3534,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u89 Z1380 89),Z2073,Z2753⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3075 u44 44) u64 64),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z775 u80 80),Z3778,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1557,Z2300⟩,⟨⟨(R u65 Z239 65),Z3259,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1070,Z1757,Z2431⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3399,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,Z1241,(R Z1950 u40 40),(R u116 Z2664 116)⟩,⟨⟨Z599,Z3586,Z599,Z599⟩,Z1409,(R u41 Z2125 41),(R u103 Z2819 103)⟩⟩,⟨⟨⟨Z156,Z3119,Z156,Z156⟩,⟨(R Z933 u81 81),Z3842,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1583,Z2340⟩,⟨⟨Z277,Z3302,Z277,Z277⟩,(R (R Z1119 u24 24) u30 30),(R u103 Z1810 103),(R Z2483 u80 80)⟩,⟨⟨(R (R Z480 u9 9) u14 14),Z3439,(R (R Z480 u9 9) u14 14),(R (R Z480 u9 9) u14 14)⟩,(R u89 Z1272 89),(R u103 Z2013 103),(R u116 Z2680 116)⟩,⟨⟨(R (R Z639 u9 9) u14 14),Z3642,(R (R Z639 u9 9) u14 14),(R (R Z639 u9 9) u14 14)⟩,Z1432,(R u41 Z2182 41),(R (R (R Z2863 u24 24) u40 40) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u116 Z2872 116),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u78 Z647 78),Z3653,(R u78 Z647 78),(R u78 Z647 78)⟩,Z1437,(R Z2195 u44 44)⟩,⟨⟨Z161,Z3134,Z161,Z161⟩,⟨Z943,Z3852,Z943,Z943⟩,Z1588,Z2357⟩,⟨⟨Z285,Z3307,Z285,Z285⟩,Z1127,(R (R Z1841 u40 40) u52 52),(R u49 Z2490 49)⟩,⟨⟨(R u78 Z497 78),Z3449,(R u78 Z497 78),(R u78 Z497 78)⟩,(R u25 Z1290 25),(R u103 Z2019 103),(R u49 Z2692 49)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z2971 u57 57),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 (R u78 Z716 78) 94),Z3703,(R u94 (R u78 Z716 78) 94),(R u94 (R u78 Z716 78) 94)⟩,(R u94 (R u89 Z1480 89) 94),Z2258⟩,⟨⟨Z185,(R (R Z3184 u30 30) u64 64),Z185,Z185⟩,⟨Z997,Z3871,Z997,Z997⟩,(R (R (R Z1627 u16 16) u24 24) u30 30),Z2376⟩,⟨⟨Z314,Z3324,Z314,Z314⟩,Z1174,Z1866,(R u116 (R u113 Z2550 113) 116)⟩,⟨⟨(R Z536 u9 9),Z3512,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u25 Z1353 25),(R u103 Z2062 103),Z2742⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3034,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z749 u16 16),Z3761,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u94 (R u78 Z1540 78) 94),Z2275⟩,⟨⟨(R u1 Z211 1),(R Z3232 u64 64),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1042,Z3901,Z1042,Z1042⟩,Z1725,Z2415⟩,⟨⟨Z343,Z3372,Z343,Z343⟩,Z1230,Z1931,(R u116 (R u113 Z2605 113) 116)⟩,⟨⟨Z573,Z3543,Z573,Z573⟩,Z1394,(R u41 Z2086 41),Z2792⟩⟩,⟨⟨⟨Z141,(R u116 Z3086 116),Z141,Z141⟩,⟨Z896,Z3820,Z896,Z896⟩,Z1562,(R u105 Z2313 105)⟩,⟨⟨Z257,Z3291,Z257,Z257⟩,(R Z1090 u81 81),Z1773,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z386,Z3418,Z386,Z386⟩,Z1246,(R Z1971 u118 118),(R u116 Z2669 116)⟩,⟨⟨(R Z612 u80 80),Z3615,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1414,(R u105 Z2146 105),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u116 Z2884 116),Z35,Z35⟩,⟨Z658,Z3660,Z658,Z658⟩,Z1445,(R u105 Z2200 105)⟩,⟨⟨Z173,Z3146,Z173,Z173⟩,⟨(R Z960 u17 17),Z3857,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1595,(R u78 Z2364 78)⟩,⟨⟨Z289,Z3311,Z289,Z289⟩,Z1161,Z1846,(R u113 Z2506 113)⟩,⟨⟨Z501,Z3467,Z501,Z501⟩,(R u25 Z1297 25),(R u103 Z2023 103),(R u49 Z2700 49)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z2994 u121 121),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z736,Z3722,Z736,Z736⟩,(R u89 Z1490 89),Z2262⟩,⟨⟨Z189,(R u94 Z3194 94),Z189,Z189⟩,⟨(R (R Z1012 u24 24) u52 52),Z3875,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2388⟩,⟨⟨Z328,Z3328,Z328,Z328⟩,Z1186,Z1881,(R u113 Z2558 113)⟩,⟨⟨Z545,Z3522,Z545,Z545⟩,Z1366,(R u103 Z2066 103),Z2746⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3046 u121 121),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z765,Z3765,Z765,Z765⟩,(R u94 Z1544 94),(R u41 Z2283 41)⟩,⟨⟨(R u65 Z226 65),(R Z3236 u64 64),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1050,Z3907,Z1050,Z1050⟩,Z1749,(R u103 Z2422 103)⟩,⟨⟨Z347,Z3385,Z347,Z347⟩,Z1234,Z1941,(R u113 Z2616 113)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3559,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z1402,(R u105 Z2102 105),Z2805⟩⟩,⟨⟨⟨Z149,Z3101,Z149,Z149⟩,⟨(R Z907 u17 17),Z3826,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1569,(R u105 Z2320 105)⟩,⟨⟨Z266,Z3295,Z266,Z266⟩,Z1101,(R Z1789 u33 33),Z2466⟩,⟨⟨(R Z401 u80 80),Z3427,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1250,(R Z1975 u118 118),(R u116 Z2673 116)⟩,⟨⟨(R Z616 u80 80),Z3619,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1425,(R u105 Z2150 105),Z2831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2946,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u78 Z702 78),Z3670,(R u78 Z702 78),(R u78 Z702 78)⟩,(R u25 Z1460 25),(R u105 Z2210 105)⟩,⟨⟨Z177,Z3158,Z177,Z177⟩,⟨Z969,Z3861,Z969,Z969⟩,Z1599,(R u78 Z2368 78)⟩,⟨⟨(R u78 Z293 78),Z3316,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1165,(R u116 Z1852 116),Z2522⟩,⟨⟨(R Z509 u73 73),Z3496,(R Z509 u73 73),(R Z509 u73 73)⟩,(R u94 (R u89 Z1320 89) 94),(R u103 Z2027 103),(R u113 Z2720 113)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3004,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z740,Z3745,Z740,Z740⟩,(R u94 (R u78 Z1529 78) 94),Z2266⟩,⟨⟨Z193,Z3211,Z193,Z193⟩,⟨Z1020,Z3879,Z1020,Z1020⟩,Z1641,Z2401⟩,⟨⟨Z332,Z3335,Z332,Z332⟩,Z1195,(R u103 Z1900 103),(R u49 Z2588 49)⟩,⟨⟨Z555,Z3530,Z555,Z555⟩,(R u89 Z1371 89),Z2070,Z2750⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3056,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z772 u80 80),Z3773,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1553,(R u41 Z2293 41)⟩,⟨⟨(R u65 Z233 65),Z3253,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1058,Z3914,Z1058,Z1058⟩,Z1754,(R u103 Z2426 103)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3394,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,Z1238,(R Z1946 u40 40),(R u116 Z2661 116)⟩,⟨⟨Z593,Z3577,Z593,Z593⟩,Z1406,(R u41 Z2122 41),(R u103 Z2816 103)⟩⟩,⟨⟨⟨Z153,Z3109,Z153,Z153⟩,⟨Z922,Z3830,Z922,Z922⟩,Z1573,Z2331⟩,⟨⟨(R Z273 u14 14),Z3299,(R Z273 u14 14),(R Z273 u14 14)⟩,(R (R Z1116 u24 24) u30 30),(R u103 Z1798 103),Z2475⟩,⟨⟨(R Z405 u80 80),Z3434,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u25 Z1257 25),(R u103 Z2007 103),(R u116 Z2677 116)⟩,⟨⟨Z633,Z3637,Z633,Z633⟩,Z1429,Z2169,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2960,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u78 Z706 78),Z3679,(R u78 Z706 78),(R u78 Z706 78)⟩,(R Z1471 u30 30),Z2254⟩,⟨⟨Z181,(R (R Z3180 u30 30) u64 64),Z181,Z181⟩,⟨(R Z988 u81 81),Z3865,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1603,Z2372⟩,⟨⟨Z303,Z3320,Z303,Z303⟩,(R Z1170 u24 24),(R u116 Z1858 116),(R u49 Z2530 49)⟩,⟨⟨Z519,Z3505,Z519,Z519⟩,(R u25 Z1342 25),(R u103 Z2058 103),(R Z2731 u118 118)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3025 u57 57),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z744,Z3756,Z744,Z744⟩,(R u94 (R u78 Z1536 78) 94),Z2270⟩,⟨⟨(R u1 Z200 1),Z3226,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u116 Z1031 116),Z3886,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R Z1657 u80 80),Z2411⟩,⟨⟨(R u103 Z336 103),Z3351,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1199,(R u103 Z1912 103),(R Z2600 u52 52)⟩,⟨⟨(R Z564 u73 73),Z3536,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u89 Z1381 89),Z2074,Z2754⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z3077 u44 44) u52 52) u64 64),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z776,Z3791,Z776,Z776⟩,Z1558,(R u105 Z2303 105)⟩,⟨⟨Z244,Z3260,Z244,Z244⟩,Z1071,(R Z1761 u97 97),Z2435⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3412,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,Z1242,Z1955,(R u116 Z2665 116)⟩,⟨⟨Z600,Z3589,Z600,Z600⟩,Z1410,(R u41 Z2126 41),Z2820⟩⟩,⟨⟨⟨Z157,(R Z3126 u57 57),Z157,Z157⟩,⟨(R Z934 u81 81),Z3845,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1584,Z2341⟩,⟨⟨(R u78 Z281 78),Z3303,(R u78 Z281 78),(R u78 Z281 78)⟩,(R Z1120 u30 30),(R Z1815 u97 97),(R Z2484 u80 80)⟩,⟨⟨(R (R Z481 u9 9) u14 14),Z3441,(R (R Z481 u9 9) u14 14),(R (R Z481 u9 9) u14 14)⟩,(R u89 Z1273 89),(R u103 Z2015 103),Z2681⟩,⟨⟨(R (R Z640 u9 9) u14 14),Z3644,(R (R Z640 u9 9) u14 14),(R (R Z640 u9 9) u14 14)⟩,Z1433,(R u41 Z2183 41),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u116 Z2873 116),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u78 Z648 78),Z3654,(R u78 Z648 78),(R u78 Z648 78)⟩,Z1439,(R u105 Z2197 105)⟩,⟨⟨Z163,Z3135,Z163,Z163⟩,⟨Z944,Z3854,Z944,Z944⟩,Z1589,Z2358⟩,⟨⟨Z286,Z3308,Z286,Z286⟩,(R Z1144 u118 118),(R (R Z1842 u44 44) u52 52),(R u49 Z2491 49)⟩,⟨⟨(R u78 Z498 78),Z3460,(R u78 Z498 78),(R u78 Z498 78)⟩,(R u25 Z1291 25),(R u103 Z2020 103),(R u49 Z2694 49)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2983,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u78 Z719 78) u80 80),Z3704,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,(R u89 Z1484 89),Z2259⟩,⟨⟨Z186,(R u94 Z3188 94),Z186,Z186⟩,⟨Z1003,Z3872,Z1003,Z1003⟩,(R (R (R Z1628 u24 24) u30 30) u64 64),Z2382⟩,⟨⟨Z317,Z3325,Z317,Z317⟩,Z1179,Z1871,(R u116 (R u113 Z2551 113) 116)⟩,⟨⟨(R Z538 u9 9),Z3514,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u25 Z1355 25),(R u103 Z2063 103),Z2743⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3035,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z761,Z3762,Z761,Z761⟩,(R u94 Z1541 94),Z2276⟩,⟨⟨(R u1 Z213 1),(R Z3233 u64 64),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1044,Z3902,Z1044,Z1044⟩,Z1731,(R u103 Z2416 103)⟩,⟨⟨(R u103 Z344 103),Z3375,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1231,Z1932,(R u113 Z2612 113)⟩,⟨⟨Z579,Z3553,Z579,Z579⟩,Z1399,(R u41 Z2090 41),Z2794⟩⟩,⟨⟨⟨Z146,(R u116 Z3092 116),Z146,Z146⟩,⟨Z898,Z3821,Z898,Z898⟩,Z1563,(R u105 Z2314 105)⟩,⟨⟨Z259,Z3292,Z259,Z259⟩,(R Z1093 u81 81),Z1774,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨Z391,Z3420,Z391,Z391⟩,Z1247,Z1972,(R u116 Z2670 116)⟩,⟨⟨(R Z613 u80 80),Z3616,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1415,(R u105 Z2147 105),Z2828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u116 Z2885 116),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z659,Z3663,Z659,Z659⟩,Z1446,(R u105 Z2207 105)⟩,⟨⟨Z174,(R Z3154 u121 121),Z174,Z174⟩,⟨(R Z962 u17 17),Z3858,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1596,(R u78 Z2365 78)⟩,⟨⟨(R u78 Z290 78),Z3312,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1162,(R u116 Z1847 116),(R u113 Z2507 113)⟩,⟨⟨(R u78 Z502 78),Z3488,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u25 Z1298 25),(R u103 Z2024 103),Z2705⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2996 u121 121),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z737,Z3724,Z737,Z737⟩,(R u89 Z1491 89),Z2263⟩,⟨⟨Z190,(R u94 Z3200 94),Z190,Z190⟩,⟨(R (R Z1014 u24 24) u52 52),Z3876,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z2389⟩,⟨⟨Z329,Z3331,Z329,Z329⟩,Z1187,Z1891,Z2575⟩,⟨⟨Z546,Z3524,Z546,Z546⟩,(R u89 Z1368 89),Z2067,Z2747⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3049 u121 121),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z766,Z3767,Z766,Z766⟩,(R u94 (R u78 Z1545 78) 94),(R u41 Z2287 41)⟩,⟨⟨(R u65 Z227 65),Z3241,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1051,Z3908,Z1051,Z1051⟩,Z1750,(R u103 Z2423 103)⟩,⟨⟨Z353,Z3390,Z353,Z353⟩,Z1235,Z1942,(R u113 Z2617 113)⟩,⟨⟨(R Z589 u44 44),Z3560,(R Z589 u44 44),(R Z589 u44 44)⟩,Z1403,(R u105 Z2106 105),(R Z2808 u39 39)⟩⟩,⟨⟨⟨Z150,Z3105,Z150,Z150⟩,⟨(R Z908 u17 17),Z3827,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1570,(R u105 Z2321 105)⟩,⟨⟨(R Z268 u14 14),Z3296,(R Z268 u14 14),(R Z268 u14 14)⟩,Z1102,(R (R Z1791 u33 33) u39 39),Z2467⟩,⟨⟨Z402,Z3430,Z402,Z402⟩,Z1251,(R Z1976 u118 118),(R u116 Z2674 116)⟩,⟨⟨(R Z617 u80 80),Z3620,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1426,(R u105 Z2151 105),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2957,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 (R u78 Z703 78) 94),Z3672,(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,(R u25 Z1464 25),(R u105 Z2211 105)⟩,⟨⟨Z178,Z3164,Z178,Z178⟩,⟨(R Z984 u81 81),Z3862,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1600,Z2369⟩,⟨⟨Z296,Z3317,Z296,Z296⟩,Z1167,Z1853,(R u49 Z2527 49)⟩,⟨⟨Z512,Z3498,Z512,Z512⟩,(R u94 (R u89 Z1321 89) 94),(R u103 Z2028 103),(R u113 Z2724 113)⟩⟩,⟨⟨⟨Z87,Z3005,Z87,Z87⟩,⟨Z741,Z3752,Z741,Z741⟩,(R u94 Z1530 94),Z2267⟩,⟨⟨Z194,Z3222,Z194,Z194⟩,⟨Z1021,Z3880,Z1021,Z1021⟩,(R u94 Z1643 94),(R Z2404 u39 39)⟩,⟨⟨(R u103 Z333 103),Z3337,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1196,(R u103 Z1901 103),(R u49 Z2589 49)⟩,⟨⟨Z556,Z3531,Z556,Z556⟩,(R u89 Z1378 89),Z2071,Z2751⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z3073 u44 44) u52 52) u64 64),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z773 u80 80),Z3774,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1555,(R u41 Z2294 41)⟩,⟨⟨(R u65 Z237 65),Z3254,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1067 u17 17),Z3915,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1755,Z2427⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3395,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z1239,(R Z1947 u40 40),(R u116 Z2662 116)⟩,⟨⟨Z594,Z3581,Z594,Z594⟩,Z1407,(R u41 Z2123 41),Z2817⟩⟩,⟨⟨⟨Z154,Z3113,Z154,Z154⟩,⟨Z923,Z3831,Z923,Z923⟩,Z1581,Z2332⟩,⟨⟨(R u78 Z275 78),Z3300,(R u78 Z275 78),(R u78 Z275 78)⟩,(R (R Z1117 u24 24) u30 30),(R u103 Z1808 103),Z2478⟩,⟨⟨Z459,Z3436,Z459,Z459⟩,(R u25 Z1261 25),(R u103 Z2011 103),(R u116 Z2678 116)⟩,⟨⟨Z634,Z3639,Z634,Z634⟩,Z1430,Z2170,(R (R (R Z2861 u40 40) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2961,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u94 (R u78 Z707 78) 94),Z3697,(R u94 (R u78 Z707 78) 94),(R u94 (R u78 Z707 78) 94)⟩,(R u94 (R u89 Z1474 89) 94),Z2255⟩,⟨⟨Z182,(R (R Z3181 u30 30) u64 64),Z182,Z182⟩,⟨Z989,Z3866,Z989,Z989⟩,Z1604,(R u78 Z2373 78)⟩,⟨⟨Z305,Z3321,Z305,Z305⟩,(R Z1171 u24 24),(R u116 Z1860 116),(R u49 Z2531 49)⟩,⟨⟨Z529,Z3506,Z529,Z529⟩,(R u25 Z1343 25),(R u103 Z2059 103),Z2736⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3030,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z745 u16 16),Z3758,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u94 Z1537 94),Z2271⟩,⟨⟨(R u1 Z201 1),Z3227,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u116 Z1033 116),Z3893,(R u116 Z1033 116),(R u116 Z1033 116)⟩,Z1712,Z2412⟩,⟨⟨Z340,Z3352,Z340,Z340⟩,Z1200,(R u103 Z1913 103),(R u116 (R u113 Z2602 113) 116)⟩,⟨⟨Z565,Z3538,Z565,Z565⟩,(R u89 Z1382 89),Z2075,Z2787⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z3078 u44 44) u52 52) u64 64),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z883,Z3792,Z883,Z883⟩,Z1559,(R u105 Z2307 105)⟩,⟨⟨Z247,Z3261,Z247,Z247⟩,Z1072,(R Z1762 u97 97),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨⟨Z382,Z3413,Z382,Z382⟩,Z1243,Z1957,(R u116 Z2666 116)⟩,⟨⟨Z601,Z3591,Z601,Z601⟩,Z1411,(R u41 Z2127 41),(R u103 Z2821 103)⟩⟩,⟨⟨⟨Z158,(R Z3130 u57 57),Z158,Z158⟩,⟨Z936,Z3848,Z936,Z936⟩,Z1585,Z2343⟩,⟨⟨(R u78 Z282 78),Z3304,(R u78 Z282 78),(R u78 Z282 78)⟩,(R (R Z1121 u24 24) u30 30),Z1818,(R Z2485 u80 80)⟩,⟨⟨(R Z483 u9 9),Z3445,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u89 Z1277 89),(R u103 Z2016 103),(R u49 Z2682 49)⟩,⟨⟨(R (R Z641 u9 9) u14 14),Z3647,(R (R Z641 u9 9) u14 14),(R (R Z641 u9 9) u14 14)⟩,Z1434,(R u41 Z2184 41),(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700635 ok700635)
