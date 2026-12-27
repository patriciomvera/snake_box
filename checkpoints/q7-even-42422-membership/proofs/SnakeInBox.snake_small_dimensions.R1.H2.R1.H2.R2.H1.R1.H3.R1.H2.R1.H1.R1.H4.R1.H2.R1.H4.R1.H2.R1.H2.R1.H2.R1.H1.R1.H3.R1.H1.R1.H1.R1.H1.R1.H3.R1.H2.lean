import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s650785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 59930162339885) (lf 57349) (lf 57349)) (node (lf 13745439023113) (lf 3506477) (lf 13745439023113) (lf 13745439023113)) (lf 97318524526737) (lf 972891882211803272)) (node (node (lf 22541666164741) (lf 138554908639412) (lf 22541666164741) (lf 22541666164741)) (node (lf 120956816408724) (lf 3440973) (lf 120956816408724) (lf 120956816408724)) (lf 12416639127) (lf 1008921229187940496)) (node (node (lf 42333143965709) (lf 140754468896988) (lf 42333143965709) (lf 42333143965709)) (node (lf 56628003266567) (lf 3457393) (lf 56628003266567) (lf 56628003266567)) (lf 12819325099) (lf 6510338135)) (node (node (lf 1224988445433233416) (lf 3408145) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 129204361715851) (lf 175926223011896) (lf 7449927719))) (node (node (node (lf 2483200005) (lf 7449960495) (lf 2483200005) (lf 2483200005)) (node (lf 101715094446217) (lf 3506485) (lf 101715094446217) (lf 101715094446217)) (lf 132503030800529) (lf 51132458688525)) (node (node (lf 84122371432581) (lf 66528440295481) (lf 84122371432581) (lf 84122371432581)) (node (lf 86441664369572064459407374) (lf 3391829) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 35737953542185) (lf 7986667591)) (node (node (lf 86321394720901) (lf 141304224751857) (lf 86321394720901) (lf 86321394720901)) (node (lf 1384489) (lf 3375481) (lf 1384489) (lf 1384489)) (lf 35738221912093) (lf 23623114846)) (node (node (lf 936828446616682632) (lf 3375385) (lf 936828446616682632) (lf 936828446616682632)) (lf 11068316684945203691532) (lf 55530236715013) (lf 66527500754985))) (node (node (node (lf 1006706695) (lf 1657386792662171752) (lf 1006706695) (lf 1006706695)) (node (lf 87421711769739) (lf 3244351) (lf 87421711769739) (lf 87421711769739)) (lf 4094107701) (lf 990906280989769924)) (node (node (lf 1812045835) (lf 1153058410315055288) (lf 1812045835) (lf 1812045835)) (node (lf 24741763391493) (lf 3539297) (lf 24741763391493) (lf 24741763391493)) (lf 136902151184567) (lf 1827019)) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 10920940896786378424328) (lf 3416479) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 35738356211743) (lf 1153045214430691536)) (node (node (lf 10182981059645553180693) (lf 3522845) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 34637770743847) (lf 1630279) (lf 7449976939))) (node (node (node (lf 11208351879) (lf 68727597867061) (lf 11208351879) (lf 11208351879)) (node (lf 33537050976269) (lf 3260743) (lf 33537050976269) (lf 33537050976269)) (lf 16443154581) (lf 1504253957554880526)) (node (node (lf 13624270987) (lf 68727731888189) (lf 13624270987) (lf 13624270987)) (node (lf 125905424130181) (lf 3211625) (lf 125905424130181) (lf 125905424130181)) (lf 9150449853405433594008) (lf 68725718556701)) (node (node (lf 3154370575) (lf 3482023) (lf 3154370575) (lf 3154370575)) (node (lf 58827026571307) (lf 1409068) (lf 58827026571307) (lf 58827026571307)) (lf 106115691372703) (lf 7315693605)) (node (node (lf 47832447000599) (lf 3309863) (lf 47832447000599) (lf 47832447000599)) (lf 105015105904807) (lf 57729259986953) (lf 15772246187)))) (node (node (node (node (lf 1106053) (lf 110016824868412175078228012) (lf 1106053) (lf 1106053)) (node (lf 10330428896601853558792) (lf 3440943) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 132503030849705) (lf 58829040082955)) (node (node (lf 40133852274697) (lf 8121147447) (lf 40133852274697) (lf 40133852274697)) (node (lf 1302559) (lf 3359055) (lf 1302559) (lf 1302559)) (lf 16577454263) (lf 712789)) (node (node (lf 42334217674757) (lf 8255299679) (lf 42334217674757) (lf 42334217674757)) (node (lf 10847144912193109417990) (lf 3178869) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 16845856939) (lf 6510338079)) (node (node (lf 149534722342920) (lf 3522833) (lf 149534722342920) (lf 149534722342920)) (lf 1053944579064422538) (lf 106115624272048) (lf 108203214782563847118569510))) (node (node (node (lf 9463472261) (lf 7449927727) (lf 9463472261) (lf 9463472261)) (node (lf 972861642219094152) (lf 3522871) (lf 972861642219094152) (lf 972861642219094152)) (lf 8855234388183685070992) (lf 59928551661581)) (node (node (lf 110511187370117) (lf 1693419988264583224) (lf 110511187370117) (lf 110511187370117)) (node (lf 105014032031887) (lf 3359063) (lf 105014032031887) (lf 105014032031887)) (lf 66524279119913) (lf 136904298930377)) (node (node (lf 112710479126669) (lf 141304224686273) (lf 112710479126669) (lf 112710479126669)) (node (lf 31338833174537) (lf 3473785) (lf 31338833174537) (lf 31338833174537)) (lf 68723570810925) (lf 123710025179345)) (node (node (lf 936845489248239752) (lf 3490073) (lf 936845489248239752) (lf 936845489248239752)) (lf 90673421238057828838834188) (lf 55531042021381) (lf 62129454227497))) (node (node (node (lf 1543626759) (lf 141303419363537) (lf 1543626759) (lf 1543626759)) (node (lf 10537361547) (lf 3440961) (lf 10537361547) (lf 10537361547)) (lf 4094074917) (lf 990904631520952460)) (node (node (lf 2885804043) (lf 8389615675) (lf 2885804043) (lf 2885804043)) (node (lf 55528088969221) (lf 3260771) (lf 55528088969221) (lf 55528088969221)) (lf 106115288703145) (lf 1663131)) (node (node (lf 17043571204103) (lf 3252619) (lf 17043571204103) (lf 17043571204103)) (node (lf 101716705222821) (lf 3359103) (lf 101716705222821) (lf 101716705222821)) (lf 4362592287) (lf 194620672491620)) (node (node (lf 99516339658901) (lf 3473695) (lf 99516339658901) (lf 99516339658901)) (lf 34637770711055) (lf 56630687899719) (lf 8255299691))) (node (node (node (lf 13356032135) (lf 68727329300565) (lf 13356032135) (lf 13356032135)) (node (lf 10478020865789331144716) (lf 3408201) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 3825655847) (lf 12322920488879004368910)) (node (node (lf 7453250302387237781643) (lf 68726792364093) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1026915284316102788) (lf 3359083) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1531963) (lf 16980386013)) (node (node (lf 87420906365063) (lf 3383707) (lf 87420906365063) (lf 87420906365063)) (node (lf 10994520702001000833034) (lf 1671244) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 864796144299327662) (lf 107598678076773038304034852)) (node (node (lf 47832446984199) (lf 3457321) (lf 47832446984199) (lf 47832446984199)) (lf 131404458746027) (lf 12101532526851584983048) (lf 62129722712109)))) (node (node (node (node (lf 1089541) (lf 62129856929839) (lf 1089541) (lf 1089541)) (node (lf 1261038683667218440) (lf 3162419) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 106114751766697) (lf 13758980235)) (node (node (lf 79791760605864921497911300) (lf 13798705064517816729654) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 52231030431771) (lf 3490127) (lf 52231030431771) (lf 52231030431771)) (lf 9076653869361651826838) (lf 6241820693)) (node (node (lf 81000834017446539126980612) (lf 7986864191) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100616656707719) (lf 3309941) (lf 100616656707719) (lf 100616656707719)) (lf 35738222026781) (lf 778271)) (node (node (lf 97316511015049) (lf 3277077) (lf 97316511015049) (lf 97316511015049)) (lf 59926403964965) (lf 1153027620231119024) (lf 16577781959))) (node (node (node (lf 10000375941) (lf 131957436268774) (lf 10000375941) (lf 10000375941)) (node (lf 972878684850651272) (lf 3326265) (lf 972878684850651272) (lf 972878684850651272)) (lf 483381) (lf 12249124496039062568972)) (node (node (lf 110512261177481) (lf 141303956283609) (lf 110512261177481) (lf 110512261177481)) (node (lf 855771350710796430) (lf 3244381) (lf 855771350710796430) (lf 855771350710796430)) (lf 66524816023577) (lf 136354476007624)) (node (node (lf 112711552835717) (lf 141303956119745) (lf 112711552835717) (lf 112711552835717)) (node (lf 57728185999397) (lf 3195259) (lf 57728185999397) (lf 57728185999397)) (lf 95509714830349899919687724) (lf 141302345474265)) (node (node (lf 46731190542357) (lf 3277083) (lf 46731190542357) (lf 46731190542357)) (lf 95119232770189) (lf 11953940565911115702276) (lf 66528037642313))) (node (node (node (lf 4764917767) (lf 140753663541456) (lf 4764917767) (lf 4764917767)) (node (lf 12550660251) (lf 3547567) (lf 12550660251) (lf 12550660251)) (lf 7852171301) (lf 5033746447)) (node (node (lf 5033517067) (lf 16980599019) (lf 5033517067) (lf 5033517067)) (node (lf 10773348923201055662084) (lf 3424613) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 136901614280873) (lf 53332555767885)) (node (node (lf 2080514063) (lf 3318163) (lf 2080514063) (lf 2080514063)) (node (lf 828759099802173604) (lf 3473791) (lf 828759099802173604) (lf 828759099802173604)) (lf 34638307647519) (lf 15705358564)) (node (node (lf 98966248267908) (lf 3227941) (lf 98966248267908) (lf 98966248267908)) (lf 11142328850567594852390) (lf 6912794631) (lf 8255266859))) (node (node (node (lf 22541129293831) (lf 13724936101521842143284) (lf 22541129293831) (lf 22541129293831)) (node (lf 85837127663780156267462668) (lf 3539273) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 4228309015) (lf 132506252353741)) (node (node (lf 42332338626571) (lf 14020088513050138345532) (lf 42332338626571) (lf 42332338626571)) (node (lf 30239724216359) (lf 3178861) (lf 30239724216359) (lf 30239724216359)) (lf 8254890043) (lf 16980353181)) (node (node (lf 96217938911367) (lf 3260681) (lf 96217938911367) (lf 96217938911367)) (node (lf 102816082665643) (lf 2064508) (lf 102816082665643) (lf 102816082665643)) (lf 860289795624386718) (lf 134155788124324)) (node (node (lf 87421443301511) (lf 3244331) (lf 87421443301511) (lf 87421443301511)) (lf 7010555477762724118670) (lf 114912455614601) (lf 68727060930661)))) (node (node (node (node (lf 4630585349) (lf 925807) (lf 4630585349) (lf 4630585349)) (node (lf 119307280507029) (lf 3309875) (lf 119307280507029) (lf 119307280507029)) (lf 132504104607917) (lf 51132458688581)) (node (node (lf 110510650499207) (lf 16577773750) (lf 110510650499207) (lf 110510650499207)) (node (lf 10551960965571011592206) (lf 3227987) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 66524816023607) (lf 12544308438262509764628)) (node (node (lf 112709673787531) (lf 1720442135784570942) (lf 112709673787531) (lf 112709673787531)) (node (lf 127005338427527) (lf 3252619) (lf 127005338427527) (lf 127005338427527)) (lf 68723570860061) (lf 193520556818524)) (node (node (lf 114908697043081) (lf 3227927) (lf 114908697043081) (lf 114908697043081)) (lf 33538124849165) (lf 55530505183301) (lf 66528037642343))) (node (node (node (lf 13221666949) (lf 1974385) (lf 13221666949) (lf 13221666949)) (node (lf 32437673615371) (lf 3277117) (lf 32437673615371) (lf 32437673615371)) (lf 1532085) (lf 114912724082885)) (node (node (lf 7379454313395251101828) (lf 1153058410315284696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 999903581552427150) (lf 3440993) (lf 999903581552427150) (lf 999903581552427150)) (lf 94300641436780481776877592) (lf 1827037)) (node (node (lf 7527046280383705464964) (lf 1157563659344150720) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10920940896786378440740) (lf 3309947) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 35738356244527) (lf 1013431976714764496)) (node (node (lf 46731190509573) (lf 3391773) (lf 46731190509573) (lf 46731190509573)) (lf 96768634470540) (lf 125907840311429) (lf 108807751488355205487820840))) (node (node (node (lf 10134560903) (lf 140753663295664) (lf 10134560903) (lf 10134560903)) (node (lf 51129237069845) (lf 3293509) (lf 51129237069845) (lf 51129237069845)) (lf 12416622741) (lf 6375923727)) (node (node (lf 11476770955) (lf 68727732084829) (lf 11476770955) (lf 11476770955)) (node (lf 95119098552453) (lf 3424615) (lf 95119098552453) (lf 95119098552453)) (lf 136902151184537) (lf 53332555702301)) (node (node (lf 3154239499) (lf 3391749) (lf 3154239499) (lf 3154239499)) (node (lf 828759099802157192) (lf 1245208) (lf 828759099802157192) (lf 828759099802157192)) (lf 96111964126363120197550110) (lf 7047258181)) (node (node (lf 30238650343447) (lf 3162407) (lf 30238650343447) (lf 30238650343447)) (lf 91277957943849737030778894) (lf 15436669062) (lf 16040943819))) (node (node (node (lf 40134925950983) (lf 139104664461493) (lf 40134925950983) (lf 40134925950983)) (node (lf 121506572230797) (lf 3293515) (lf 121506572230797) (lf 121506572230797)) (lf 7986405399) (lf 123709085524113)) (node (node (lf 15944059559941) (lf 140754468946164) (lf 15944059559941) (lf 15944059559941)) (node (lf 56628540153895) (lf 3285391) (lf 56628540153895) (lf 56628540153895)) (lf 3959775259) (lf 139103053652125)) (node (node (lf 783713206245908614) (lf 3293453) (lf 783713206245908614) (lf 783713206245908614)) (lf 129205167038635) (lf 1441187619047702584) (lf 7047274567)) (node (node (lf 100066162573463) (lf 3375405) (lf 100066162573463) (lf 100066162573463)) (lf 8781505959783715618958) (lf 7969930299079227113608) (lf 68727060930605))))) (node (node (node (node (node (lf 90117) (lf 68726792233005) (lf 90117) (lf 90117)) (node (lf 31337759301653) (lf 3522861) (lf 31337759301653) (lf 31337759301653)) (lf 132503030849709) (lf 1663051)) (node (node (lf 40133852209157) (lf 2023543) (lf 40133852209157) (lf 40133852209157)) (node (lf 120956816408716) (lf 3457357) (lf 120956816408716) (lf 120956816408716)) (lf 16577405111) (lf 1080978823225868432)) (node (node (lf 42334217707533) (lf 8255365231) (lf 42334217707533) (lf 42334217707533)) (node (lf 56628540137479) (lf 3482023) (lf 56628540137479) (lf 56628540137479)) (lf 12819325083) (lf 53332690001951)) (node (node (lf 1224988445433233416) (lf 3440913) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 1053944579064430763) (lf 141300197744825) (lf 7986798663))) (node (node (node (lf 4630683653) (lf 7449960495) (lf 4630683653) (lf 4630683653)) (node (lf 119307280490633) (lf 3522869) (lf 119307280490633) (lf 119307280490633)) (lf 132504104607889) (lf 59928551710733)) (node (node (lf 92918464454789) (lf 66528306077753) (lf 92918464454789) (lf 92918464454789)) (node (lf 87421577519247) (lf 3473749) (lf 87421577519247) (lf 87421577519247)) (lf 35737953542169) (lf 5839052823)) (node (node (lf 95117487743109) (lf 141304224751841) (lf 95117487743109) (lf 95117487743109)) (node (lf 31338833174565) (lf 3408249) (lf 31338833174565) (lf 31338833174565)) (lf 68723839311917) (lf 23623114844)) (node (node (lf 7674638247921714299016) (lf 3408153) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11068532865973856059428) (lf 55531042086981) (lf 57731273269289))) (node (node (node (lf 1543577607) (lf 202317723713644) (lf 1543577607) (lf 1543577607)) (node (lf 102815008792731) (lf 3350935) (lf 102815008792731) (lf 102815008792731)) (lf 3825639461) (lf 8117504253868195217548)) (node (node (lf 2885787659) (lf 1153058410180837560) (lf 2885787659) (lf 2885787659)) (node (lf 55528357437477) (lf 3162467) (lf 55528357437477) (lf 55528357437477)) (lf 101717107875993) (lf 2056415)) (node (node (lf 17043571204107) (lf 3195139) (lf 17043571204107) (lf 17043571204107)) (node (lf 101716168335525) (lf 3473789) (lf 101716168335525) (lf 101716168335525)) (lf 4362592311) (lf 843877)) (node (node (lf 10182981059645284720644) (lf 3359007) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 25841409253391) (lf 5839069255) (lf 8255283307))) (node (node (node (lf 13355835527) (lf 66528306045013) (lf 13355835527) (lf 13355835527)) (node (lf 51129237020685) (lf 3293511) (lf 51129237020685) (lf 51129237020685)) (lf 1098979476296204436) (lf 1504262753647902734)) (node (node (lf 11476885643) (lf 68727329366109) (lf 11476885643) (lf 11476885643)) (node (lf 99517413499013) (lf 3260777) (lf 99517413499013) (lf 99517413499013)) (lf 9150418326558640242840) (lf 68725718491165)) (node (node (lf 81604190059559036492267526) (lf 3514795) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 32438613270539) (lf 1425454) (lf 32438613270539) (lf 32438613270539)) (lf 106115691307167) (lf 7852564549)) (node (node (lf 30238650327047) (lf 3326247) (lf 30238650327047) (lf 30238650327047)) (lf 96218744414351) (lf 57729259970569) (lf 1126030764498567338)))) (node (node (node (node (lf 1138821) (lf 1957999) (lf 1138821) (lf 1138821)) (node (lf 1261021641035644936) (lf 3457327) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106114751783057) (lf 7181262859)) (node (node (lf 40134926016521) (lf 7986798679) (lf 40134926016521) (lf 40134926016521)) (node (lf 17044242358287) (lf 3408207) (lf 17044242358287) (lf 17044242358287)) (lf 12282290327) (lf 22683500628)) (node (node (lf 42334217805837) (lf 8255299647) (lf 42334217805837) (lf 42334217805837)) (node (lf 100617059377319) (lf 3195253) (lf 100617059377319) (lf 100617059377319)) (lf 16845856923) (lf 778327)) (node (node (lf 149534722326536) (lf 3178773) (lf 149534722326536) (lf 149534722326536)) (lf 1417261) (lf 1153027620231119024) (lf 16577847527))) (node (node (node (lf 10000343173) (lf 909359) (lf 10000343173) (lf 10000343173)) (node (lf 972878684850667668) (lf 3178809) (lf 972878684850667668) (lf 972878684850667668)) (lf 8855301943827497320592) (lf 59929625468941)) (node (node (lf 110512261111941) (lf 1693419988264484920) (lf 110512261111941) (lf 110512261111941)) (node (lf 105014031999119) (lf 3424599) (lf 105014031999119) (lf 105014031999119)) (lf 66524279119897) (lf 123709622395033)) (node (node (lf 112711552868493) (lf 141304224555201) (lf 112711552868493) (lf 112711552868493)) (node (lf 57728185999399) (lf 3506553) (lf 57728185999399) (lf 57728185999399)) (lf 68723570810909) (lf 141302345490649)) (node (node (lf 1220629) (lf 3522841) (lf 1220629) (lf 1220629)) (lf 11068532865973856010252) (lf 11953940565911115726917) (lf 66527500738633))) (node (node (node (lf 2617368583) (lf 141303419363505) (lf 2617368583) (lf 2617368583)) (node (lf 12550643867) (lf 3473729) (lf 12550643867) (lf 12550643867)) (lf 4094074901) (lf 990906280989720716)) (node (node (lf 5033287691) (lf 68727732002875) (lf 5033287691) (lf 5033287691)) (node (lf 55528894341157) (lf 3309923) (lf 55528894341157) (lf 55528894341157)) (lf 106115288703129) (lf 2056347)) (node (node (lf 25839664226311) (lf 3260675) (lf 25839664226311) (lf 25839664226311)) (node (lf 97318121808009) (lf 3383707) (lf 97318121808009) (lf 97318121808009)) (lf 34638576082975) (lf 1892581)) (node (node (lf 99516071190661) (lf 3490079) (lf 99516071190661) (lf 99516071190661)) (lf 61027123585063) (lf 47833655336967) (lf 7449960523))) (node (node (node (lf 7305658333200028598407) (lf 68727329300533) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10478164980977407000588) (lf 3424585) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 3825655831) (lf 123709085556937)) (node (node (lf 1155085) (lf 14020088513050675347548) (lf 1155085) (lf 1155085)) (node (lf 1026919682362613892) (lf 3391851) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 4228358203) (lf 15101304989)) (node (node (lf 96216999387271) (lf 3457287) (lf 96216999387271) (lf 96216999387271)) (node (lf 10994736874783114616842) (lf 1835104) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 864796144299327646) (lf 16443547845)) (node (node (lf 10256632915856673923078) (lf 3506473) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 131403384971407) (lf 1477237857281687560) (lf 68726792478797)))) (node (node (node (node (lf 872488965) (lf 7584211047) (lf 872488965) (lf 872488965)) (node (lf 1261038683667202056) (lf 3195187) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 97318390276241) (lf 129206375243915)) (node (node (lf 79791760605869319544422404) (lf 136905775440055) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34636696838159) (lf 3539279) (lf 34636696838159) (lf 34636696838159)) (lf 1515577) (lf 7852433477)) (node (node (lf 81000834017453136196747268) (lf 7986733119) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 127005875314855) (lf 3342709) (lf 127005875314855) (lf 127005875314855)) (lf 68723839311931) (lf 15101321375)) (node (node (lf 114908697059465) (lf 3293461) (lf 114908697059465) (lf 114908697059465)) (lf 33538124898317) (lf 140750441873584) (lf 16577781927))) (node (node (node (lf 11074117765) (lf 131957436268718) (lf 11074117765) (lf 11074117765)) (node (lf 1269787) (lf 3506491) (lf 1269787) (lf 1269787)) (lf 483383) (lf 12249124504285601153036)) (node (node (lf 110512261243017) (lf 141303956283577) (lf 110512261243017) (lf 110512261243017)) (node (lf 999886538786652302) (lf 3318163) (lf 999886538786652302) (lf 999886538786652302)) (lf 66524279021593) (lf 123159866572952)) (node (node (lf 112711552966797) (lf 141303419248833) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727112224777) (lf 3219847) (lf 57727112224777) (lf 57727112224777)) (lf 95509714830349899919687708) (lf 141302345474257)) (node (node (lf 46730922074117) (lf 3293467) (lf 46730922074117) (lf 46730922074117)) (lf 792728653582860428) (lf 125907840344261) (lf 66528037642281))) (node (node (node (lf 4765048839) (lf 140753663541424) (lf 4765048839) (lf 4765048839)) (node (lf 1286173) (lf 3178821) (lf 1286173) (lf 1286173)) (lf 7852171285) (lf 6375956495)) (node (node (lf 80396297311661228071944203) (lf 16980598971) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 10773348927599102173188) (lf 3457381) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 136901614280857) (lf 68725987057749)) (node (node (lf 3154255887) (lf 3326211) (lf 3154255887) (lf 3154255887)) (node (lf 792726454291169416) (lf 3506559) (lf 792726454291169416) (lf 792726454291169416)) (lf 4228309039) (lf 1876069)) (node (node (lf 98966516703364) (lf 3260709) (lf 98966516703364) (lf 98966516703364)) (lf 11142328842320922066958) (lf 12027736550504451858438) (lf 7181262891))) (node (node (node (lf 40133315338247) (lf 139104933028069) (lf 40133315338247) (lf 40133315338247)) (node (lf 10478164998020038557708) (lf 3195211) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 7986470967) (lf 123709085556881)) (node (node (lf 24740957888523) (lf 14020088509751603462204) (lf 24740957888523) (lf 24740957888523)) (node (lf 25841275035655) (lf 3244397) (lf 25841275035655) (lf 25841275035655)) (lf 4228341803) (lf 139103322218701)) (node (node (lf 711647915559436422) (lf 3391755) (lf 711647915559436422) (lf 711647915559436422)) (lf 96218878664843) (lf 1581121) (lf 1892455)) (node (node (lf 100615985504407) (lf 3260715) (lf 100615985504407) (lf 100615985504407)) (lf 8781505959783715651750) (lf 119310502109321) (lf 62129722662989)))) (node (node (node (node (lf 1409392645) (lf 7584210991) (lf 1409392645) (lf 1409392645)) (node (lf 101715094462601) (lf 3326259) (lf 101715094462601) (lf 101715094462601)) (lf 132503030833297) (lf 59928551710789)) (node (node (lf 92919001325703) (lf 2039929) (lf 92919001325703) (lf 92919001325703)) (node (lf 10551960982613777399830) (lf 3277139) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 31339772715033) (lf 6376054855)) (node (node (lf 95118293049483) (lf 1720442135784439870) (lf 95118293049483) (lf 95118293049483)) (node (lf 819750800968704134) (lf 3277175) (lf 819750800968704134) (lf 819750800968704134)) (lf 35738221977645) (lf 193520556818524)) (node (node (lf 114910844559501) (lf 3277079) (lf 114910844559501) (lf 114910844559501)) (lf 59927477723173) (lf 42336097181701) (lf 62129454243913))) (node (node (node (lf 13221798021) (lf 62129856946281) (lf 13221798021) (lf 13221798021)) (node (lf 1270046982769180699) (lf 3309885) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 1532087) (lf 112713566560397)) (node (node (lf 7379454317793297612932) (lf 1153058410315284664) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8191210140077751713934) (lf 3473761) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 94300641405253634983526424) (lf 1810635)) (node (node (lf 7527046286980976582794) (lf 1157563658807279808) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10920940888539839889416) (lf 3342715) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 35738356244511) (lf 1153045214564942040)) (node (node (lf 46732801187861) (lf 3440925) (lf 46732801187861) (lf 46732801187861)) (lf 95119165653132) (lf 112163609419908) (lf 108807456308923179341512744))) (node (node (node (lf 11208302727) (lf 2007157) (lf 11208302727) (lf 11208302727)) (node (lf 33537051025421) (lf 3342661) (lf 33537051025421) (lf 33537051025421)) (lf 16443187381) (lf 7449665551)) (node (node (lf 13624254603) (lf 68727732084797) (lf 13624254603) (lf 13624254603)) (node (lf 125905692598437) (lf 3457383) (lf 125905692598437) (lf 125905692598437)) (lf 136901614182553) (lf 68725987057693)) (node (node (lf 25840603750407) (lf 3416479) (lf 25840603750407) (lf 25840603750407)) (node (lf 1400875) (lf 1277980) (lf 1400875) (lf 1400875)) (lf 106115691405487) (lf 7047258149)) (node (node (lf 47830836387863) (lf 3211559) (lf 47830836387863) (lf 47830836387863)) (lf 97318524510375) (lf 1646665) (lf 16040943787))) (node (node (node (lf 13745036271621) (lf 138555110105316) (lf 13745036271621) (lf 13745036271621)) (node (lf 121506572181645) (lf 3342667) (lf 121506572181645) (lf 121506572181645)) (lf 93696104730989123407757334) (lf 132505178546321)) (node (node (lf 24740152582149) (lf 1153060609606975708) (lf 24740152582149) (lf 24740152582149)) (node (lf 56627600613383) (lf 3375473) (lf 56627600613383) (lf 56627600613383)) (lf 8254873643) (lf 1135030266232406172)) (node (node (lf 783713206178758790) (lf 3326221) (lf 783713206178758790) (lf 783713206178758790)) (lf 129204227498123) (lf 1441187619047702584) (lf 7047274535)) (node (node (lf 100065759912070) (lf 3391789) (lf 100065759912070) (lf 100065759912070)) (lf 8781505959233624260750) (lf 936859236700815496) (lf 62129722466349))))) (node (node (node (node (node (lf 90119) (lf 110016824881924623630630956) (lf 90119) (lf 90119)) (node (lf 31337759301641) (lf 3359023) (lf 31337759301641) (lf 31337759301641)) (lf 106114751783081) (lf 7181279307)) (node (node (lf 40134925950981) (lf 8121147495) (lf 40134925950981) (lf 40134925950981)) (node (lf 990878240020267148) (lf 3490125) (lf 990878240020267148) (lf 990878240020267148)) (lf 12819292327) (lf 1080987069898653840)) (node (node (lf 24740957888517) (lf 8255365215) (lf 24740957888517) (lf 24740957888517)) (node (lf 10846928735012546469894) (lf 3506545) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 16845889723) (lf 794719)) (node (node (lf 1224988445433233416) (lf 3457297) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 1053937981860438154) (lf 141300197744817) (lf 7986798631))) (node (node (node (lf 4630814725) (lf 909415) (lf 4630814725) (lf 4630814725)) (node (lf 119309428007061) (lf 3424567) (lf 119309428007061) (lf 119309428007061)) (lf 7084346957107568115856) (lf 59929625468997)) (node (node (lf 110510650499205) (lf 1693419988264583272) (lf 110510650499205) (lf 110510650499205)) (node (lf 105014032031895) (lf 3490133) (lf 105014032031895) (lf 105014032031895)) (lf 66524816023605) (lf 7986667543)) (node (node (lf 112709673787525) (lf 141304224751809) (lf 112709673787525) (lf 112709673787525)) (node (lf 22542605918217) (lf 3424633) (lf 22542605918217) (lf 22542605918217)) (lf 68723839311901) (lf 123710025212113)) (node (node (lf 936845489248256140) (lf 3424537) (lf 936845489248256140) (lf 936845489248256140)) (lf 11068532857727317475340) (lf 46734412128261) (lf 66528037642341))) (node (node (node (lf 2617319431) (lf 202317723713640) (lf 2617319431) (lf 2617319431)) (node (lf 10671595675) (lf 3375425) (lf 10671595675) (lf 10671595675)) (lf 3825639445) (lf 936861435992506508)) (node (node (lf 5033271307) (lf 2056315) (lf 5033271307) (lf 5033271307)) (node (lf 29139809902597) (lf 3195235) (lf 29139809902597) (lf 29139809902597)) (lf 136901614297257) (lf 1826971)) (node (node (lf 25839664226315) (lf 3219847) (lf 25839664226315) (lf 25839664226315)) (node (lf 92919941079177) (lf 3506557) (lf 92919941079177) (lf 92919941079177)) (lf 35738356146207) (lf 876645)) (node (node (lf 10182981059645553156100) (lf 3408159) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 34637770743823) (lf 6912811079) (lf 7315742795))) (node (node (node (lf 11208417415) (lf 66528306044981) (lf 11208417415) (lf 11208417415)) (node (lf 51131384569877) (lf 3342663) (lf 51131384569877) (lf 51131384569877)) (lf 1499191) (lf 1504262754990112782)) (node (node (lf 13624369291) (lf 68727329366077) (lf 13624369291) (lf 13624369291)) (node (lf 125906229502117) (lf 3309929) (lf 125906229502117) (lf 125906229502117)) (lf 9150449853405433495704) (lf 12839492372788570325020)) (node (node (lf 87420906365067) (lf 3547567) (lf 87420906365067) (lf 87420906365067)) (node (lf 58826892337163) (lf 1572928) (lf 58826892337163) (lf 58826892337163)) (lf 105015911243935) (lf 7852564517)) (node (node (lf 47830836371463) (lf 3408169) (lf 47830836371463) (lf 47830836371463)) (lf 131403384971431) (lf 1477237857281687620) (lf 68727060930667)))) (node (node (node (node (lf 1138823) (lf 7584211051) (lf 1138823) (lf 1138823)) (node (lf 1261038683667218452) (lf 3506479) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 132504104607919) (lf 1486246156249423882)) (node (node (lf 40134926082057) (lf 7986798647) (lf 40134926082057) (lf 40134926082057)) (node (lf 34636696870935) (lf 3440975) (lf 34636696870935) (lf 34636696870935)) (lf 16577388711) (lf 6241820741)) (node (node (lf 80999653353768227677749252) (lf 8255168575) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96218610196615) (lf 3228021) (lf 96218610196615) (lf 96218610196615)) (lf 1126004372998013082) (lf 6376054815)) (node (node (lf 97316511015053) (lf 3195157) (lf 97316511015053) (lf 97316511015053)) (lf 33538124898341) (lf 140750441922744) (lf 16040911047))) (node (node (node (lf 11074084997) (lf 132507192090799) (lf 11074084997) (lf 11074084997)) (node (lf 7969822186296669536392) (lf 3211577) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8855301943827497287824) (lf 12249124504285601153092)) (node (node (lf 92919001391241) (lf 1693419988130267192) (lf 92919001391241) (lf 92919001391241)) (node (lf 122606218043535) (lf 3490135) (lf 122606218043535) (lf 122606218043535)) (lf 35737953443865) (lf 136904298930329)) (node (node (lf 95118293049477) (lf 141303956250849) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727112241161) (lf 3539321) (lf 57727112241161) (lf 57727112241161)) (lf 68723570745373) (lf 141302345490641)) (node (node (lf 15944596496389) (lf 3195163) (lf 15944596496389) (lf 15944596496389)) (lf 97318390292645) (lf 11953940561512800755716) (lf 66527500738601))) (node (node (node (lf 4764852231) (lf 132507191877809) (lf 4764852231) (lf 4764852231)) (node (lf 102815008776331) (lf 3506497) (lf 102815008776331) (lf 102815008776331)) (lf 7852236853) (lf 6375956551)) (node (node (lf 2885902347) (lf 8255266875) (lf 2885902347) (lf 2885902347)) (node (lf 55528357404677) (lf 3342691) (lf 55528357404677) (lf 55528357404677)) (lf 136902151184565) (lf 1126021967398912154)) (node (node (lf 1140973575) (lf 3285391) (lf 1140973575) (lf 1140973575)) (node (lf 101716168319113) (lf 3408255) (lf 101716168319113) (lf 101716168319113)) (lf 4228341807) (lf 1925349)) (node (node (lf 99516339626117) (lf 3522847) (lf 99516339626117) (lf 99516339626117)) (lf 61026049777679) (lf 6912925767) (lf 7449960491))) (node (node (node (lf 1122313) (lf 13724936103172250566708) (lf 1122313) (lf 1122313)) (node (lf 10478164998020038606868) (lf 3457353) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 7986421815) (lf 132505178579145)) (node (node (lf 15944059559947) (lf 14020088513050675347516) (lf 15944059559947) (lf 15944059559947)) (node (lf 1026919682631049348) (lf 3457387) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 4094124075) (lf 16980353229)) (node (node (lf 96217938927759) (lf 3178761) (lf 96217938927759) (lf 96217938927759)) (node (lf 10994736881380184383498) (lf 1966192) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 864796144299262110) (lf 16443547813)) (node (node (lf 10256777044238889312262) (lf 3522857) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 131404458746023) (lf 1477237857281671176) (lf 68726792478765)))) (node (node (node (node (lf 1409359877) (lf 7584211047) (lf 1409359877) (lf 1409359877)) (node (lf 84122774184073) (lf 3227955) (lf 84122774184073) (lf 84122774184073)) (lf 132503030833321) (lf 128656552321162)) (node (node (lf 84122371432583) (lf 16645021926) (lf 84122371432583) (lf 84122371432583)) (node (lf 52228882882575) (lf 3162451) (lf 52228882882575) (lf 52228882882575)) (lf 35737953558569) (lf 5704818709)) (node (node (lf 86321394720907) (lf 7449862207) (lf 86321394720907) (lf 86321394720907)) (node (lf 100617059360903) (lf 3211639) (lf 100617059360903) (lf 100617059360903)) (lf 33539064438813) (lf 15034212510)) (node (node (lf 114910844559503) (lf 3162391) (lf 114910844559503) (lf 114910844559503)) (lf 59927477723179) (lf 1613893) (lf 15503777959))) (node (node (node (lf 13221601413) (lf 131957436235950) (lf 13221601413) (lf 13221601413)) (node (lf 17044376608779) (lf 3178813) (lf 17044376608779) (lf 17044376608779)) (lf 168229171806260) (lf 100344827939107644646129676)) (node (node (lf 6198790635083801870468) (lf 136905641107641) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 999903581552459926) (lf 3375457) (lf 999903581552459926) (lf 999903581552459926)) (lf 94298575369917379513745432) (lf 136354476007576)) (node (node (lf 6346382602072256233604) (lf 1157563659344281824) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 57728185999369) (lf 3244411) (lf 57728185999369) (lf 57728185999369)) (lf 95509714816837451367415836) (lf 141302345441489)) (node (node (lf 46732801155093) (lf 3326235) (lf 46732801155093) (lf 46732801155093)) (lf 96768634470564) (lf 112713432342661) (lf 62129453998121))) (node (node (node (lf 79187223900077411688054791) (lf 132507124760752) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 15944730714125) (lf 3227973) (lf 15944730714125) (lf 15944730714125)) (lf 93091568025198314593222676) (lf 7449698319)) (node (node (lf 9597722763) (lf 2072701) (lf 9597722763) (lf 9597722763)) (node (lf 10773348927599370608644) (lf 3539301) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 106115288604825) (lf 53332555767837)) (node (node (lf 25840603750411) (lf 3350935) (lf 25840603750411) (lf 25840603750411)) (node (lf 828755251310133384) (lf 3539327) (lf 828755251310133384) (lf 828755251310133384)) (lf 4228309023) (lf 7315726437)) (node (node (lf 1237015) (lf 3309861) (lf 1237015) (lf 1237015)) (lf 11142328850567594852366) (lf 127007083520135) (lf 109412288176133265261412394))) (node (node (node (lf 22541666164743) (lf 139104933028021) (lf 22541666164743) (lf 22541666164743)) (node (lf 86322065875085) (lf 3244363) (lf 86322065875085) (lf 86322065875085)) (lf 3691307031) (lf 132505178579089)) (node (node (lf 42333143932939) (lf 141304224719069) (lf 42333143932939) (lf 42333143932939)) (node (lf 56628003282983) (lf 3260781) (lf 56628003282983) (lf 56628003282983)) (lf 4228341787) (lf 123709890863261)) (node (node (lf 783705509597364358) (lf 3178765) (lf 783705509597364358) (lf 783705509597364358)) (lf 129204361732267) (lf 35738356260921) (lf 7449944167)) (node (node (lf 100615582834823) (lf 3309867) (lf 100615582834823) (lf 100615582834823)) (lf 8781442908838841073806) (lf 119311039013001) (lf 62129722662957)))) (node (node (node (node (lf 2483134469) (lf 7584210991) (lf 2483134469) (lf 2483134469)) (node (lf 119307280507017) (lf 3391797) (lf 119307280507017) (lf 119307280507017)) (lf 106114751733905) (lf 42336231399437)) (node (node (lf 110511187370119) (lf 66528440393833) (lf 110511187370119) (lf 110511187370119)) (node (lf 10551960982613777399822) (lf 3293523) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 66524279136297) (lf 7986733143)) (node (node (lf 112710479093899) (lf 1720442135247568958) (lf 112710479093899) (lf 112710479093899)) (node (lf 1035927981128999046) (lf 3309943) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 35738221977629) (lf 193520556818524)) (node (node (lf 114910844559497) (lf 3293463) (lf 114910844559497) (lf 114910844559497)) (lf 59926403915789) (lf 55531042054213) (lf 62129454243881))) (node (node (node (lf 7231862348606289805445) (lf 1657386792662171752) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1270046982634954762) (lf 3326269) (lf 1270046982634954762) (lf 1270046982634954762)) (lf 12483739828) (lf 121510062301325)) (node (node (lf 1138699) (lf 9445854497302812229816) (lf 1138699) (lf 1138699)) (node (lf 1351717) (lf 3490145) (lf 1351717) (lf 1351717)) (lf 106115288719529) (lf 2056413)) (node (node (lf 7527046286980775231620) (lf 1157561459784024256) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 89464347826474012186542088) (lf 3375485) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 4362592315) (lf 1153045214564942032)) (node (node (lf 46732801122309) (lf 3473693) (lf 46732801122309) (lf 46732801122309)) (lf 96768634421388) (lf 125357748953220) (lf 108807751456828358694338600))) (node (node (node (lf 13355786375) (lf 68727597867109) (lf 13355786375) (lf 13355786375)) (node (lf 51129237069837) (lf 3211591) (lf 51129237069837) (lf 51129237069837)) (lf 12148056213) (lf 7449862159)) (node (node (lf 10403045515) (lf 68727732019293) (lf 10403045515) (lf 10403045515)) (node (lf 99517145063557) (lf 3539303) (lf 99517145063557) (lf 99517145063557)) (lf 7084382990303170461848) (lf 68725718556749)) (node (node (lf 2080497671) (lf 3424517) (lf 2080497671) (lf 2080497671)) (node (lf 32438747504683) (lf 1294366) (lf 32438747504683) (lf 32438747504683)) (lf 106115691405471) (lf 7852630117)) (node (node (lf 30238247673863) (lf 3227943) (lf 30238247673863) (lf 30238247673863)) (lf 97318524510351) (lf 57729259987013) (lf 16846250187))) (node (node (node (lf 22541129293829) (lf 138555110105268) (lf 22541129293829) (lf 22541129293829)) (node (lf 86321998758028) (lf 3375437) (lf 86321998758028) (lf 86321998758028)) (lf 12819308727) (lf 132506252353681)) (node (node (lf 42332338626565) (lf 140754468946140) (lf 42332338626565) (lf 42332338626565)) (node (lf 30239724199943) (lf 3408241) (lf 30239724199943) (lf 30239724199943)) (lf 8254873627) (lf 1826911)) (node (node (lf 1187857) (lf 3244303) (lf 1187857) (lf 1187857)) (lf 102816082649227) (lf 175926223028284) (lf 7986864231)) (node (node (lf 100066162565254) (lf 3440941) (lf 100066162565254) (lf 100066162565254)) (lf 97318524526761) (lf 972888033719779464) (lf 68726792429645))))) (node (node (node (node (node (lf 141837671120900) (lf 110016382146554406048989228) (lf 141837671120900) (lf 141837671120900)) (node (lf 31337759285257) (lf 3408175) (lf 31337759285257) (lf 31337759285257)) (lf 97318524493969) (lf 5167996939)) (node (node (lf 22541666230281) (lf 8121147479) (lf 22541666230281) (lf 22541666230281)) (node (lf 120956816359564) (lf 3539277) (lf 120956816359564) (lf 120956816359564)) (lf 12819292311) (lf 1080987069898621072)) (node (node (lf 42333143932933) (lf 8255365183) (lf 42333143932933) (lf 42333143932933)) (node (lf 10847144912192706764806) (lf 3539313) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 12550758555) (lf 6510338079)) (node (node (lf 149534722342924) (lf 3490065) (lf 149534722342924) (lf 149534722342924)) (lf 1053944578930204810) (lf 141300197695665) (lf 6912794663))) (node (node (node (lf 78582687194285503361908741) (lf 7449927727) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 828746454143238280) (lf 3506487) (lf 828746454143238280) (lf 828746454143238280)) (lf 8855301943827497320616) (lf 51132458639373)) (node (node (lf 92919001325701) (lf 13872496543863466164280) (lf 92919001325701) (lf 92919001325701)) (node (lf 122606218076311) (lf 3539285) (lf 122606218076311) (lf 122606218076311)) (lf 31339638497305) (lf 12618104422856248573974)) (node (node (lf 95118293082253) (lf 141304224686305) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727112241189) (lf 3449251) (lf 57727112241189) (lf 57727112241189)) (lf 33538661785629) (lf 141302345490653)) (node (node (lf 936845489248256136) (lf 3473689) (lf 936845489248256136) (lf 936845489248256136)) (lf 11068532865973856059404) (lf 55530505150469) (lf 62129454227529))) (node (node (node (lf 4764803079) (lf 202317723697256) (lf 4764803079) (lf 4764803079)) (node (lf 102814874558603) (lf 3408193) (lf 102814874558603) (lf 102814874558603)) (lf 7852204085) (lf 990906280989769868)) (node (node (lf 1812062219) (lf 8389615723) (lf 1812062219) (lf 1812062219)) (node (lf 55528894308389) (lf 3228003) (lf 55528894308389) (lf 55528894308389)) (lf 136901614297241) (lf 2056395)) (node (node (lf 1140973579) (lf 3227907) (lf 1140973579) (lf 1140973579)) (node (lf 101716168335497) (lf 3539325) (lf 101716168335497) (lf 101716168335497)) (lf 4362592303) (lf 876647)) (node (node (lf 86321931657349) (lf 3440927) (lf 86321931657349) (lf 86321931657349)) (lf 61026049810447) (lf 4899528711) (lf 7315742763))) (node (node (node (lf 13355901063) (lf 66528305913909) (lf 13355901063) (lf 13355901063)) (node (lf 51131384569869) (lf 3375433) (lf 51131384569869) (lf 51131384569869)) (lf 4228325431) (lf 1504262754990080014)) (node (node (lf 13624500363) (lf 68727329235005) (lf 13624500363) (lf 13624500363)) (node (lf 125905692565637) (lf 3342697) (lf 125905692565637) (lf 125905692565637)) (lf 9150449853405299277976) (lf 15101305037)) (node (node (lf 96216999387275) (lf 3358983) (lf 96216999387275) (lf 96216999387275)) (node (lf 32438747488267) (lf 1638472) (lf 32438747488267) (lf 32438747488267)) (lf 105015642808479) (lf 6778560549)) (node (node (lf 47832447049751) (lf 3424553) (lf 47832447049751) (lf 47832447049751)) (lf 105015105904783) (lf 1477220814650114056) (lf 62129722712141)))) (node (node (node (node (lf 9262121092) (lf 7584211051) (lf 9262121092) (lf 9262121092)) (node (lf 10330428896601853558792) (lf 3522863) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 132503030849681) (lf 15772262603)) (node (node (lf 79790579942186610048679940) (lf 7986667575) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 34636696870927) (lf 3457359) (lf 34636696870927) (lf 34636696870927)) (lf 16577388695) (lf 7852499029)) (node (node (lf 81000833945388945089052676) (lf 7986864223) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127005338443943) (lf 3277173) (lf 127005338443943) (lf 127005338443943)) (lf 35738222026797) (lf 6376054815)) (node (node (lf 114908697059469) (lf 3227925) (lf 114908697059469) (lf 114908697059469)) (lf 24741897609229) (lf 140750441922736) (lf 16040911015))) (node (node (node (lf 13221568645) (lf 132507192058031) (lf 13221568645) (lf 13221568645)) (node (lf 972878684850667656) (lf 3277113) (lf 972878684850667656) (lf 972878684850667656)) (lf 450613) (lf 12249052438445024641036)) (node (node (lf 110511187435657) (lf 141303956299993) (lf 110511187435657) (lf 110511187435657)) (node (lf 122608365592727) (lf 3539287) (lf 122608365592727) (lf 122608365592727)) (lf 66524816023593) (lf 136903761928345)) (node (node (lf 112710479093893) (lf 141303956250817) (lf 112710479093893) (lf 112710479093893)) (node (lf 31338833158153) (lf 3187075) (lf 31338833158153) (lf 31338833158153)) (lf 95507501207548606221221916) (lf 123709890961617)) (node (node (lf 29139004497941) (lf 3244315) (lf 29139004497941) (lf 29139004497941)) (lf 97318390292621) (lf 11953940565910847266820) (lf 57731139051561))) (node (node (node (lf 2617434119) (lf 141303419117745) (lf 2617434119) (lf 2617434119)) (node (lf 10671579275) (lf 3522881) (lf 10671579275) (lf 10671579275)) (lf 3557072917) (lf 7449698375)) (node (node (lf 5033385995) (lf 1702428837122228282) (lf 5033385995) (lf 5033385995)) (node (lf 55528894275589) (lf 3391845) (lf 55528894275589) (lf 55528894275589)) (lf 101716973658265) (lf 1810525)) (node (node (lf 25840603766799) (lf 3293443) (lf 25840603766799) (lf 25840603766799)) (node (lf 6789194545579406164104) (lf 3441023) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4228341791) (lf 1925351)) (node (node (lf 85772108734596) (lf 3178789) (lf 85772108734596) (lf 85772108734596)) (lf 11142112669538808283150) (lf 5839052807) (lf 8255266891))) (node (node (node (lf 13745036271623) (lf 13724918087123332661300) (lf 13745036271623) (lf 13745036271623)) (node (lf 10478164998020038606860) (lf 3490121) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 4228309031) (lf 114912724066449)) (node (node (lf 24740152582155) (lf 14020088513050675216444) (lf 24740152582155) (lf 24740152582155)) (node (lf 1368103) (lf 3506539) (lf 1368103) (lf 1368103)) (lf 4094124059) (lf 14832738461)) (node (node (lf 96217938911371) (lf 3211529) (lf 96217938911371) (lf 96217938911371)) (node (lf 10994736881380318601226) (lf 2031736) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 864796144030826654) (lf 15369543845)) (node (node (lf 10256777044239291965446) (lf 3195179) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 131403384938639) (lf 119310502125765) (lf 59930564993069)))) (node (node (node (node (lf 2483101701) (lf 62129856897071) (lf 2483101701) (lf 2483101701)) (node (lf 101715094462613) (lf 3277107) (lf 101715094462613) (lf 101715094462613)) (lf 106114751766673) (lf 1679437)) (node (node (lf 92918464454791) (lf 16645021878) (lf 92918464454791) (lf 92918464454791)) (node (lf 10551816850382935736334) (lf 3195219) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 35737953558553) (lf 7852433429)) (node (node (lf 95117487743115) (lf 1720442135784570974) (lf 95117487743115) (lf 95117487743115)) (node (lf 127005875364007) (lf 3228023) (lf 127005875364007) (lf 127005875364007)) (lf 68723570860077) (lf 1843297)) (node (node (lf 97316510998665) (lf 3211543) (lf 97316510998665) (lf 97316510998665)) (lf 59926403964941) (lf 46734412161093) (lf 1108016365720617126))) (node (node (node (lf 11074183301) (lf 131407344877742) (lf 11074183301) (lf 11074183301)) (node (lf 32437673631771) (lf 3244349) (lf 32437673631771) (lf 32437673631771)) (lf 1499317) (lf 12249124504285601103884)) (node (node (lf 7379382255801213173892) (lf 141303956054201) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 999903581552459918) (lf 3408225) (lf 999903581552459918) (lf 999903581552459918)) (lf 94300641436780481776877608) (lf 136354006106264)) (node (node (lf 7526974222789667537028) (lf 1157563659344281792) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10920724715757726105608) (lf 3277179) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1564735) (lf 9445746397716005191888)) (node (node (lf 29139004465157) (lf 3375389) (lf 29139004465157) (lf 29139004465157)) (lf 792728653582860428) (lf 125907571875973) (lf 66527500509225))) (node (node (node (lf 9597689991) (lf 1153054011731607728) (lf 9597689991) (lf 9597689991)) (node (lf 33537051025429) (lf 3260741) (lf 33537051025429) (lf 33537051025429)) (lf 12416622757) (lf 7449862215)) (node (node (lf 10403029131) (lf 68727732084845) (lf 10403029131) (lf 10403029131)) (node (lf 99517413531813) (lf 3359079) (lf 99517413531813) (lf 99517413531813)) (lf 136902151184553) (lf 68725987057741)) (node (node (lf 2080497675) (lf 3375365) (lf 2080497675) (lf 2080497675)) (node (lf 828759099802173576) (lf 1179664) (lf 828759099802173576) (lf 828759099802173576)) (lf 4228243487) (lf 7852597349)) (node (node (lf 17044108140551) (lf 3326245) (lf 17044108140551) (lf 17044108140551)) (lf 11142328850567594819598) (lf 13423403142) (lf 16846282987))) (node (node (node (lf 40133852209159) (lf 136905641205941) (lf 40133852209159) (lf 40133852209159)) (node (lf 121506572230805) (lf 3260747) (lf 121506572230805) (lf 121506572230805)) (lf 7986405415) (lf 132506252353737)) (node (node (lf 42334217674763) (lf 1153060609606975708) (lf 42334217674763) (lf 42334217674763)) (node (lf 30239321546759) (lf 3309933) (lf 30239321546759) (lf 30239321546759)) (lf 8254906427) (lf 139103322218653)) (node (node (lf 783713206245908618) (lf 3244301) (lf 783713206245908618) (lf 783713206245908618)) (lf 102815948431499) (lf 1441187619047702584) (lf 7986815079)) (node (node (lf 100615985488007) (lf 3326251) (lf 100615985488007) (lf 100615985488007)) (lf 8781505959783715651726) (lf 972891882211819716) (lf 68727060930637)))) (node (node (node (node (lf 4630618117) (lf 909419) (lf 4630618117) (lf 4630618117)) (node (lf 119309428007063) (lf 3424565) (lf 119309428007063) (lf 119309428007063)) (lf 132504104607913) (lf 59929625469003)) (node (node (lf 110512261111943) (lf 66528440393785) (lf 110512261111943) (lf 110512261111943)) (node (lf 10551960982613777367054) (lf 3342675) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 66524279136281) (lf 6376054807)) (node (node (lf 112711552835723) (lf 1720439936224313406) (lf 112711552835723) (lf 112711552835723)) (node (lf 1035927981531652230) (lf 3342711) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 68723839311925) (lf 193520556818524)) (node (node (lf 792713258540826760) (lf 3326231) (lf 792713258540826760) (lf 792713258540826760)) (lf 59927477723149) (lf 46734143692805) (lf 66527500755017))) (node (node (node (lf 1105927) (lf 1657386792662171752) (lf 1105927) (lf 1105927)) (node (lf 1270046982769172490) (lf 3211583) (lf 1270046982769172490) (lf 1270046982769172490)) (lf 1482805) (lf 121509793800333)) (node (node (lf 1006739467) (lf 1121531563521802424) (lf 1006739467) (lf 1006739467)) (node (lf 29140078370853) (lf 3514795) (lf 29140078370853) (lf 29140078370853)) (lf 106115288719513) (lf 1810587)) (node (node (lf 7527046286980976582788) (lf 3162371) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 10920940896786378440712) (lf 3391869) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 35738356211759) (lf 1153045214564909264)) (node (node (lf 10182836931263069331460) (lf 3490077) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 1433647) (lf 125358017388676) (lf 1925227))) (node (node (node (lf 10134610055) (lf 68727597867093) (lf 10134610055) (lf 10134610055)) (node (lf 51131384569883) (lf 3227975) (lf 51131384569883) (lf 51131384569883)) (lf 16443154597) (lf 1504262754990112838)) (node (node (lf 11476787339) (lf 68727732019261) (lf 11476787339) (lf 11476787339)) (node (lf 125906229469349) (lf 3178857) (lf 125906229469349) (lf 125906229469349)) (lf 9150449853405433594024) (lf 51132995575837)) (node (node (lf 3154239495) (lf 3449251) (lf 3154239495) (lf 3154239495)) (node (lf 25841543503883) (lf 1376296) (lf 25841543503883) (lf 25841543503883)) (lf 106115691372719) (lf 7315693637)) (node (node (lf 47830433718279) (lf 3260711) (lf 47830433718279) (lf 47830433718279)) (lf 97318524477583) (lf 40136939708425) (lf 16846250155))) (node (node (node (lf 40133315338245) (lf 136355885383860) (lf 40133315338245) (lf 40133315338245)) (node (lf 990878240020267148) (lf 3391821) (lf 990878240020267148) (lf 990878240020267148)) (lf 12416639143) (lf 1080987069898653896)) (node (node (lf 24740957921293) (lf 139105000128732) (lf 24740957921293) (lf 24740957921293)) (node (lf 56628540203047) (lf 3441009) (lf 56628540203047) (lf 56628540203047)) (lf 94905178124558541550600218) (lf 6510338135)) (node (node (lf 9346855575561) (lf 3375377) (lf 9346855575561) (lf 9346855575561)) (lf 129205167055019) (lf 175926223028280) (lf 7449927751)) (node (node (lf 1253401) (lf 3457325) (lf 1253401) (lf 1253401)) (lf 106114751783085) (lf 972891882211819656) (lf 68726792429613))))))
set_option maxRecDepth 524288 in
private def p650785 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xa6c14e8049000e24fc4a18941128a262c4cb81c30d1207b26aeca4d13960a6a6adc5491a25356633786b09aaf2cfc5a08ab7177d35362108d4c9a87350c5ae4d55993a070a6a9c67b10b1350e3678d4316d5354655a8d4f96962a226a6c67510b1352e1308d129a8715243838d429a9304446a3c00712ea3516597893e9a87098461f857c9a7b070c4c58941127e284454a8007086a14ec69e8cf30af935065a58a449a7b14ec69e868a9a7f1a7c0f64d3d8e06079414d4d3b8a8a2d8a69cc5c70b862f9268bc10b16c2104c0cf81651a2e0d6269bc81d1a6b1c8c699cc1d108534c616c83589a5f14dc15b816d16c614e421a8a11142e25044a6898b1296070c003869500f23042695cb571a2a09843678b6b0d721afc6954d2d983a1c8a695cb650e462af44b18a4d181f15f429b8547181d34a64b08b01108d349e40c88449a1b343404a81a89a4b14dc2be437586ea2d8a691cab5156e25a44ad89c3167e23cc34b81c5131625045088a95086a1a2c29d8703053534865978ac29a3f1c2468ec5490e3a2e7414d4c1b812a306a68dc81b108534660b4800e98af025c62b4d1785b2003a68acb5b035603ac35f827c9a2732ec2be4d1187ae210c687ca0516962bea686c1a50352059460d4d0b8816108c20e8b6316da2d7c40d8d098f6620fa683c787060d34160c483d518b225fa681c85916d934064288b6c99ff2cac4d4cabf135133f64b08985031133ee0ed8c330af533e655989b299ef25545894cf582a2062233bc67716cd33ce5228cf19696270a677c14102c206942078b6299db25a44bf4ceb962a2242674cb5f06162d8a673c71b156a2ae44b4895f138626946684ce5891e07ea671c947000d33860c48c350aed337e3f38842976f0f545db83ce99bb0b5c1de4cdb9252216266cc1d719af001c11e8cc39986251a66ac947007e001a63fcc7f0e41334e11e89b592aa26d2668c1d9053e119c1084ccf930a258455d8722999b28d429a4ccb96322a62664c1df0421331e4b18abd0e4533165448b4b14cd30065b08c0116bd330e58c89ae998312c42568b6f16be24845e94cbf92ea043a65ec57f197730f43914cb98a8232de38f8cb5987a15fa659cabf149932c633d8b66995f284421a4cad935e08f2655c69719531c8c63acba711e5095612a8b5b046606ac63a4ca788a61a5c652cc9d0389328e4c88ca19756001a4e5c9631395327e2a081e3053d32763458c9b93162cbc54a4c99845212041184c97931632565978a10992720bc4168750992302cc5af4c8f986a15f2646c581191730dc4234c8983aa0842643c57d190b30d40c44c838d2e23ba640c72318ff062463ecabb18f72c0c4c24c79831231de2c08c35986a261263ac0eb04f931ce5608c718afa31be4b28a4e98db01d4179821118d70cfc634c9a713d32c0c4f44c6798761c7a632c8c116dd318e626872298c3250454a868a97832af45e088f098bf1fec60fcc1f108531764b48b491239316e1ea8ab518b32d2c5024c578146003a62ac23d086a314e4d78c5196322852627cab70e3d313660e884698972c0c5804c49985e2ae2623c2b5056e05a40fd4c4588a623ca621c22b046201640fe4c418af630fe38e8c3d949a30ee55f8abc987315f461bcb01186b2c0c5254c33842230c65248c2f964e2692616cb0718570cfc4f6c96513d930a65a58b48984f232411e89af1292285454c8435036a1a2a612cb41167d308e218823c814b02945b34c21908e307e38c8c1d96022c0c55d4ba7974e2cfa60dc0a1001d306624984af182e089a3bec91b123a1df44484c17815a2d7a60ac8ef11e21d744374c138b8e1982608c5c70bcd303e5b1816d056d30363da8846981714dc2a48b5d02da0ae2604c5b50c01301e292857c980b163c2c9855d0ac2133421e4c038e261ba439e4c0185b20ef25ffc30b08792ff6091812516c21fec5b44bfb8a422fe61d98b6097ef19e437b8b8697eb19e435485fe97e714845f182d514222cbc4e74bf183aa06ac1008bef844e2d625f6c87311752fae439890097d306b40d88bac97cf092413f4be58b36165c5d6c007175a1a2a5f1c51d0a2210d25f0c16b02ce003a5efc14117bb1c4414e4bdb886a284c50a89451292276c4f88bdb07a20f5418382950f0a247a5edc36d0e8e1f44183891d052a0f5a5ecc36702aa0f525ebc08716be2f5620a885897a7108442c4bd190ba22b25e7c9bd13ff2c0c4ff4bcd8c0217fc2d985b50ea217540074bcb8f1a1d425e4c71b178f18dc5e2cab717872d0453f4bc1957e2d1242bc85716d92efe383871a977b1fa45ddcacb0e912ee61ae83d497271b6c5c98b89152a2cbc5844bb78f020c1a5dac75d0eca0eaa5d9c00712a2253a5d8c7070e412ebe5c98007175b2a6c5d5caf912952ea625e84c908792e8e5d18722974f2d0455b4ba5905a2d8a5d1cab717432d044dc4b9f8e422e764e18b4b15692e6e46188c110ea224c21e4b9989a2131421e4b978f6222b25cac7b311592e4e36a868a97231b6c3914b8f8cda181c5b44b8d8a7a15ea5c5c6a90d5a2d9c5ac808d04252e263478870970f1aa44918740970b045c1b983b697071e643d287489703118443f4b7f86260b5c21e4b7d96be0c3c5b14b7b8dfe1a2a1aac35516bd2de65af8b6105b60ef25bbc66f0b66192a5bac80f102a1d225b9c7fb108d) (ReplayFast.packedGroup 6 0x345c5b0843505ae0b6c274843d091a220445d4d59895a2d7c62b80bd01622d9c5b586d70e462ae44af8a6b156e256c59f84b116de081c24b81ff088a124c00d81ab01d621445ad82610362345c21a86b31ab10ede3a882db076d34e62f68d390bd53566461885b119223ba68bca11142e25044a68b091296001c2e385e70b3218a443788f290a3090413f40ad96ea2d944288b5716d636945af8d1716d202b45ae844501d636d413182611a26119c68a8d591422226c5c1c941145612ea056cb5916be02b45b58445092606ac07582871b6e36ec1188b5b16c6098c130881d0e462aec55e896112c62c0452688430afa119c29c84351422285c4a0894d14562b2425d889b17061ac43f48d6308262d8268bc1ab09262d6468b80ad01d6089c6c8810b16c2104c0cf835700be360a68bc0ad01d60a1c1138b5b03e2345a6accb590356124c05682310a8a2d8c2038d59035136ee0d580eb050e2d6c1318723157625845808db716c636e640e88449b6f02b46d9c4071b4d36965ab8b59035636946d94db5835634aa6d9c1ab01d60a1c5ad82631b631c8c55d8daf92c22c046934d6d929e2acc5654d3d931e2c644bb4c1184aa006c13182610e4634f455c8695181f257c53585ec90a32db45ab8b7516d62d94608885116d12f4e5e98b5e90a303ac33a864716b2124c5b281ab10a22d7442c840f0a92303c6b68b5b1a97098c6a54d6d84fe068411380e500be05ea607c6111835214607586750c8e180c0d5828716b60984428880b0c221b243608c1b034205043828c0f0cca34be6a78a4498232db45ab849316d6095400d80eb18222d746c8826301ea042c5b0841b1b5e34bc5af835710a60d643c782db1ad934be07a8263088a095400d8d2e9b5f2d6422280ad16be34be24a87070a9234bc6af4dad939236ae5818a8e9a631a542f34d2f938625a455a8bbe98232dac00d81ab01d60a1c5ad826304c203d40858b610836214c4058b59092606ac6d582271b4e067c0f88b630282059415182ad001e30446988b5e982312545ac841b1a1a19ec5b384450e46304455a8ab9065225a44af8a0514d634bc1eb4dab96b2111403680ad16be1254608cb590836343433d8b670e462ae455e895f12c629ac526857d0a7a10d45088a17128225344c5894b0386001c34a8c109b531c1c14e4da782da067a6d2c493095e1ed45b78b67015e1abc1184da39a9a2d7a6d0cab91b3f2c9c5354d91835636160758d2b850e2d6a68ac4670a7610d25bacd2b1a2a2dd2655c3fd07f20fdc185837108792dd65b58b651a562dd41038d910d9e1c8c55d8961130a06240a08abd12c629345808ab712b629fc2588497088a2dc46c28d7d1956301c29b86b90d7e0adc0a88b5c9a8b001c6a28a52995702fc00d81c51b3e32ac0894d7d92ea25dc4a0894914222c346be4cab8a461fe46554d9f8d2a1fdc42186550c59364668a8d909b3b0b6c3a84d91895a2d7c5b6849716d61b3c222801b1b22094c07f826101da1bec5b084151b372164336872316ce2aec55e896112c626145268d9a9b232d6c1038497088a1bbc5b58b710d9e006c5b480f10e462aec6c88961086a261450b81891af325344a5814d000d2dd65b28d2b1af234545ba4d9b8afa14f421a8a17129a252c0038d9580e636060a681889a2b1bc408086ed16d11bc63788b5a96eb2dac367844500362dc468a825301fe098407686fb1b0212646ca8723156e2aec55e895b12c2258c59f8b01149a301c5ba84351422285c4a0894d13162b240e1869711e623bc3e18b83121621125bacb710d9e111427b88ef11e21d74451884516e21b3c27b88ef0d2e070c4c5894115862dd26cac499088a006c6ca4d998e0a247a6cbc5ed0bd61a542e38ca29b2b2d845b6841510b219b45b38723157236444af843514d6284450b8941129a262c4a581c3000e1a540398c109b032dac5b883210d9e36042338d939976301a6c0c445097628ac5168941128a28445858d809ac320bc416875105b635841a84c95897610d464a8a2a9b23144c6c7cabd12c6293429e857c9b1b01cc2f5804d0311360e24581fc9af334ac5b2801b16be35e407f810104c203b45b486ed1b05362e6148a449b1306246c3cc7d0e3d360e5af8495095e2dac367844516e2360c3918ab715762af44ad896112c62cfc5808a4d0afa36140e1869711e623bc3e187f109ee10d450b894d15921d24485879d108936164c58993128225445088b111af9360e5b58b71095e125436784451b061a5c3918ab715722af44ad895f12c62cfc4f38a4d11e623bc2be87c309ee10d45088a1712822534578894b100e001c3aa8761121a01c419d804b18fd360e0e1898b132625044a88a11162236066bb84349aff17b42f581890d2a0134651cca3038535f664184349af32d6c3788d789af733c44bf4d79888a125400d81bf1316250450884351326254458884af16d61b3c5b88d778e46320e2898ab7157a256c4b18b3f149a15f427b8c83182935d64b18abd176135ce38382989adf35bc2f54d71887a159c1f84d6f908a211c3bf87f50e9216c45618b2f14a535b61dc87db0ea135ae21a8955143535a64a08a950b861a2a6b3ccbb1acb151c2be4d638cde02c41ab81a302ca05a400785b50bf61e542ec4d4391e6216c35988c29a5734545b28d2b1a8535861f283b69abf)) (q (ReplayFast.packedGroup 6 0x4445bd80c5017e19921fbc723157a258c5268abb12c22c0455c895f14d62adc4ad89fb156a25a45448b6916be03ac079857d0a6e34e45b1840702da0d640d182bd0cde2d9c4a7880b101e0fdc1ad83a3107635bc2f64d398afa14e421a8a11142e28644a0894d12a22b7c4a58a9d000e207469c8b7b02be210c42286670eaa1de43de4c9b96ca2dac5ba8b57015a043433d84ad16be125c64d8aca9a9b0f1c4214c9b96d62db4222801b1a9a104c2038b6116c6042c3fd881d10862c044b08abb0e461c843488b7b193607126a6cb6b16da1114249801b035603ac1438b5b04c6098407a810b0e462d8455a8abb157a25a44b08963140a2c04526835706b20bbc16c82d705b634646a68b63061a0c3c1858cf7001e1d4421e87d707ca0fb46b9c24d0a19353640e857d108614e43f38435142a285c4a4894d13e2252c1b6800702be0f4a68cc1651a3133de1858cab0aca10f264bcc97038919ee5b5867b15972d743838203088a095400d8d710e4202fc5608953853223064b289cc8cf712b45af84930842216433d8b6706b20d5c6a68b69040e125c2228b6b003606ac07588c1050e2d6c13181b101ea042c3918b6105b20b5c429800f10160c4467b843d09d210d247bcd4107ad23062568b5f09622dbc6a68b69084207fc24981ab01d600344288b5b02162d844298ce50f1e0c7c24686b311810ece003895512a504365ab8b65015a12b45af8c57017a04341018b75088a2dac12a801b11ee2db41d98d7316ae12b45af8c57017a02c45b38097040e125c0ff8445003606ac075885102ca2d6c131826103621c8c55c8abb157a257c4b0896314d62c045268d7d033a2b2c088897512ee25044a4893f14aa001c2e38da58bce17ac3ac85b0959702f42be85371a722d8c6de880b129f210c42287550fd21e6c3a48ac3159625044a88a53129e16c46d24dbd87f20fdc18580e31b7707ec1584d7d96d22d5c62b80bd01622d9c0758d7d022225d432589410b2a24fc6d2c5e70b8e001a6becc57017a02c45b3857d0a6e34e45b184071afa202c42188450eaa1fa43cd864b0e92165456585e712a2171c4a780069afb0fdc07386469a73207429c8843108a10d43aa87e90f3634e21d9cb6516d62dd45ab80ad021a23dc5b684ad16be315c05e8203088a095400d83b31ae72d746b8c7070e422ad44b489c305360a6468a815d175535664a28a5c876712b45af8c57040e125c222801b035603ac4288b5b04c609840d8810b0e462d8455e8963149a2aec4b08b010826315c0b280bd01622d9c0758d5916c60dcc1d9880b19ee10d42748d63170935a63c787509ac70d1416b8d708acf159c21e4d59903a15f442288430a721e9c3cd87e71a7710d469cc749142e347657c8ac887670fd41a283b291ef12b45af80b116ce081c101844516d609546a68b6911ee2d743838d3904c6347269cc70704aa006c6d289c312d2299c55a871b0d22189c0e285e71ad2262a47bc4ad16be12c46a68b690842315c0588097040e125c0ff84450926006c0d580eb10a205945ad82630362042c5b0885319ca2d8c429880b017a2d9c5b5872319ee23dc21a4ce588422e14416882f1b3923de2748b6f077e23dc43a843d0d6623041278ce509120ac247bc8bb11ee1e2c3eb883699ef2ae44af8a6b156a25a45448a17143225344a8894b153a001c5bd85c70cbe18742f3410f9a8e043a086c10d1ab22db45b58b6516e202b42568b5f0406125c2588b5716ea09540758d391b22098c0d88723156a2af44b489631386293467b8b5d1a76067c0a08d729a77101c69d8c0699ef2d945b882630e462af44b18a4d157625845808ab712b62cfc1308b6916ae111424980eb19ee1fe45b0841306ae0d6416c82ef156a25a4502801b1afa044405e80bf0186003c1868b631a8720741e94cf791e623c467b8407108620745b14cf79ac62d9c603884709ee1e9c67b84349a8335045024d39821a35645b68b6b16ca2dc405684ad16be12c424b81ff16ae11142498c57017a34e413182610e4636ec6a14cf7943633dc4374dbb80361fe46be81109aef16c42f64d4396ae2dac3918ab712b62cfc0588d4316dd34e600d810f12ea25dc4a089491422263c5868435038a1a446bb4d1792c229b2086cd5916da2dac5b28b71015a12b45af84b116ae2dd407586d70fee1c8c55b895b167e043468b8db49a4702fc2ba82969a2f2dbc2498261021623cc5b0885b082622ec1ab848d11971e4c44c410d96d62d945b880ad1ab22db436b87231572257c5358ab712b62cfc3fb84ad16be12c4103849716ae2dd4222801b0162315c5b380bd1a2e2d744658723092e12c422282550036348c2918d7d0219348e3918203092e11146914d1798ae02f40588b6716d62db436b87231572257c5358ab712b62cfc1038445003606ac075885116b6232e13081b10fee23c44798d17086a34e446587a70f36348643787491a422c226accb65015a12b45af8b571a9a2da45b280ad16d62dc4101844504aa006c36b8723156a25a44e18d5916ba1c1c14c829b02ba345405f8bab800e2eac50b4da58e0e152414d4d8387ee2d8a6accb6b16ca2dc405686d70e462ae44af8a6b156e256c59f84ad16be2d5c21084b116de081c24b8b75088a124c00d81ab01d635641ab835910b219ec5b3828716b609840d880f50216) (q (ReplayFast.packedGroup 6 0x8ac11880591a3b00a400740a78136029c0074d1584562d6267bc60519671a2c3a48d1d1535325e039807f000d320e40e8840982314942c04bff99ea15245bac987196615fa558c0eb02060ef61de8b60952b200c3fe82d494d71e1c3bd85ea9423200c29483aa932b0bc42a983d693270d742a683d4931f0d7c1ea49618b26163c2ae8ba892a32b24438894d161d25265648748928b2b1c3a449418b86199a42cc4cb08791b962ae82430569184e3038be48b2315842c8430f85de1e5a185c55d0b190a1e0d281a902ca315a142c843108e23cc47887750f921d5c69042278e12152414e41bf833e213c0d040b3813a02a400740ad96d62d94056844504aa006c14281bf092e080c10380b316ba352c0c4897f130a25a44b089c315760a5c3918d150d22098c64b411192a2264a059cb65037e12b45af8207092e02cc1428b6916d602b45ba84450926006c075811101fe098c13080ed16c21c8c55d8abd12c2258c4c28a4d031215f40a08c1116c60ff41ac835705b20b5c16d830f061633dc18683e5001e1d4421e8613049a03a20dfc0b3050a2dac5b280ad088a124c12a801b03562d6442c8b6d050e2d740df80ed044e07546b841bf96ba111412a801b037e262c4c6898f128225144a4899514222a544b78a371562345453586e5000a03bc6da89c3138e25a44af897f148a2ad457d8aab031215f439186911b7e10d429a846b08da125447480930d16211c2f087030d4d1b965358445003606fc4c58941142234544c78949156224fc12a8d3d1afa001c6cd80430d220a5c4e18969148a15f429186e494d702fc0bf8d7c850f02b442c8b75003606ac075828716b6098c13080ed14d62d945b68b6b088a2ffc24c8723156a2aec55e896912c2258c5448985149a06242be853d086a285c4a6894b000e011c40c87050ccd2ffe2228d1308ce1c8c55d8961130a06246de8a11142e25044a68a2b129612ec038800694d702b407581ab16ea02cc1438b5b01fe2d84076826104c621645b68b6b003605fc3918b65088a2dac65d857d08ce30445b1849314d62dbc2578b5f07fa0534003894b129a285c21a84e906b20d5c16b8bfe94d72aec4b089851572257c5358b59088a124c0d5889b1a622d9c357822d03e60534003893f129625044a68b09142e10d42748c831aff10f46b7cd6f16e134c62228d7f1a6212ea42ccb6516d62dd4056828510b22da26dfc5130dc936d614b829d08d634fa6cdc4451a2a1c8c6898ab50a1e25a421a89c308d60a5a5bdc08b0311216607581ab050e2d6c07f8b6101da0984131844500362dec3918abb157a25844b18985149a06242be84671b7e01c40398b5f16ce1054336885896f7111400d8723157a258c526857d08ce3702059c28516d62d940568b75088a095403680b3092e080c5bd8b5d1a96062463f897f130a1c0c4b4896113862aec14b87231a2a1a4450dca1b0d16255454f4d4b888a006c05f8149000e24fc4a58941129a25d44c58a171a2a10d46cd8d4b0225366e00d80ff0a1e07142be869119752dee5b28b6b16ea02b414280b3092e01b4222801b0222098c13080ed03621c8c55e8963149a15f429e8435142e28644a6895112962a745bd80069b2f285c21a4d6f90ea24026b0c5b1038a36d452b4c11829614e40864b83882a35825bdcb7b029a31fa059c06d16ca11145ac8d9716ba35bc5b68d9b16be026c05980a716ce003c05e8d7d04c6098468984671a2a304450887b1170535f62228255003606fc69e898b1afa25042358467127e001c0a481891b5335ec14b4d9b80da111412a801b092a366c0368495088a006c6be8d3d04c609846e14d7d888a006c07f81bf1316250449f8a11000e345421a81490a1e321a6b7cb5900da11140758da916c235f45af809b014e003c05e8d3d04c635ba6bec44504aa006c24a8d7d1b37001407680bf037e06244c5897f128225a44ca8a111386345414e82970e0607b26bec49516d22d84222801b1a7a098c1308d7d1b3534f600d81131a7a06fa6e2cd7b031136a6036844504aa006c07f80ef037e262c4a0893f1422001c68a8149031225fc4b489c31b51365e5ac8b65003606ac0758dc50136029c007885116b603fc131826116c235bc5b68b590136029c00780bd01662d9c190806d088a1c8c55c8abb157a257c4b0896314d6261452681890afa119c69884bb0f62365a698ca2b145a25044a2893f131a001c0e1804d1a6135be5ac809b014e003c036841510a635bc1dbc41506e620b441783b69b8b2d9400d81ab01d62d7c1438b5b04c609840768dc38e462af44b18a4d0afa01b455d8961130a062424a84451b8305346dfc0071296253450b8dbd8a7a10d26bfc7b51afd36d64a689909afb100c6b7cb6319371c8c565cabb12c2261441dc153031119ee0a685c70312179c1fbcd9f13050a160568b7501d604046da411196b606ac0758245050904365d58434815b04345b280ad16ae2dd45b5867b16da326c5658b69095a2d7c2588207092e2d5c2228493003603ac6c8826304c206c43918ab515722af44b4895f12c62a245358a4d07ee2d84209883b16c605b40d1866f16ce044406280bf10321c143324d3990ea253e16b8462822304444ba89771282252449f8a55000e171c2f585e70f4e16c241dc81d0afa14e421a8a11143225044a88975153a) (ReplayFast.packedGroup 6 0xa240be8176833f067c5ab42b7856e2d7215dc2bb16b90ae615c8b5c834306845ab41a7834e2d5a2dfc6170b7d074e12981d283a307fc0e841cf84a607fc0e745bd8bb616f21d7c3af16c104b65b0812d16b5049e0938b5a82572da45ab812b16c1104e5b08b5f08262d5a1fecb6316c20ff45af441996c22d9420c8b6c882f2d945ab841716c10ffe5b08b6507fe2d8a098cb6102622da2091cb5702462d82200cb6116ae10045b1417b877e0a240bd4179877e0a240be817888570efc41c857302fa0e2c2154425877e15cc190817d07161092216c3bf064205f441c8573085906960d28b568347068c5ab41a983522d5a602cb6f16ba30145b2412f96d204bc5ad411f96d2047c5b0411996d204645ab412596d204945ab466f96ce2d5c3378b688ce72da45b5867316ad19b65b68b670cda2da2338cb6916da19c45b5467596da2d5c33a8b688df31be45ad463f8c7e2da237bcb5b16e21bdc5b546e996e21ba45b5472f8e5e2daa376cb690dda2dc2373cb690dce2daa393c72716d51cce3998b6a8c7b18f45b446f396d22dac3798b708de31bc45b846ef96d21bbc5ad46f596d22d6c37a8b6a8df7235412987170c2e1bea392c72516d51ca63948b6a8e2b1c5c1448714855b0ab45ae471396ba1c4c5b547418e822daa39cc73916d51cde39b8b6a8e7f1cfc5b54b8596c62d5c5c28b6090ab21545b6485390a62db249dc8d50e2e15cc41c893a926f235444d8573107224da49cc8d50ae61c5c44d893898072d745b88c0316d510365b18b65081a2db2202c40516c9102e5b28b5708162d8a498cb6516de24c45b5441f96ca2db420f8b5e88472db45ab842316c90ac615c86c50561049e5ab812716c13af647988f110c23aee46484349d7312c43918eb791563ad655c8eb3964e2c92758c7f90ff61be65b886f916d13abe0c58187010e053c20242b5856a08bc15c80dd01653ab60c58187010e054c202cb5f080a2d8a755c08b010e2d9c355c6ab16b13aa6044818a9d4f113c0e14ea58d521ab45b3808916b13a8e37986ab0e813a860a881869d3f054c4c94ced99da199a74ec4cd098210f26e6c887110a174c3458dcd14b93a6e26781c904613a6642f885d1b793a5e42f81b119fd3a56136820913722d044d14cff842633fc4564e938a5a0ef2748c2f505e635b2747c83f12b62c1c4ca896592ca283a746c68f036209ca745c5491d130544743c711053d08a61148b589d0b2114741c1871d032c144c3cabf130d39fe73c88a492b720fc57e895b167e39f647888f31cf7232473cc85f10c2286a68ec0d51a3939de33586e70e7939d66dd8065056139ce0d481251a32069a738c26f04d614ac0d88a1b943610d2737c6d70e3d39b621e85010b1139ae40d88451a1e0f5244bc89b112d39a60a789c38e1231fa4b4c3710ab60fca4afcab5157225a44af89c3134a0a6412a820a9ccf015c732c0df001d398e03683569cc30d5c1a8802d05d9397e0438c7e9cbb0e9c1d5835d06c20afc1618d3a9cb712bc2bf4e599b0e062a42cc4bf10b1395e29b85451cab0ac45ae4e538772141c13e4e51805204da6cdc16f049a159415b44e79b362d8a272c4e7086e1392727c2131c9b25944d548c3925a230a725c237046a0432724c1db1c21391e54d868a9c8b29bc4784e4388ae0baa159c2b316b9390615a8b5c9c7f24cc39f4e3d8a92301a71dc2bd068138e611f81b7198538de4ad8233137209ba648cc9116b138d60b281a49c67076c1084dd78ffa375a686cd0d16b938c60808c7798ee062a717ca4f0bda25945384e2d991e062a715c82d031538a6661823e9c4f23bc48188a89c4b12243cb4e138016384a711ca8316062d0a537c8c71965258e4b18a6e98a710d4629823e9c43151c0a98c8f0305387e2a3891c9c3b1a2c6e689da8b2312f42c84e1b8b8a1e7c2f54e198ffa385e2cc86369c2b12c46be4e13801a02da708c68b15362be40eb894b000d383e3338cc50bd538362e285c31b6a33dc5458bc30c65382e11a8be49c1316646e386371c0f2f0c5344db58cca36d4333464b8256192a702c95b167e23ca1fcc2ad055e0fe2701c5c3175923ee47d8b709c0314946ffc4af0b0137f62e185ea9bf7192c5b44df987f22d8a49fc93f000d37de2cc8dc69beb35041ea40bb8016003405d4df38016003405c456796c615942b3458f8b1e2d92263c4c709a610f26f8c57b1bdf30d40c14ded96aa36760c2882d92ca26221fac41507ea20b44178d9d076937ae2a28b7519e937a6055809f001d379e02e85d69bcb10dc21d847d19560e226f1c3f516c537864618b6e9bbf24cc4968b6509622dba6eec213186215fa1fdc3fb16c5376e3018664929b049c4a64cd9853e336414e4cc39986001a4a3cb19128d37660eb810c9baf21744794dd58fb221524a6c67d083606924a4c94d1291374e6bd829c9ba307bc6e7c68b132e37365998a969adb1d246b680069b1715ec6c58dbe9b971bf439c4ce182a6151c6704a8982a21c445444dc98a8e35f26e3c7ab0bd9278e22f82ea92ab25544f14dc3886a07bc6e0ca131666265a6dfc91d123e231c6dec887110a32ca544c18312fe25a454486670cca17146dac5c319ed366e1b883f09afb2dd40c54d718a8a0a726a5cd17165134f63328ced830a33b4544440388062db2698c309086a276c5998a128457)))) (q (q (ReplayFast.packedGroup 6 0xd445af435386a62d7a1a7c34f16bd0b5e5af82d716c10b665b082d916bd0d5e1ab8b5e85bb0b745af44c996be13245b244bd96ca12f45af4ba996be2ea45b24b9996de2e645af4bd396b2305c5ab44d796de2d7c26b8b64970f2db45e98b568c8b19145b446498c922da20fac1f516b117562ea8b6681332d9c04c8b56813b2d9c04e8b5881372d6404d8b5e812b2d6404a8b56848f091c5ad424d849a2d72127c24f16b909065ad824116b9059e5b1816716ad05ae5b1816b16ad05965ab816516b905be5b1816f16b905c65b1817116b905a65ab816916b905b65ae8b6302da2d5a2ebc5db0bad06560ca8b56832306445ab440796c62d7c2038b5688372d845ab841b16d910465b08b6508222d7a201cb6108062d8a204cb6316da10245af442196da2d7c2108b569097212c5b6440f96c62db42078b56883b2d945ab841d16bd10565b08b6d082a2d7a2c3c58716c91bae5b586eb16b509261248b5a97032f9c5ad46478c8e2da2320c64116d1190e3218b6896ef2d9c5ab8b7716d1226e5b58b6f16ce2e1c5b8473b8e762daa39ec73d16d508961128b588447088c5ac46ab96ce1aac5b5421984322d622fac5f516cd17ce2f98b668d5b2dbc5b586ad16b117be2f78b668d532d9c5b586a916dd1ace38b81ff0bb61aca35ac1ff0e2e226c35a46b18e2e176c44d86b0916322c45b748af915e2dba45bc8b716dd04ce5ad8b6902662d82094cb5b16d204a45ab418f831e2d5a1d8c3b116c1046e5b0811b16b5045e5b0811716ad09ee13d8b5a84f309e45ad419b83362d5a13ac27516b504865ad812116ad06360c68b56822b2d6c08a8b56823b2da408e8b5a909b21345b645f18be22d9a335cb6916d619ac5b3467996d62d9c33c8b568cef2dac33b8b6c8cfb2db45b5867d16ad213e5b68cb116ad20e64278b6c8d0b1c5c0be861710721a12395c72b16d51cb63968b6a8e6b1cd45b5484990922db247ac8f516e11cc63988b6a92472dbc5b8892316d524be5b78b6d125e2d92496cb6d16de24b45b5492196da2dbc4908b70924b2dbc5b8892516c922ce4598b6e92532db45b8892916c9249e5b68b6b124e2dc2495cb6516e224ac5b5493396ca2dac4998b6c91ab226c5c048959136225243dc8d5113621ea35bc89b0bb607fc35b42ed87160bb209fc38b04a605f430b813e826f094c30b817d026d2f865b18be116ad04ee129838b0c2e05f409d483597fa2d5a418c83910610efe1df88391069220646a888090ff226c43f43f387e62d8a5e6cb67179a2da241bc3bf106d20ce1df883910650a061408b5a84fb09f45ad427f84fe2d6a141c28316b50dfe1bf8b62870f0e2c1c34383877e0e2c1c1437986f22d821bac37516c10fae1f58b62875b0eb45b043e987d22d8a1eec3dd16c50dee1bd8b6086e72d841b98b6286fb0df45b1438187022d8a1bbc37716c10e161df838b07090e261df838891ff23fc5b848f991f22dc21f7c3ef16c50fb61f68b6287c70f8c5b143e587ca2d8a1f0c3e116c50d0e1a18b5e868b0d145af4347868e2d7a1edc3db16c50c365b1830d16bd0c76190831c87bf0f7c5b1431986322d8a5bfcb5f16fe2d8218fc3bf063d0c5e18b8b6286270c4c5af431186222d7a18ac31516c515c61df82890ae10c6e1df8321063507f614481fc83f307fc14481f883f707fc0fd44dd83fe15cc19084dc90fb235444d887c89c3226c0ff857309c1138e44d832103fe138a26fc89b064215cc26f437196c60dc45b048d391a62dc2125c24b16b509461288b5c8ad715cc144856a87cf0f9c5b1455b96c6156c5b2455f96ca157c5b1456d877e0a242b9856c855f0abc5ae42ab85562d72154c2a916b916162c28b648b07160c5b2456f877e0a242b9856e8ad30efc2b985688acb2d742b28b628ac72d945ae856316c515865b2856116b915765b2855d16b916e62dc8b688b672da42d98b668b6b2da42da8b668b6f16dc5b345bb8c2e176c2dd493591aa226c38b8839126924f644d88390e2e15cc49e435986b22d7a45ec8bd16dd08c61188b58845b08b45ac422f845e2d622c4c58916c922fe45f8b6e917722ec5b748b991722dba2fec5fd16cd2e6e5b78b9b16e117ee2fd8b668c0318045b345ff8bfe2d9a5facb6f16ce2d5c5fa8b6a8bef17dc5b343b5876a2d821ddc3bb16c124064808b7091fb23f45b843b987722d825f5cb6f17d62dc22c9c59316c916362c68b648b17162c5b246839072176c30b817d0d0519fe38b86171072176c33f46878e2e05f441c85db0d0d1a0638b817d0c2e176c340409f96ce027c5af40b196ce2d5c0588b5e833306645ab419383262d5a1a6c34d16bd02a65b380a916b108861108b58843b08745ac40af96ce2d5c0578b58814b02945ab40a196ae02845ac40ab96ce02ac5af4197832e2d5a1a5c34b16bd32466488b6681472d7c0518b56812f2d5c04b8b5e833b06745ab40b5864207fc0be80b4816f05f40ff85db016d10a61df883902fa0c841c58428884f0c842b983bf071620e421342eb86420baa174c32107160ba2272c3210ae6226c0ff84e497172dac5c58b6e8c7718ec5b446158c2e1852308c61116d1183e3078b688c7318e45b440b982fa176c19080b8827b0e2c1298617027904d6129838b02fa04d209cc38b0c2e05f409c417382fa0a240b94175877e05f40ba4177877e) (ReplayFast.packedGroup 6 0x293c507830d1056151c1e8857d06b6148477ec2d707693bee2a2857c9df319f477586750db21c8c5608a51149e16042908cdd0246045c0078ef506193bae33e89a511963bac08a8121001e3b6c18680651de63bde2588ef58e0a151c65a4ef3899e3bc60e48bee9dd726947754eef8e0e1c845608a51149e3bb62a4857e9dd73ba422c8de89dd309f435f8d2a9da3269476883591dcb116c74d4cb5996a1c8276fcac11dbb25941eb48cb886e10e443a8921173222ec4658eda934b19f4427843900da21445e9819903263b7c76e84b11dca14dc2bf8a49149a2c9c55f89a5157a084c39181ab1dcf1b3c6954ee589623b945288ac10e421bf43838241056d3b9652789ab0afe084c0d5827d0a92090276fc1991dbe148466e4edf8cfa19d436c8bd31dbe3b8e2588ee18e4630f661e85809dbf19f45e98439109e3b7643a892117321acc6f04e438962390a76dc35308ae0d5a76cc45908ba0d4276bc12317c13b565be83509da7249c6814ed188be3a6a767c2d71d920ef406c83b49d9b0b5c1ac4ecb909e2152764c94d06b13b1e5b088549d8b1b3c36c892712013b0e4388c6116112b1e3a48af316322b1a580c885123d2b6e5818adb0f1129fe55b8abb16822c0c53f8b011d85377e31b85971bbd25464a887489d871f9c41e87cb0c652a0e5818a82964b2c945938b4e97c7285c5f14ec18e66069a75fcde50d8a0ae231fc45b08ae0ed41de80d909a210dc1ba8eab1d5a0d4c0368029129a003c02e805900ae3afc47f8ec10ee216ec31f4ec196c21d4444b87969d7f1b0c35e86cb1202249c07582b31d6305445d88eaf98fa060a756cb7d061a1d4400780350ee13aae0918851001e0c341a94ea58f3e22aa751c7ab10e13a76075819e9d3723e435e89009cef02f40074e738a7a39ca73ac721158229444d582130356118a739c5430a92370a509cb33142610d26e0c1ed1b8210d2736c2dd1cc70c340074e61949a394e61d87209c8732ec2bd4e359c6a10dc21c884f06b20d5c16f8b7d0ea20e046c185370ad6390c29087050e422b045288a4f0af612c4728c6b10461390e08a8d0a9c7f09bc1198e549c6b06ac6f4806d17a612c410989a5164e2ae4709c7050e4137a622e83589bcf0b7c1ac4ddf8c6e18cc2cc8cf69b972d844294c938f1622625b3c46103a12d96075810301fe1be41414b5d8b1e164c2ad8ba885630ac45ae4b5b9d622d6a5acceaf16c90ad65b38b59056a2d725b8cead16c92dae7558b6a96df2dbc7528b6a96d32da45b88b6b16b23a8c5b34b5f96de3a745b249e396b62d6474d8b5e86430c844f14b6d8642390a5b1cb6d1bbe2daa5b0cb6d19262d8a263cb59098e2dba461cb6d16de230c5b54b5796da2d9471f8b6a929b2d9c6f48b5e8dcb372c5b5461796b62d943728b5c84a72dac5ad8b6116ae25345b6417d84a605f430b8e508bb7176c6f341ff83fe05f42ed8e12845708ac5ac4df396c2394c5ad4dbb83fe36ec5ae4de583fe39d45ae45678ace2d724a7cb5f129e2d826b9cd7316b925a65b18b6512d22d82273c4e716c10fd65b68b6316be0fd45b04dd59cc62d7a5eacb6d16be2f545b0464b96d22d5c3258b609b6f2d846f28b5e9b6739b45b243f996ba0fe45b14d9b96c6366c5ae4da796ba38d45ab459196ca2d742c88b5e92c32d945ae896116bd02ce5b380b316b10e2e1c58e6116bd0c2e5b2830b16b9368e5ae8b691ce62d5a42ccb5910b22d92053cb59014e2d7a05dc3210bb607fc05d4d7f8642176c0be8df29adf37545b64d3996d22dac73b8b6699bb2d8466e8b5e876f2d845b18b6d076e2d7a672cb5716be2db45b08ce516c52e0e5b08b6316da2e0c5af4cab96c22d8c6558b5e98af2d7c5b78b711a722d8260dcd6f16dd21465ab8c5716bd1c5e5ab8c1b16b115ce5ae885116b50a1e5ab8b5f050e2d72056c7170ae602b26b1cd7f16dd34365ac8d0d16ad354e5ac8b6316be2d5c6db8b5c9a332db45ab8d5316cd342e5af8b6316ae36cc5ae4cef96ae2d8c6d38b5c99b72db45b48da316ad33065af8b6316c2358c5ae4cb196ca342c5ab41bf96da06fc5ab4c4396ae34645ae428996b20a246214c9996da33bc5ab4c4796da2d5c6608b7098132da46048b66983332645ac4c1796da2dc466d8b6498172d5c0ff8c4716b92ff65b18c0b16ad2fde5ac8c1916ad2f5e5b68bd716c120be5b6882f16c52e965d28b6c91a323445b8427784ee2d6a0e6c1cd16b5224e4498b6e84872d6c1218b5c848b2d6c1228b5c90ef21dc5b7487990f22dc2439cb6f10e62dc2151c2a316b90a9e1538b5c854b0a945ae43f187e22d8a0fbc1f716b921d65b7887516e1071e5ac81c716b507265ad81c916b1072e0e58b5883e32d640f88b5c842b08545ac41f396b207cc5ae44c396be130c5ac48b5916a2dba25fcb65097e2d6226acb5916ca13545af44c596de13145af44d196de13445af44cb96b2132c5b244cf96b2133c5af44d396de134c5ac44db96de2d7c26d8b588437086c5ac44cd96de13345b244c196de13045b24217842e2d6210fc21f16b113665b78b5909b22d925f6cb6f16ce2dc45ad8b5717ee2daa5c7cb67171e2db2357cb6716de1abc5ac42e785ce2d8216dcb6105b62d7a170c2e116bd0b961728b6085bf0b7c5af42e385c62d821a4c34916bd17e62fc8b6697cf2dc45f68b6e86a3)) (q (ReplayFast.packedGroup 6 0x124c2c04f51895a3b8266acb1919a93d3e2928f4d8db63b827a5c7f70ff204aa7a4c6d90e453d1604687b5068221144f38b2715fd3d065a089fa9e7b293478ccabf157a384a788c35f1d213b3e44287a1115539d60fd82ba992f1b2c13f4bab8d5a378254dc24104f926266428e5a930b26141098b03134d232e77a8b608bb726242ed806d1535176e4658e75124e26242ed8921087e3d0416f83590926133c5588f11011201ec0378ecf1e322c0c4c28c97030d29b635a85fe931339d42ed88cb124e3d0443c82df1e7a1dc42ca87050e422b0455d8a511606293c4d58a6d13120d6426780890cf6179c2e18f48931339d449388cb0bb63d0479e8f450e0a1c8455d8b0314da2b0452889891356293c16f88790ee216e42ca843f00da19ec63f818b0bce054407585c31e920d445c1805b175602dc00786f903923c9a7a4c43f0926133c2bf8f479ce608427a2ce75124e232c2ed8f411df31d2c77c4f438d8e23fa7a0c80b16c21c142a381530e4231fc5608a5100da283c76d8f3f85de0f5a79ec87905be3cde2d987708bb7176c4658f111e6e0b5c42a806d0cda0d6404484ce9e6f3c4403685db119639d4493843f10aa19b476d80890e0a133c390835915822ad422f845d05ba29445a58a4f139a26245a48bab0df223fc4628e1f061a003c08e8f2704fe15240a8823305393cce097800e9e2b16543204f11919639d44938921087e3c54382872118fe2b040a6814714a2293c4c4818b01f6001c788894a9e2b232c73a892719ba3726075863f831617c63828f128bb739d449385f100da176c16b835909263bd431f45db919639d449089270be201b421f81031e322c0c4c281870082176c1ac8493099e01ec64bc705028e1c840038ac11296294457c8a4f142e3c542bf45db8be2232c73a8927020610fc490806d1e322c0c4c281870bb60b7c3a882dd08ba050473a8edb1196249c382815302a21c841868ac1001e29441c08a4f1b0614dc2be85210de23c9a2f8ce751196249c490843f192e2a6c46582d70be20d6254dce75124e2484465843f192e0b5c54d8cdd076a016c01480d9001d2a6e16b88cb1db23c244a785f19562124c6e4863e8bb7232c73a89270bb617c454d8b7d1db63c2403688ff1e661b3c29b8df90282320254dc5f10bb61d3c54d4f2b80da38546484a9b9cea151c4658927124210fc79982ef1e6e3cac0818a9b1e723cee0a98a511312061a79ccb5515822a4c382882b02a61c7c333891f0da2011c6e64f378a8e232c7958103031625fc4158153169628141eb4f2b88723caa799ce751196249c76c8edb1e1201b447f86cf1e66294479acac10e0a1c7a799ca4f131215fc0c584931e63040c4a745f18bb6232c73a892710aa1c143908ac114a2283c52789890be2151c41581531dea15f41ea83d7030e124c1c982ef1e5f0b5c1a845f196fa3b6c784806d11fe062c31e86f901fe33722edce75124e248421b88c510aa225c2f8866d0e0a1c8455a8b4b1692387c5be8edb0bb61e5a2f8ce75118a249c46585f11db60bbc5be85470e0a20ac0a9891d07ae3cb64b28b548be339d421b8921112e215446585f1124d325e78c8103192d3cae16b8cdd076a03641c445f18d0232442f884b11dea2df273ac437087239d443a8b99117622643c588529e5334ac06b82809e4f09041404f258356084a2f8cedb0be21e5a791c065063d16ee01785ba9e430724787c245050139d67878e751a0620ac2a384391e420b5c66e83b510a603643ed83889e43232c0a9867102063c744c2897f16062d2c5258a050afa15fc1eb852109620bbc37b81c91db634ac14080d7014d3c760a981869e1f3c747878f1f905e214a787cf0f0ea13c765d288529e2f31ec0c34f1195f2285c78b4c97960626140c549a585ae269254dc5471e32040c5818985030e062c0a28c9712962be450b8a9b1e22293455f8abd0e421c8c38086d10d153c6e02d831e9e33292c55d87210e461c04368868b153a2acc50c8f179e223c5629e854308693c462bf857d0932143c21a4e758e0a39d47888f13930a2c0c55d87209e23232c68188530cda3b3c081818702a62d84787c8791d353b3e21c82d719ba0ed476780d90fb60e2431f4e758e0a232c3908ac114a2262473a82d719ba03ac0c3818b02a601b431f83589ceb232c3828721156a2d2c5a48ac114a239d4786c6811a0539d621f88cb149e26245d586f9120223f443c88c51cea2474785c80b10a539d62a38dca975714842be80ff0a7a150c0c38b87831610d40a6814700fe2eaa465c8cb1cea2e1a784c45b08be0d42783c6fd0e22310c15c4e759e0e028c4288e7511963c2429b85470a922f841f880d9050d3c267838bd3124e2484258857f149a2afc55e87210e0a249a783ce751db53b4629b85470a9205b46fc4e7591962e1c46584371242249c768806d012e2f4c1a28347096221543c7831f16c21c1443c8e749da3232c42a8ed1119610dc3c7831f00c2069a782c16107ad3c0e55f86cf157a1c7277fc6cf0e393be63a688369dd71b0c47f4ed1919621541f781a69c6b0454090800e934b0dd41da48cb8cfa19d44d288cb1dd61b643918ac114a2293c76888491db63be477f849306b20b5c16e8521001e15f42a38be11c69387e4158e1e9e03116c22f834e9dff0bbc33e8eeb0cea1b643918ac114a2) (q (ReplayFast.packedGroup 6 0x1d9c7ed504f85ae3d5275dc55b0b1d252e0ec81d703b6001c4a1894b16662be458a8a171d761df2797cb7d1e5d41362b1858aa0972e844c049b3847e0dbc4d98ab313e941262b1858ea08f021c0c05045950e280e5288a02a0870e9c820cf41130140fe387829ea07b163c81dc55b16be164a81cc2c30f5e279281bc2f5067d40d60d481a701aa04f4004817aa067015c0bd49e593ca0eaa7ffcfff07a940c6375902f8e261cf2816c6eb0e8140ae2a9891ca0531aa430050278d2a008c0e250258a2e408e1ae83a694230afc5084a19943210d2810c5f70c0201742ec501f9b0e40527bec06d1ef940761228e40a037361c0c250198d721b1414050178392345280ac1030315404e0a98c7ea023140c2b88244a01f1bbc125900d85060a0401881d0a017092c1415009835e06c44374e0d9c1a199a4fdc029027927961a089fb16822792803c49b067d32be5978cae97e301b45f8493f965e24fa802c6030d99332e3458ccb14e9400e7158ac0a003053c0c34fff87ae0d847884ffd9a2a074c7fdc22f005634523c8c6af1f9a1e446324ff98d5a1d027f8c55d1fe1314621a8c51146d3fce3598c649fe3158421e4fed848a293a7e6c5f71f9a17fa7edc75906813f3601785be9f1b1c242ab814f05393e1e45a86e911a623ea527c283050200c45b34a058cda340a1c1c7df0a120e0a465c6cf1fb63f344658fd9077a28144908d0311fa3ed43408fd0940b1b3c7c38fcd11963f6450285471f1a0ef415e8fdb06b63fb47f9806d1fe2053c5d88ac114a2283c52783cf0afe3fde1778ff589260d5a7f9c8cb0d9e3e1c7e68fd9140a151c7c68fdb1cd23fc61418d2b048223547da88fe9f1b0ef415e8f8d05b624847f6c08b0f6e12bc72d83411492279e59389e6940b3f6c1ad8a051f0d3e361de890105b60b9c1904a0582a6151c41583d51fc628141338b4b1e7325fc0c348cb9fb23f347ed86cf11961b6433686471bf616cc68187e101ce24847da838908723e6a465cfcd1fb61b3c46588fd1f1a3ed2465cfcd1fb60d6c7c389210a8e232c336815310560f546828a0f14a23ce2465cf871f9a151c7ed835b10aa202c465806d02a63412465c8550fb624841de8fed0bf61dbc3a888cb0f1e124c25783569fdb1f6c3c688369fd317fc300878d0ede1d427e6cfe91f161b5c7ed86cf1f9a1d343f08fed0c913fbe3b783bc9f9b3e2c36d86d71fb61b3c1de8fd11f993fb61de803b0b793fae3238dfb0fc2039c1c4850704fe0ef401b8fce9fd33e2c36d86d71fb60d6c7c386cf0cda191c6fd8d0310aa1f8407385b30b6a202c1c487510a8e24e421c850702a61e34682827f00da07447bb4a0b9606282a7f3c6651fcb180c3234f3785b63cda7f1c5470e0a3f86730857c9fbf0af45fc4fdd91a610f27edc3b91fb303ac7c44fa19242214a7c4c1530e0a3c4c0c34f878d9e3e1c49489011f120ed41dc803306423e841da86cf125224041dc803306423f5e5d48fd59252164a7c4c6cf1f0e24a447e89011f123ed400580d91f1f0c841de4f878d9e1b5c36d8f8b07720ef47c48f871fa20e243a687e10c8e1924336803b1f1d3f4600580e70c8e19243368fcf8ede16f27d0c4391f121b3c1da83b905b63e2c494890111fa14142c5887f09ad3e2e36b86db02653e267c486cf0fb63e8436b86db02663e2c424864701ce3f367c383889f173e243ed8fa10dae1b6c09981530d9e3e2c7c683889f17340c33687051f163f3c26a4fa18d9e24a460b88fd1f6a002c06c80e71f9a0ef436c82db1f413e267e88fd50d9e1b5c36d8c0102660ef416b8f889fab3f4436b86db1fa704cc1dc4fd19252214a7e7c08918fd3f367da80e302360a0a7e3c3751f8d3f2e1da83f11f930b5c7e04fc7861a0dc41f48ba906a20b5c16d843d1f061d427e2c6190bcd3f0e22f876d05d93f062ad855f08793efe4a683529f7b234447e4fbb91aa09fa7dcc11b1f6f037c1dc4fb58fbe14241c44fb386ea0ee27d8cfb105b23ea40074fb1877a3ebe08d812d001d3eae1868faa9f5b0dc41d88ba9069d3eae5d483569f53046c7cb4c01825a30027d3c88714353e961f983f116c20b6c5fc83531a3b015c68e438b87161db41a84fa381aa0fc27d0c6490b7a19b27cfc0eb07713e765d4855f0b1538960e98bee9b6f0c345b087511b6e015c031835709061e5a6dbcde31b6e38941d883509f3721fc47f4f99823e3e5e1b983b89f2b04c460043218eda0c827c9c76d064200ec36386489f1f0bac22e827f0d923e3a6e7cdcf03d938961de83b905ae0b6416d837106ea0dcc21e800f0ea233a41ab8e6700ba38927c8cb7916c13e2e09983b90a0216227c4c2db1f123e2c42a8f910cd90c461888313001e0dec3a84f919f1a0e243f08f8f8b7a19227c6c0e305053e2e21d8db29f132ea47c3c50705053e160ea8ef09ccf0fcc7338df89f071e2c1ab805909213e0621a88cf142a2c6459a4f7f82a219927bec08b010e3dee357822e9ef31fdc4214f778d5e17fa7bac2d7099e0d527b9c78f06393dc604387b31edf062c7b6ce8110893dae2668875124a37827b4cf6317d53d9e1ba88309ecb1b646d84f638d7a23e27b0c2ef00d53d7e3fe876311e53d7661e871e9eb729445278580920b22a448288ee9eb302343db8211042622ac23c86a5036237427abc5bf0bf53d565cc83589ea7) (ReplayFast.packedGroup 6 0xb8c21e4ad5882a36da569c3ff1f8d2b4608b8eaa956724ac5b44a43880a3e7251eca43147928c65218a3092f7290c4bd49d79486275a4fbca4313ed267e521899e953b2acc54e4a79956629e2531cab314c529665598a5892f32acc4bc499d95662672567caf915e92b3657c8ae294ef2be453b4a6195f229824e9caf913a525c657c897093e72be44f949df95f2277a4a2cb191289287e58c8a1e886b2c6421a4ac59632338a561cb19162d2afe58c8b0c94bf2c6452f4a55963229524e8cb1913a1277658c89dc95332ccc54c4a1d96662872003cb33000d2abe5998b30952f2ccc5854a73966629ca4d6cb3313592636599898c94a32cbc54b49d9965e276223dca5108f511565288454938329444e046a7957e1a9a512cabf14492a1655f8a8495232afc54849bf957e26fa555cb0315552a8e5818aa280ab2c0c02a4aa7964e2a9a54fcb27153d28a65938a2892e72c9c4b9495d964e25724a1cb2712851f565a087d48ed32d043b4469996821a624b5cb4112d5034e5a080d2804f2d040134aa996962aa2552cb4b1549289e5a58a2692b32d2c4ac47d595d61f52556caef0fa92aae57687d495532ba43ea478995ba1e22553cad90f112a9656b87888ed32b3c3b44aa395a61da2550cad50ed12a7e56887688e932b343a44a99958a1d2254bcac30e911a9e55686a694672abc3534a2995561a9a513caa90d4d1a665508698944b2a9434c4a2395461a62510caa70d311a2e54f868a943f2a643454a1d952e1a2a27fca3309fd11ee514847a942b289c23d4973944a11ea22aca2308a925ae50e845492cf288422a495d943e115221aca150869034e4b980d280ab25ac02a495992ce0152013c959004d255e4ab80269287257401340079286001a7ebc4150872176c7eb41799a1a045c38b907882ef05e4006817697b7155c5ed4db7801a36da84cc7fd217d1e463a587909bbb12c46ee500f8ffe42627e8c0d91fa13f2e2028fca9f4b10247d2467b80e619ea660c3fd19813e0e21c900e86270c4c7c14e9f90563a7a755c4071d552f7e5ef816ca0fb41f483c4f2f87fa3cba883c9250b253e1e4918f86a20b14945f5510382063a725b4c66b16d126961fe89a4988f213c6234f6990e63da264cc15119310e2e784838a9f3b10ec7ce510188063ea2762c6e31d893b562038ed497fb151c5fe4d71829e35c2372c7050dc92fde2588bf697b3152c5ec4bf388922fca5cac4af17292d762028b5ca0f7104c83d506d882641b287fc3ff1d7540f61ff903ca1fb102c81e50fb926240f287cc923180543de208896092d30ffc4b450f58806340a325c6750c9543ce2048d0299b7248466d4c5789a2315a878c419182d2e162008b849d4f008475350ef8072073a876c5631b0543ae68681190e2d438e122827e897f12fc2b090e2a1d306ac13f50e781662f32872c171001d3cce08e8f32a1c707cc24850e18a160a0a86fc0ff0db642aa86ec1c704fd436e73c88aca1b334ac14181c70482003a86bc1c91a5543561788dd0a1a7218445450d185e20cfa708ce331c220842811c5152045433e15f8340a19b076c381829ea1970bb41a950c988fa0a0c695850308b210f2863c06d0305431626a8592928f001c4a38b3493df2ccc4f749cd9b7a22aa4dcc23304dd17e62df85f8935726dc38e8237046a2adc5608b4114a226e44e689ab218709cc14f82012165430604082c113c926de137829d19e226da85fc5991bae388c31b4a178aae1c7450b8ab5110a209c5a4cb4b169142f614090bb8d9623ea85cc1ad04e542de2e385ea9c0f18dc70385eca16b074413e50b38422084c0ec81d7035e06b408646138c66184c31b50b18b2e17b2857c889115542b65a5888316932d2448f4ebd9592049408c8be1167f1c5c0d34ac9835206940b38716957b1adc3a04a178e121b6c38e8ab715822ad455e8b4114a22d2c55f8b3f135628a45548b2b11e623c442e885f118e29bc6de874903b62b0c56486a7165e2be456f8a171d7a127c2aa8e33115611ec19685e10f7542ae667818a9e4b269c79250a99ab2168c6e649c382a2270a547c1510e0e427a507c6ab2041266658c8998861f20ac5608abb156a29445818b4b141e2a3c5a483d70cce0c3c48f50a7853a08cc13e50a58dd61cf2851cc7d1761428604d830d06ad427e36b909d8e3e426e63e8186a133217416187ad07561da44fe8b2715a1425e1b088c710422474796cf2d07a942562da85fa9ab31d242e98d591589424e2e983072123298c55989e0a11f1de43a487bb15862cbc56f508d85ea0bc469d508b8b8217ea844c6d70e45295e57c8a56a10f265472e50858bf60d4c76d85b505d9420e043818aa10323ac83fc89f12350c3e2e08883061d41e60d39079035141f604c80a51886003c08b81a4a0f70a1c83690798246310a83bc123001d2a7654e868aa0eb2184479507383ae2fa2838c6330c0e18146b6506f918a2472836c1a7034a045c428506b83b20842834c59310b215742c750679fe21622832c4190ac6162442c906386e20ee2830c1c704f9417e112905d8dd60a0275dc5931d76216282dc4190b26163c42c855b0a02053c7cf8186a0b313541ab50578d7e09f275ecebd0a3214ac21a505584862ea2829c7ad17a12f5e5eb80890ced37560438dd4a0a318cc31b86050c0e16642cd8d6c9fb7))))) (q (q (q (ReplayFast.packedGroup 6 0x29145248ba119e230bc861464b9056058438885570c9603ac094812b226e14848b6803f148e29145258f4119e23164614829d053e0f544c983d71c3e2c0448f82350d4a0d8423a89471b9e07b44cb8aaf000e2a64467859f0f560b345da8aa38ffe2a8a4a3d16d149230bc25891c9238a251c467464b935619d48e9864b1da6466c0d481a50e2e038406f91d50c89466e25881610e22155c292857b148a33c46a7919a8c9719d437a864b23af3fac8eacb0317f1474e41581610aae474c0d4806d17a61edc257917f148a292462c89e706820b041618ffea3a720ac0b087110aae12c42bf8a45149233c462c8c29185e0a7c1ea899307ae2c040eb81d906be474c8e290b3176602344f08306a3a712c42bf8a4519e20a7411986f519b209fc04181ab1bb9474671985e11465473e04a81a6a39345b45248eb3148e2e8429084b1239247363f687ff1d4a06c437082729d4b2a746de8ea51775472e4568e99115547268b68a49185e291c6128f410a4246cc8dc868b238f12c48e283b300ee38428e2c1ad0106084a8dcc35f01e60e9a8d9c85f0dc223ca4d5c6752366465c8d986751356046489b91b902d62cfc01f8129025603ac3848721156e2ae45d091bd2382305a8e1c8710b62296458851c18db614b48dfc26f04e608d45f451bd83b6170c4438a28a37346cc4d59137007e04a409586752372465a8ddc8fb1f9619028dcc82b02c2155c384872115822aec55a8ab9118236ac614829d053e199c332891f123a08dc11a86a50b8a1f3c44491590c1a29d44cc8945143e10d40f682cd0362218c255852712b946de33a9197182e285e2ab87090db614b450b871d0fda1ffc55b8ab5174230a4139826f035a06c411a91b5876636fc4138748a36726ac094812b0e1215247f0c5211fc146c63e183a6a35f15248d0c709234146b648e91a3118e25228d5c4ab235306bc10951a3923e24746df8889119206c48d18d96935719d44d581a4a34f171432f51a59a061b6c49051a38956084a8d0c6db187e301a4d5c9ab02821c2433a8721233e2f8433a83bd0076191435d864aa33f2b0455d8ab5118236ac8cdcc292335467626d8358a3330b641ac512d895a15fa4d5c675233226ac8cb50a78e9a1d2c41b8854994f0024005817a9357466433a8c170e1205043908ac111822aec6d58ab51852466c0b3918d17c22ae475989ab0a5a06a4653802b214d26ae38481410e422b044608abb1b562ad4614919b17c200440b3918d15723acc55b8c251356329e0b38141035245bc88587b7096619144558603122219924d5ce4d11821c2414e829f219a075c0ec8ca70db608dc89689ab1cf9329e0d48ca722dd466e41585570cce199448e829d0b8a171c30180cf0f9e1914306915914ea00444a287530b79466633a854902821c243908ac118de2304113823323322f842be852122ee09fc01c8dfaa3331c243908ac118de3bec8b691770505465e4978d02994f01b43db84b30426329c45651958aae1c2438e8ac111820a7c0ec81d7219a0a742968a17046e44b44d5ce79095606bc22a839d1355464e4058854a32324e4681518f895a32d28c6c7170351462e65091898da6391a8c3c2c10755432e76d90caa30b0d846b6518394c62c72017c02f22e946062d881ef133e296a8bfc5451cb545f601683bca2f708cc1595179896212bc5e98da2a2ef148c29086f8a2eb1aec322517380223ffa8b8c7c911e145be0d481a502ce21428b6c5211df545ae1608340a2d30d741b08d3aa2cf295c6cb51658ff2210a8b1c5950bd945860458f6ea2bf054407581331d4225fc6788c591a9e0a741ea8f7f019e08dc3e9836d0c1a457653c89f4a2b7156c2735159876629ec30645d1928a17445625157811245228aac7b31a4d454e6fc915195a60fc28a7c6c10e794536030805f0921452e3078bcca2931ec42f6510b80ae442a8a3c3f11b061e3c41851458f6202247b74fcb90e616f2571c30d1f960dc41f48ae2a287205c4088bbaa28321e43a8513f8daa1a2a89ec7b122713e9e45688a5093e3e9a89dc009001a04d289cd1210e4144de0928119001d44d65018b06a2672a7458e8890a26324942c788fd0b2614145af512f874a0e8c0798515021944b638e8ac1118244ae14e829f046a08dc0ec810ca25301b40d4512787ae0cfc892c9e71411338e3fa82c319c5448e38f9121983a211288fc6930b6144763d3879b1291446e3f491199022210a88bc18b031203bc07d8149194144560fa9113a01610f2888cd2b05060724123843ca21f1b9c3a0510d98c21724528510b805e003a884c0a5001d42fe696883c9aef12cc74b8d769f9f053c7e3c8451f3b3a040c44eab969637ea39bc6a912621cda6dbce791cfe2a745968a19095614ac0d784549ad31fc442e8ce3907e2a7c57f4b6981f206b40c0904b04e52d2e1ac83570ede35a25a0c7b10f6a2cce26b83589663124c11844ff8a9e13fa597c931164f1ec442344ff846e146446484fe9633221c45542c9953a391c5dd82c919412c5e3738646961b16d46fd4b0b823e04c40074b0380763f3a57cc06106ad2bd62d985fa95df1b6c3918ab715762e846128c4b15db09cc47981af050b1a5c1424aeb99ba32aa574cd8306e22b8e5d4858895bb0b7c43b846295b31bbc3234ad7877a21645b681c71be50c5e18c8317001e) (ReplayFast.packedGroup 6 0x279c7598211187a03ac0948119226e14848d581b110a200fc3db88ab068222b458c8889110a0b0c0f78e5d132e2a5c54c87ed10e130f65248eb3148a31642a3867503f245e40d28ed3050e05046219053002220ac7ff464b8cea192c8cb867503f23d640b68c3d0256069261ec67503f2192c8758c3d025214848d28c3d226e00fc094852102320494075867503f23d640b6864b21d6336c18688510db63b6c1a983570e46159c15e82ed09262e6455b8ac1157637e41f8875309d22e847a08c6f1b56202c1ad91f304de09cc1d4857b0e0a06bc3f685431b2e252465085c5018e199a61ec67503f23d6461e51a5895a16045268c3b234a1c8a8f9c105217147c62bd8b8d042608448e28543035e06c450c8bb303be2a728f4c92f18093d668f4812b0cea07e47ac51ef86b20b6462151e98c9619d48cb867503f243ac8f491ed895a3bd28f4c5470cea192c0fc90eb19b6148c6b28a47148a29345d08c59187647a40758129226e468436d803f0e3a09cc1378701035a391c650885506be031c40583d4a3d319d40fc82868c9707e433a864b1b4647a40b68563034a0464095913700b601646fc83f11caa2e948f5c507070d47a633a81f91eb204ac33a81f921d6368c0368f590232214425987b7226e00fc09487050e422b0455d89ed1c9a345c1a0833f238a084410985ed1bfa0b0c17881b123013d666d190eb050e069405d814122161c1441586451bf6180c36786651aa21c62325c67503f243ac8bc864b025204ac89b8521007e479c2c08a49185e3acc7ac51e783f2046433a88511b4543ae8758da2a34306c436a82728c9719d40fc864b187b05b40d24c27987a1c82325c1f90cea45e477a41f98c9607e48f38549184e04a4502892d23422482613c64b03f2479c613892d1a31479e4978a04984f192c33a8c27236d4796464891a984f192c0fc8675184e02bc7bb81a300c621548e0c78d0bb1309e33a85490c96309c0d481a51932329c03680990162003c25680bd0afe29145248cf1185e47041134c278cea1524384864b03f2281442a89211016309c03680990162029400784ad017a15fc5228a4919e231646148c2f123a058411390cd132a2b0a613c80b0a921c240d18141184e3edc0bd806100c617fc2fd88b70b661bbc1ab8647095a1f642bf8751148a29343b98cf118b230a461d90cd132a247c38e86d32265309e2a487090a4615f45228cf118b230a411390cd053e264c1eb83d5123e07643c2835f142d2b0e6138212942f08f44488ac3135d07e633a81f9142e430a8f0c6f311f9285e3258675142e47748f051e3904a2c028f0c6750c96285c8db4a6198122f8250bc5490c96285c094812b226e14848b6803f148a29246788c591a9e30a4388816110560a7c14e891f16020f5c1ea89930d4a08d41b086670ba637346ac8a5d14ca218c003899f059a29847b0c47503d9298625881d9036225745094a178c9619d453086750c9607e450b8ed30a4a15242588f610af601b404c80a5148a29240078cf1185e02f43888161053a470611b90b29ec319d40d44f0381c2452a50bc6f50352069404c817b01ba0a0a0fcc64b0cea1c2450b8d031e0624a48f080eb0252049408c812b226e1b6c5f0852d007e026459f871d156e2ae45d0827304de47040d681af046e08d40ed8887176628645148465093e15544b985c103f23d828f0c6750c96285c8db51df91922472781c6750c96285c78191dd824a44dc5f08099034d472642a8ba5179946c66de87d123613c0e33a864b142e340c49c86ed1e0546de0d49195834a46460528be09e0719d45bb8ec6942f192c33a8f0301d604a408c812b226e00fc04c8a1723222cfc0a0805f1056305c38486db0e3a14b42ab87090db62adc5608ab5174230944b288c1185209cc14f891f03561a944448bef1b9e39f426a81b90ffe3ffa8c8ca171e0644dc01f8129025603ac8db4a178cea192c7819137013200fc094812b01d6285c8c891c6942f45b45268c3b148a30a462c8cf10aae1c240d38a170e3a050436a8227219a20ac70f8a9d046e0f5459c8361119d3c0e325867514c24724781882b02c219d460b85570e121b6c38e8ac112ca46548e6c3b906b60f528cac5570e121b6c38e8ac111820a7c0eb90cd156e2e848ca81052381472632586750352069404c817b01c22b62781c7090c9619d478151c7905605842ab870922da29146788c5918520a7c1ea83d71326387c48f86a5009e0d8423a88cf03da46f64cf8b3a9e0706a40d28099016205ec8bf80e1149a3c0c3234a61815e06a24d5c23d0ba629844d8464b8cea26ac8cd89ab0cea430c32589ab0cea47240758129024a04ac89b8be1239e3b4c38885210a9212c42bd8a49237a3acc5238ba1239a471a8e4c5490c9626ac33a91c90e222b242588ed30a4a15ec5228a49149a33c46178eb3237a47148ef829d053e47748ed51df828205740ab81a3194201b410981b11c8d476e14e829f046a08dc0eb81d9076642cc73c868b0402476a8eec235046e07648598e790bc622b28edc6e11449471e3888549096215ec5238a45149230946788c2f237a46cc34591c723b3055c8e9c2350539472633a86f522de3af40d481a50176442c6fd51bb8de646ea325c9ab0c9619d48cdc92d1a05192e4d586750c96430e4998d02928f26dc11b8235148e)) (q (ReplayFast.packedGroup 6 0x372457187b70116437c9178e12a4cf075415d5265925241a26e4cae3005e022c6e4525782664962922ccdd1fe1480e301864495c700bc7559203233e495c57191f911961c8c55d8dab1582393466e8ff1011249942498ba904220ee41de850703aa390472a88550dfa050440586650c064912932d19f1d56480c92b8ae324b1498e01788cb0e462b04930c82d24bf054c0c14ae3961603ac0178089246e3e2c3918ac1105a060c0a081530ac62b8c574525d83aa395292dc4d524822c2a92bd19f1d561354901925724b33374833525789aa047c58580a7248149569278588a4a72184928c8c9118e34ea927c4931752084c12181ab04f949363f68bbaa49713d411f52499e820eaa923c6d30d1549165818644a4871354799923f83e2026c8f352039d56467c017920301d648fc04484d51c262b0441681872466054c017524183e2479a91fd203246b37240175203a46a480c709802f247b3cec560523792522582901d235005e480c03f807301123aac8cf80ef20d20ecc494923724731c8c39086d30e021a2a91bceab233e00bc0449069125201fc03980ef07662ecc0bf84d500da2adc5608ab9184a259475992372472215291dcac514ea1c14415860d0cc948e6405899306ae0bbc1eb83d30aa60e4c1cb8a1910c2229448388eca46f1eac3cf885506ae1d2440582ef06c20f4a91aceab005e480c04484d5233e48ce2b18588a407480c918d013005d480e755919f005e43cc49490df1c262b04416818b240648be55d8d170bda16543778dfaa4331d8c88f520381f603bc3d5879f10aa202c382872118fe2adc55a814d184a30a400383b3147e1d243f688c7123a245c44e888911da145c2ac4eab805e3aac90c8b93240548a668b85ea972712bc04587b701d604cc0c590ab130631ec4f38d9f1d66292c55d83410bd622b42c0872108921d9434d8b92a4074864755802f01161edc90184af01161edc1de82bd068227ac4b19228a45b022c3db8a49149a367c914cc3b0bd6489e32c8720a4333aac0179219245203ac913522b94ae391a914c4af01161edc0c590ab1afa260c63d853f0a72279c6cf8abb068217ac2f68721057e1a6c3468a1aa44f022c3db922582a6480a90cceab005e4816257808b0f6e4814075818b243235f44c185210a36143c2a189e71b3e3ccc509833f007e276c5358308a40b12bc04587b7240a484c911cac11c25484e4f68c6f06820e642c04eab805e467c75580eb242604cc585803f2446232c39190ab158201fc637882d243e061c28e8511028a2ecc2a38a19093215fa911d0f3061a05c442a8b6112720b6c2ed83530ace488602c82b0a43f31bc41691ff030e05145d952178afa160439187210a7e14e425286d3242d484e909802f1fb23aaa90ec0eb031638b46be8c7b0a42124c2588abb1e6607c404d872115f22fbc37e82750565484e755919f21e6484c42a521b861a05c46fc5219831642ac716898318f614f42a18d9f14962aec2f685810e421a3425292178e02286a909c02f01d62d8449c87050bb61c842b38ac118de20b40c5818700da0224039807f0282051c73b8bb30a42146c2878f33143207c472a920b88ca4852755c02f24162154405919f1a06484c5b08ba512721c143a985db0e422b0455d8c6f105a345c7558c7f0316386c05f814d01fe03ec5d98ca10df22eec3238dfb0c061dac908839f072623fc4628aaaa42315f42c0853d0a8612946cb4eab80da0224039807f1cee14848bb8eab24220a0a90ac243087939de2be85810a7a150c24984a51b2e42841ac8ca105c239da909c02f2426404e3829012a42700bc42a920b1a0624e42ed919f00da02247f1852122ee191c6fd82830fb22d2c908c243098610f2907c2b90a060aca906c0ef1765482e42a802f1f22482640588cb0e462b044b2854707720d6c0a983d48fbb1f74903c8d511fd480e0c49203190148160c590ab2407260c3678d9f22c637ea900cd9713a60b4a821c14501de0d7c8218186a3ff15f42c084670a72129450c51fda2ea37ea8fdc00713b547e67c88854a363170c659519fa36200bc5d88ac1105a1c240a7818701d6467a8d8c02f23622ec455d8dab158220b4384885510162e944e18f7f02a201b4044808b0c06061c26a80eb169619128fbcbb115822304384814f1cd2155c036808901160a7c26a81d523cf1ac411751b1805e46c45d88ab518522aec68b8ac1105a31bc2a4870918e615fc72d8493088212c424c8f9510aa202c48f88a11b1a479c7cc90a1001d47d60a08186a3cf2ec4560882d1182053c7348f8d030e01fc06084ef021946c65d88ab518522b0463785490e1231cc2bf851b0a1e12646cb91b111422154405891ea3632b0455d882d1a2e363488b807f194246960a180ef030d31ce5d8854918e507e64ff8a4a805f19d40fc802f0c95465e36d91798e0a3d662908c3f1ac9369e48e91b1123d192e6d18099014a44dc62181a4805f07e433a864b005e24b466dc6e7205d00be33a864b005e430a08cc6f51bf500be33a81f921d600bc6d1806d22f204640b681a5025244dc8f38521007e1edc2c08a49185e279c7598211067e22ac58c8475110a30f60f78309152f277c4cd402f8cea07e46d1812b1b4e0694621910b005e37ea08cc5470cea07e48bc90eb0c96368c036857f1bba291c5248f41185e) (q (ReplayFast.packedGroup 6 0x126429d8d968c7b00bc6b0863d0112462e25885f10316062407780fb029a32843828721158231bc726857f0b020844238851b0a1e365a31ec02f1ac218f4905918b0be24934045807300fe1c143908ac118de49f40c380ff23ed4a1e0e38beea4fb00bc0a38ca123ee148490851f78df247da926c02f1ac2482c8c585f10c7a062c07f86f90e0a1c8456091f70f6e12bc90951f7a30243628c5d20b005e358431e8523249a022c039807f23ee03bc0bf83b31942296c8c58723156e2b0455d8c2518de345c2be8581094a12646cb84f711de23c442e88a30fda447c3a485c50bc9462e1d9918b248e1bfc3908abb1b564a1a8fbd27d0e4247dc391527d8a462adc5608f4118de20b42be8581030e129424c814719422ecc6cb89d509e60e9c1d087ff05a547de36d91810d9e1bfc92383b3017a47da926c52324fa03bc07d87050e4231fc55b8ac1157605346128c6f1a2e0ecc5d9857d0b02386c52d84a50932286427b8da511de23c442e924c9b4b1b4c8c58da4a523091415b528f8dfe1b4c8c592471c8e0ecc52b814d1b4a0fdc0c4527d8a4642ac0c58e2d0da626044c18c7b1e82367c5258abb1c36160439084a509321bfc9238a9d1ad613cc1d387ff2499482e0178d610c7a49f490f86f92026022c039807f0bb63e240778bb30e0a1c845608c6f23fe146c28782832416286290fc523252201cc03f928f0e462b04637921f241a47fa947c523251e03bc1d98bb3248e47fc37f8e60a51f148c0a98187243e31ec5608a4b0e421bfc947529182a631fc64081890dfe31ec525928ea4fb03fc290927ca51f148c3698a9d23fd4a264aa8308a50f199c33087cb22b14a160fe8bee9ac34a140178d6101fe49ea942c02f1ac203fc943928901124a143db818b0966260c61789e71b3e084c10891c506820cfc70d85ed0bd606c4161805308ea4a3618485b1251729644f05285a50e158c0178d6101fe4a24942892901121c143908ac1156a39344168c29030605340a3928b005e358407f928901122aec68b8dab250a24a431e85e70b2a214c405865f0c061bb4324528ba356196c2c58493175208448e284e91942365c4448471123d4a260178d6101fe499429686db17222adc5d0827303564a24036808b09aa3942944cd6124ca437c0175287805e358407f8153030e31ec55d8b91209a4992941c58904fa090c42c51f7801e071c695519f90c2467a8c5c5c30b8e462a6b0c02f1ac21c1c0a891f7249f022c63f51f7805e47dc04489c31ac147de8fb802f1ac2054438384d50e422b0446089c300da0d5c67485890a6e156c912c29f1f0a10f28fbc02f23ee358290ec08913853586017921d01164894382872115822aec4f68e4d1a2e3582912d2250ac600bc90e808b0f6e18f4571906910921c143908c7f15822aec0a0814d028e27b44168d1724de360c6fc818b1c360904121838705de03ec3df833b246b0ecc1618748a44b00bc90e808b0f6e054c0c4897f130631ec62c8c2f13ce367c7598abb1ac217ac2e19224a43b18f40179235243948ee26a8588a46b00bc31e923501f603bc0a9901300da022403984d506ae1c1441582ef0e422b0455d89651b560f4c1b0923aa46b3e2490ec7050e422b04726923309aa0224927463d805e03ac31e921d0a4248d4940c08b095e31da91ac02f01d618f490e8521246a01cc03f8e13156e2b047a08c6f105a16042be8187094a12640a38ca11766365c4ea84f307420e9c3b082d2a4fb054c0c38c7b14962aec921c5810afa1c8439184a5093214e437f8d6b227d487601780eb0c7a49ec799803f2486022425892812156062c90e898318f630bc55d821304221c8434884710dfe3742921c1f11f1205c48c0808b095e062c6be8c7b0a6e2aec15c86fd0e4146060b881f101363bcc755c567056118f6075802f1d5602247589283005e3aac04480eb0c7a1edc2599083130630bc4f38d9f238a084c1088341067e17ac2f681b100a237f41618475230118f693e8563005e2b8c0758eab25064a1449480890c7a1c143908ac1157239344168eb32356060c0a681470b1624042498ba910b64714274924311514a16044852d0db61c8c55b8ac115762e844168d17234247cc0c1814d028e0ecc52d8da50b861a2a941d27d005e3aac0448ae301d63ccc9408eb124fd4a060449083130630bc4f38d9f1ac149fe2b1921b10922d7293ec02f1d56413604490129ac31edc25985ed04260d047ed869500460afc6b04eab805e3aac826808b24fa437c4e19264a4fb3ccc4e192698ac607c4934504d81d600bc826927b97622b0493cc82d1d41490e444810ca09b13547558ae3005e490c8268563109249e406a80d91b0549e6053813524eb00cc1ac52258f6e054c932870510563a7c38c8995248e39e46b5919f895222b2755cfd9005d37261d08c1786c22522571c02f233e3aac57187b70116305c6e49275244a49de2b184b30f6e0ef41dc8589057a0dc422b8705087a1c842328ac115762ae44f68e4d1a2e3acc19e82110bd6386c58c8053187948960459224a4eb3aac5718c171b921edc8cf9065005e054c465808b0e0a20ac38c83bd15820ee415e89ed12ca0d6c1a083d5092649ce29b8588a4e305c42b181f1056149be3778282a4db07c4007526b8dde34aa934c1711caa090c917c8590b11305e7558c17005e) (ReplayFast.packedGroup 6 0xc5666592d51f321c14971802f25ca49041dc83bd06ea0dc418a8751062e4bcc63f52f7892a4bd62a1857ea5e71c140a6814725e6117493592ef8a4a4bba18ac70525ca0ee41b883bd1f320b9c172800f087a0c5463f92f3828205442b38df8a5d74b545b0884925d547c601792e319964b54382871f158220b47268c6f156e2e840758133023e2c2c1378183061a031c0a0815123e14bc6017808901164ba426d8b0b1705496e256925b18ed4bbe36d871f158231bc41692cb03164bb607c8bb2a5d7332c96a8705005e18f49738b0b25d24b928f8cf7506a2124c8f852e98112022c26d90a0a5cf0ef43b791fca5cb03ac7c58e58a5c718f466592d5125e40f2970c8c7122d4b7e1dc83e925b30ee42c5837116bd4b56017923125aa151c017863d25b2332c4658fa11016054c38290130e3e01b40448ac109b6259496ecf3f06ad4b6e1ad83b8a5b300bc66588cb02a61c1441592d50a8e3f8c38f8525158204cc96bc96523994b5631e892f0e0a00bc0a98ccb11961c7c6c48ac1011220b482d9068a5a73ccc86c52cb8b0215f42508495257314f450c52b381fe4ab62908c7699974ae4956863d0e0a00bc665808b0e422b04416818b01fe4aca956d2cb005e4ae4665808b25594b462be85810a8614f42508d6aa59f474c30652cd8b8a171c5dd82c306820cec2348308a59700bc31e8ccb257224bc04587050e422b04416818902a24122962c99703d946a625391a8a57300bc66592318116404a665c63d005e332c918806d0112136c1ab92b901fe14849628ce916fa136c38292c30db624847d08b6111322f9a961c71f156e2b045d08c6f04e6160422292c2a593054c963cccf030d4b1666592b9257b14847f152b98c7a332c017923101124af426d90a12572148c63992a99e664aa2961c57d0b02119c29e8c94a583159c0b78d82a57f34bc7bf52bda46201b431e802f0112136c1ab92bd12421be47d0878f106e1f5c47e52bd99964aee2918fe2a46300bc91880ff0c7d4ace7d089210df24ada913c53d244d4ab60178da525661d4c5b05231a4624ab495cc6f90c7a24847d092b797d62d82956d231199600bc9568b6125654ad6053800f038e08c2959c5230e0a1c8463f8da5156e2b040a0814d028e1ffc7a08c6f105a15f42c0818b0a6e119c29e80fb1b062ecc1ad8a1908860e8a956cccb005e1d4c6d2c5230e0a1c8463f8ab715822aec0a68147184a31bc4168dab1a2e15f42c0818b08ce14f407d893f17660ecc5298a191b4a111c47988ef0fda242c3a49159234d4aa637790d8a44f128c50c4ccb8c7a24bc5c9c4d70b252b76497885316c2135c521858b0ab60fb421e835108ba2b724bbc55707ad20a6665860c8c7b00bc31e897710521edc04584af1726489a414c829005e18f49548089255a00bc92080eb24f54abe9578272a5630ec41a952af8af60a7c2498bf0a55b3e647e89241061a05c47ba52ab86e6029a954c8290c7a00bc7098ac1105a4904953c0eb03154a96273843c9eeb029c1a98f7507624a8e2b383f0a44f489c4f5834125430af41de522792c6261c61d85eb244e062294fc99d03d94a760038bb3132e28640f688c9110e246a947c01f1a8d496e2c08a49149629346178c7b1876084c0c487210e46006c0a3928ea4830ee41de8fd106ea0dc416b82db15a93f467ca8f99001d20a64bb802f0c7a232c0a98d610e46022c039807f158231bc416818710523f547e880ed176632845f191fe9fa303ac7e84fd5893214fc2bf4fd18df20ee41de8fd11a563ed416d9206905300bc0a989770c7a232c3918ac1105a061c4608c6f1ac201fc0398fd51a8e20a406087071ae13f5629280ed176647fa414c02f02a625dc31e88cb0e462b0441681871ac201cc03f8d47018a02f40448ab91d662aec6d58c6f011601b47ca800f0e0a19943308829104617847ea849324813f562bf8581115a14fc29c851f10ba34ea4bbc02f12ee022c036863d1faa496c0758fab9f2a3e641dc800f06e23eaa93fc2d7069d496e017927b24b53f5601789770112022c93f84d51fa949fe017863d119625dc044808b00fe1c8c5608abb156a25944608dab1852496c383929d24fe08d47c6529d89aa00bc09991990b12221494a525b805e25dc044808b00da18f492d8cdd09aa419a64bcc9711f94a6e2af8e9b08be10f24bbc02f138625da88fd22b223d4a6666e92979f520ef460083b905b6003c1ba837115ab2b5421e4d479a8e044a94ac5371056247a949cf0b0ccd49fe0a887071056155c7bf8667123a171c4639158a33313540a883b90b120d6c29b882b053e247c1ec804f110e11e41838a97952e07b26bbd1fb061125de4bb863d1aee03ac1dc83bd233224a48245199857a4994017815323321edc259818924ef0d04931c9e7130546664948fd705b63fc42c58ba90a1221fc47c4d7792ee24a46bb9048a0cb275c52d4d778c7a498a575c4930b112b8e00780a7233125de31e8ae3005e18fc0758d610ac64194382872118fe2aec55c8141029a051c68b8eb324ee0ecc5628a5b12ee044c57587b70966414c6bb4aeb9f222baa93bc0eb002203e47d4927724fe003a832cd6101d641926b0c8cb193518f60178d610c7a1c1c93d89c30e4203bc07d807315823284637927da3ee146c2878d97249b1264905c5410afd47de2c0857d094a)))) (q (q (ReplayFast.packedGroup 6 0x4d260ea82b29547148c6ff8a4b18f629244f38a4518b212bc2a381531d3e0f5c1ea899505e60d7c983934900da2dac03e832d0c023ffc2ca885d15454d260c0834101f61eb47ff534780da2dac3005345844219c486153438d561d029a0cb6b221d37062ab871102a606044bf898319e2316461489e71d123a7c1eb899507aa247c352804f06be4c1c1a084a90966370299fc7131a714b9e11086711a054b966ff8a4b149a31ec61d8f5d24714ab692387229ebb49c47ae807100fa0eca938c0ef23fb051c0c34f5d8316062407780fb029a0eca60cc229183207f279bc1c909bd281636791771eb90c562908c2684430c543368a051a060884490802f10aa1c145b085b31e6e1c84560882d267e47f403692a69e6f0c5450282210cda21545b085b31016340c4908705005e24a4112806d016632442578f991e6e37ec8bb86f901fe31da79bc0eb255a0472112c5fb0e42170455d86ed1b561904301865e84430c543368a051a0600bc110822510aa1c145b085b324e23cdc8fe806d25c93cde2d9860111623cdc04392e525cd49c618a8a05044219b4112885516c216cc35792710c014cde6c1806107e508961108705005e0c543368a051a0624e442a880b16c21d4c2d982250e422adc5608abb156a2e84726882d1b5630a499f9341266e04cc97353378cda1c1499f86db266d4d0633691f9023e253299bc06d235619b42598213042206b40d88dbf08e247f40758b0b266e00fc0a38ca11b2e146427a826ea67f1ad43004225862a0894938cf990165089618a866d10aa2d842d9882f101600bc2fd8721044a49c42ec4221862a19b41108854a67b1c1429184ad184d4ce62568f5aa5df1c1463f52c38e0a148c07f86db25d61c7c961814d028e2b049778c6f00fa22de5d992ca84430c5450282210e0a00bc3368d03125e148c4058b610b66354499c91fd0cda340c497802f01d63ccc08e933b129a0c348e488b706ad4cee256808718ed4ce629180ff0db61c7c55b8ac1174231bc41682730b02081c0c54d518e0a1abc2fb86010b82017403680b3192202f49778f331bf6191436786030e3e354432f52ef8e0a4bbc0a692eaa667132c0e48462a65b14dc2c1829f240707541174221862a19b442a87050e420c545028b610b6619b4405932d0e0a00bc55d8dab044a08840a081710cca3ccc9014221862a19b45028d0312724cb45b085b3005e1c14405822504422b044169333210603ac8fe5333940a158c18a8b610b6619b48fe8315140a2d842d9866d1e66027c2fd80670561089655d8dab158220b40a88f7f0c0619140759336844308841128600a65b00bc18a866d140a340c49c88550db614b4382871f156e309497180ff174209bc55a8c29157636ac560882d0cda202c5b0882f0b664cdc0a08151265a47cc8d08dbf09ea4cca996c5630db603fc296871f156e2e8413782331caa07c499653378306199c99ac06d21154cce0a8814d028e38a2998c9b1047d4cbe6489208a65b1b6c07f871f158220b40c5806d241317642fd4ad99b7a229a502cad9005e281418a866d21e221547c480eb24114ca641581530e0a151c38f8d8915822aec4b28c6f105a36ac1eb83d5180e061c33380530186004c6a34ad9862a19b40178705140a232c38f8ad910aa1f6c560882d26514cae24988aaa65328141dc802f264f054c992c0eb030d2b6650283150cda2154681802f02a61c1446588370ee61e343c78ad91b1201b47bb85ff116e375256cc9391056054c382871f157636ac3328603264a04cc56c53258e0a20ac0a9871f157636ac3328667156a30a4560882d19361c1403685ff0d6a011c4158153264201f40c380ed07664b84991ca650ba54b862e7888725c24562990cc9120b14c7e4f68ac0a63b3934510531b89520cbc6cb83a106be328298cc557123d4c5e4a4931503ce365a98ac94914de365c444891aa6133164984531386820cfc1618e90a62325941d08325079d4c3e4e58b52a61b218469d530b995e262c0e1530998520f5448e835b118a1f8a983c2c1057e0432982c2c117654b8e42e87ff11e5348607f86db074e0eac13988f306c211443b286971a4128169718315140a24bc95d8920a607090414152e3805e0c543368d0310aa202c97189290a8e1c140a98ef91f1203ac07f86f918fe191c03686030fb2199441b8a930f1a1e3c6378e5b21094c0689f8722a5ff0f5c833ca0b139108963778245050207241129066844302cc08e824104fa07241109066a5fb087c10d8600a5f731646148fff036636fa97cc6d30e394bc63d08a6ea1ab12cc61789e71d66084c10890d507663284345899b10be07bc44488a8a1ab0b040d990d5066d4b8e18a866d10aa00bc0a9870525c64bae07f86db21394b8e0a9870510161c845608abb105a36ac0c3866501d6180c56c52d5a34247cc5d6525b835a082a8f8c5390af918f626b858a862b18f418a8fa125aa18f418a892119973da45b04315862a214c31e8ccb25aa2d84978870525c600bc7cc91f125ca0ee41de837107d60fa417382e5087a003c232803f25d612b492d8c7f0e42147c289814715822864726882d1766084c00d818aa5d707d44e182b0a3e318f466592d516c24bc4971924105b604cc7c5852523e10c569758314a5e7159c655431599964b54017863d062a022c974d2e91fa1) (ReplayFast.packedGroup 6 0x36c110867102ee201c37a8dfb005e35ba4c4c08b131135be42a8fef16c100be110882b005e24cc0bb8671100e1bd432386031eea1c442a4892d1ade12c495f857ea12342442e94d6f805e036c1108933125a3dd42a48177100e19c437a8dfb0c8e20ac42a91c91ade20dc3c691d724831aac64885fea393054472d8a4518b24732403c02f01b60884499892d124e3dd45b481770ce22154920802f01b60884499892d124e3dd45b48b610ea6202c29287110a9212bc72d8d8b148e291442f86e1184a30a447788f323c6231c563880696d314940a887110a9220ac6038a4519e231646148e8b053a0f541eb8e1f123e013c23a8237046a231c443836d13e226645628a1f03da01ec3708b68a35b32bc17b893e82ef00bc11089331eea249c49680db0ce203ac099811f161647240bb91ad10a94d763988229045e11640e951ad8a4a4a040a887110a92202c5b08753268a12c48d6857b1b161a344a35345814e0c3416d8352a5cf3c5c52551c9805e3dd40a882210e2205dc499892701b604cc29280eb0a9224b4338885510162d843a985b323921aac258857b1b161b844a34177844224cc49380db0266149458580eb005e3dd42a4814f0afa29145258cf118b2353c6148c7b030201b4415871102ee3a2c1eb83d5053a387c0ea82ef046e08d4463806b06da17044fa866914f218327bac221125a3dd4973934526c2036c09982210ce237ec9ae86b7268d4d869a292e71eea0884493892d1266036c338802f0a4a4d846fd859526ba490408cc0890f6e04629b0c2211266249c292892d1eea12c401780eb26c24d9e0448c76a6cb051c08651ad81121494258857b148a29245258c29185e367c63d8e1b0bce060c32c91ac9e133c2443e5361a68a036c58581711eea08844968933005e4d840368087061a0d5c76d92b107e211f427053639492279c19f51c981b62c2c08f82210ce2472402e85f6a6c34b9c1108671268e4d1406d8b0b02e20884499892d0ce232249aec2210ce216cc7635345844224cc4968f75096200bc06d85470afe291462c934502664d729afc1d121c54d1606d8221268a24cc017892d1eea12c42a3857f148a31649aec15326b320ac8e65345a68a0884389534581b62c2c01f80eb044224cc4938525005e24b47ba84b10a8e15fc5258c7b14923acc5228c59148e2e8497386710e72054c41583d703020f54177806d16d601ec76d835709c2119423e84811c8208cc13481af23aa276c18388850ef622aa8eac00706ce284a7f5c8c70f8e23c27bac2210ce23fac37390dd0442036c37386711eea37ec9a58b0307793dd6110871301b62c2c0f88feb02e2047c075802f044224cc49385250dce19c439c82b90a6e21541f68f7516d638b27f5c22101b619c48ea86f502664d2c7f583b8a3ab08844998547005e249c06d8671180e29145258c5918f64b9c0a9882b07aa0d6c9a2818701d647546fd5345844219c49a552e784421b9a86ed3470dea4b9c122816f02e2003c79990dca5cf1bd43958245056608640f88f3304fd458e3388cda9cef3d045034e2f98de15e2647c641006a16f206dc0db25cd2f463d58bd081b7088433880db10a92d2e0a885490b73323c0c34119896238bc2c040db81b600bc9a28221124e148c49691630ce2202c9ac806d011201cc03f935d174a2d8473b8a451496353c63d935f01d603fc08c817f0dea2d2c3b785b90c8e133c26183530c0610f41868665001e1bf43888d9aa6bf061c0a081510dce4d7c5a584cf268e159c395821f05714d7e32086c90d824d1c15982b7043e0fb41ab535d9016151c0a98ef91aca29145258c5918f60f5c0c382ef02320d4c01d90caa6b3202c06d802f268a08844938523125a458c338935901d603fc07780fb02321bd42ca86470c064d445b0875326ba06244bf8c7b1a9e292c33192110b8e32829aec523029a0ecc6509211148e29145248c251852367c70d85ed0bce1d2432c87ed118e23b444e8916a6b30884338802f1c4231dc7168ba516c2124c5b185370a924284373935b02de4d629adc00f014e0b841ac53598c22191c32080d71696395410e9346a6af0d843f688c70fa94d5625284991142494448c535386a60d6423f831ea2c7088433891631da54d460a98c851ac9458e97380db044224b43db802f268a022c25785231bfe29246cf867118ee458c08c534f860e255453d534d918e23c29a5c6ab268d4d265628c9f08694d1e3898738a65f1aac10986c921d14216355872b042209149a44aa3918e247206dc02f268a088433888551a0624b44938523154642145b0882f0b6604649978581149631ec06d806d0bf6180435587310bb237ec320913b061a1b2476d900c81b7036c0c0532f89262d8c850932e81b705040a88c890c0225343738dfb01b61902644c6ab0e561cc425886410b021b2452482b3185e3222842c80b0a8e35940a98ef9148a292c62c8d4f185231ec1eb83d505de0d7c9a3818100da421476d83530f1a0bb400485d8a68f0bbc77c8153101603ac07f80fb02321bd432386030fb220dc3b9878d210a17cc372891f0cd2222402991fba3f60c1a551d345044219c468189270a4624b442a880b005e12bc6ff8a49149630bc63d8aa316c220bc2d98119268e4d2a08cc0eb01fe04629a5c1810282054437386410e261b2481086ab0422)) (q (ReplayFast.packedGroup 6 0x1d044bf89830d5630bc25992fb042502d64058b0b1e6614b405a8e1d241303ac017928126f2102270ec0eb005e107c206808b0f6e054c0c2898112fe260c7a08c5913ce1fb474f89951c3a33b42e290870ffe25246cb9163857e12a41a04e1d844a0ba43889162941f0894174933f0e224e7205acf331616202c112867105d203ac0178d390dfa4e7470e8409105e2d842d98a0f016a482270ec52d02a6151c2128d65212e291c5228a4b1742309462c8c2918f60f5c48f8b01256e060444488870ffe011418391b31c394e7629682250ce20ba4075802f083e103499f934102a6155c6e08181212e1e843d6898112fe1d247a08cf118b230a47448e9f132a0f541eb90871ffe36fc48f86a51cf235ac1c8832b037225aa95bcdbf123a247c58086e1119222243a48273037635aa8cbc14b1b4b05146504225805e089420784230252106c2908d65148a30a46d282e90e0a387c37693909fb30bd48994da5805e089420d84230252465c207495d918a0c5636788fc844b00bc7ec80eb05d208944ae83150df235449c284089aa34adc9cc495d81d63f641128d51005e10342018523062a3ccc20482e92732257499d85370a9207c40b882b09aa300bc20684030a461024405884d16c21d4c99d8d51011636926a8c5b31aa14e6e42d88ac844b0c549cd802f1fb2102479982e901d6089468093850cd90896017840d08061024405884d16c24814382918b0b660274112539b805e3f64206840325ca10229ccc66d1a010c5618a802f1fb2100c206852108120ba4075870526764e549cbc08b1fdd4e5633686af1a0220bc5b085b320410c560178fd908061034204870506294e4e7e58900a723231447e538f90e61dc29c6c5211ac94e2e14f81d722554e260a9882b0e0a3a7c4ca86670e3635ac2e1913ea307174c8c18890a70f3fb448050d1893a4342647c2e91a023be464750ada15a31929bfc09d1eed4bae36d871aa1df2d244bf5085a03a017c15b500f810e18fa7bdc4d903e202747bd4c898e0a4baa425cc7b15762e4232cc0d502e918ee75988aa8bdf3d043f642e981d600bc32c840d0812100c207937f125a249c291928105d1139637a934689bf277c18442e9805e1964206840326fe249c2918409125a12bc2078839109603ac6ff8a47148a29245258f4119e230a47598c7b05d21bd4799811d007e13940a887110a923a2c6f7904723c607540368b6b045218045e68739045e07242ca863b0f7e137c80789490d8611944cd87e303da0d6c44383a71152235c48d44e5805e212c41c8659081a1024201840f26fe24b449382e91e661bd42918dff149230bc25781712696021c842934685d3148c6ff8a45185233c407582e902a21c442a48e8b1bde0a748f1804300da2dac03e82350c022ecc2ca900f1776118e463881f12390ba62918dff149631ec07582e90282411c373934a85d344ec2918dff149230bc25786e72696021c05a82e90bfe17ec39585b5042204d40ea80d705650ba689d85230dce4d2c05a808709ca17bc17440b5805202d2174d13b1812180409a85b321de036406b871310f60ba4231856707f60aec3ca848b063917be2f78c88a6ff00bc32c840f081203ac9bf9385811618fa9bfc02f0cb2103c2068403081203ac9bf89210e0a12bc50283151e66462c9c0938382a215240c38c351cb54e060b881f11e430ac47908566a317021c8c54315895e0c529bfc02f0cb2103c2068403081220e4075852326764b9496186af1e6602747bb806300ce2d2c9bec229056207242b352e58a464b926f7c5231bde37fa9bdc14317594db642f88aca1ab159c72a4659805e03ac32c812b083204cc0a990d5124e4b562a391b58a4a16e286ac6591fb204aa4aec08b1c591966017883901d64b54499892d124e151c291882b26f610840cb8129024a44dc257803f0af2291c5228a491e8231643f68659132a0f5c1ea899305ea0d7c98390870ffe3ffc4a48d9710c206dc4ae465981d6148c2a384af0af2291c7a087ed1492279c522803f1056056432c87b726da0b041618bb31d222eec2e2937c939b22b442f89cc8cb305640b080eb0a46151c2578579148e3d043f68a4518522e84524803f10564d7432c91e31c3e247c4448e5d0ffe23748da82728cb305640b08eb310561c2c32c905321aa02045d98e9117761e849bec88515494d760f8935d26954dee29180eb26f3151c0a985b8a6ef170c4438667123e4dd65488b52a6e7054c41585470afa29145258c59185231ec1eb83d523c6247c0c0835f111201ec8fd537180fe009a110c22114314d860a99360939b2f444e651b5836206b48da52d5805e03ac7ec8423031a108409491370a424dac49085470e0a20ac6b284af148e29145248a4d17423d0462c8c2913ce30ec48e891f23c622244438e5d0f864b544c991790daa4dbe54e8b39119d4b56382882b123a247c4448e5d0f86221c01f815925aa1b546d382c90f5a4db61d083c306714dae36d93698a8e364a96ac16102b21c741378233007e1bf437f82b325aa07c29b0c523030e30d46b253578f5a0b0c3b449579852255a988c07f19414afe3808e46a3af273c16947ed86c21fb41d351c990424d5a7f7d0030e413dd642f86989adf0b0c1d54807811642aa110c35f176505de5019310805f0884338802f1a05036e2928e20805f) (q (ReplayFast.packedGroup 6 0x19d4382840d0806102430784af140a37ec2d98b611a0117560178675081e103420184090a461754644c08b1911372607d8bb299131c143908c7f1fde2b040a6814701f631bc45b47d98486131a2eac7d9005e19d4207840d0806102405a866d2766191c2ea8dfa8fb300bc33a840d0812103c97284028ceb48b46e4802f1912108433a841b0846183c05a92f90fb247b432386031bf64f0c41587050a4235945228d4f1852199470f8141118a068447d80a11f951f6691680b5191219d497c86471b9200bc21185470e0a183c9cc87d9106e1e349c48c47265215fa9c4c0af1eed4ca65228c292722387a97cd22d0dd94aee0af82f307ad48b60178c892576108a6e4c02f1912108420d84230c1e37228b9c1a11bf616d46214dc99b92151c3828e5b148a30a470f88c511fa1bb46e4c4af0a8e20ac38285230af229145248a4d18523acc61d8e1f123e231c74c8dc911593fb60a08ffe9b9312bc3d692f91b15322641587050c1e00bc0a98c891b92151c7f68fe32026022c20a93bd11fa231470f8b5512ca20b41ea8393030d3fb664480b50cda3fb437686469fdb054c415870527753726017841f274e022c20c922d1912054c41587050c1e02d40c4897f130631646a78d9f0cca180c99486490b2a4e242f687af1b9224047f68fcb0aae45ca9c4c82b02a61c14045818912fe353c33286030c924e249e1c9011a56071c7e553898b2a372607f870502a620ac045818912fe353c33385c50b8631ec55d89831b3e31644c08f410e3617b49c486d50f5e0afc2938dc91c8d4e9e017841f245a054c41587050c1e02d433693992652191c30187d90cca20dc549878d105a062403680871eed4ca664486eca49f06bc50d522d82a61c140179329249e3e249d38fe3245a3bd463f80c50882105424c807f00e62ecc9e0c50f1431493e99481530e0a00bc927841ea65332240a98705016a00bc33693290a8e4e9c30186470d9e4ef438f8415158231bc72d53298cda32240a9882b0e0a183c05a802f0832107c9948087277a37ec32385b30c061994549882d030e03fc86b887f12014ef636786f90e3e03fc84d53298cda054c4158705016a4ef2644c02f19124ca47f190130a46022c20a4c89805e107c9188c88a77b06246c4897f0d9e353c7f34c89805e054c20c8c8910561c1405a866d0dde4ef29dfc8811bc14ca6336815310561c1405a9329277b191c9ddc6030cca4ee66a78ab50e414ede121850ca75f090c1415329805e02d433693290832054c64486ee9ae735cc21e538580e6052c0c4522d8a8e48b29bfc2c30681442604c9108a67b140c2b44483890622627f2ca791775183e05a802f10723f944978921275e1024201840f0a461c149d98dfb0c8e17549c2808b01de03ec977814d1766398496545d58b6a16cc308800f0baa183c3a845d58baa4cf49bf53b581f635b29d9c705140a12b496186eea763131c7fd53af9fca2484497802f107202d499492bba576106a914d22915754ca641587050a8e054c99486cf0c8e180c3328a931b5631bc5a8857d11c2387a994c70526521c7c2918ac1275731bc6b252fb8f460d02902c1d50451462e0e382289fcb00bc41c80b525f63f942048403081e48142578705231628146fd86470b6a18440078721158231bc72d85810a9214849c04fe5a5f600bc7f28421095e3bd27f2d2fb0a8e00bc41c80b5274e4eac7f2522d931248b472d53ad8a4203fc2dc53ab805e1b3c3918ac118de15f472d917708294ea662181f105654e9e41587050a8e3e240a986651526259463783d50afa396c1c98414a74b302462152fb805e02d441c92fb0c8e103421189290832054c64486c905054e8e4428948a5f74bec37753579192286a3ffc85d0ffe4d5a8efc54d23bd4e861a0833f05e64c1a97dc02f081a108c494841902a632228ddc2370a960a72174c5c519d908964428889061102d6112867105d202d46804c8f918e23b205ad2fb016a089433882e9191e1bcc8a7873d0c8200d436191ba991f202c05a82250ce20ba4075802f19b61c4464784230836103c2108129226e148c2a48e3d02c200fc84b8a47148a3d046788c5918520a7c14e8993132a0f5c48f8235260e0bd435283ab11221ffc9cfc9491635323e17482250ce2336c405802f0e22323c20184190a8e457a647c2e9044a19c466d80eb191e4dce2918b4a991f4bec01782250ce20ba42069373229e323a97dc0b525f54e7611a9158a6e7089437352fb844a1aa433882e9221d482603f8bb2a27712c463b504790ba23b205ac2e9044a19c405a8f158de6387639e8dc18d8623f205ac2250ce20ba4680822505d203ac017880b016a108c20d840f084204a42908547095e15e45238a491e823acc3f68a0f1a721edc4e64a0f8a42151c2578579148e3d043f68a4518522e8437e891f1602222472e87ff256d02d605a8a0f1b824824291852502653706017880b044a19c417480eb0832107c206913b01161edc0a986f5030a1cf44c186fd1b3e34f42f686031e29283e05a880b044a0ba40178d39141e3704201813316d21c4a6e0c2250ce20ba44058a0f1a721bf401f80eb2276148c37a87410d5612c438986c10b0205443208a4b0b6631ec5b0904726e5283e11282e91a721bf433880eb005e106420f840d267e4d0450781530aae370437a81810f5a) (ReplayFast.packedGroup 6 0x14740a3814d00fa043235ac40310a917de01981368b6f00bc36781030e0a1c7c80f8ab715822e84637882d030e49c40a686f10a4248441398015194101762fc802f0d9e103449486fb10f61ad43918ab715822f0c416805d081a3ea40178855105e2d8481085b70ede003c55883b50d721afc56983eb07d2021c15b8151030501760178803020618dc2ca85f710aa180402e91c090f700bc49486fb0bf221ec20687051f5202cc3678855101620bc5b08fed02a21c7c55d8dab0cce17042fd876f076a0dc41f4922e9fdb158c7f68ff490f724a42fc887a9fdb1ae47f6487b805e040c401840d10aa202c54787050206158c43d4ff58ac609e481093d50b6e3be60b790e490f71b3c38c86b90d7e4cd40a082b68bf31b3c2fc89390a8e21ec382815310561c7c6c48ac100da259463783d71cb615fc17784151fe92b5e2588cbc90f71b3c8bc86f08bf300bc36789290df621ec41581530e0a4f6420c88551df217e435a8721157636ac9eb866690f720ac0a987050aae1c7c5608abb156a23046d58c291d120a747bf866723be247c35180510c0e22144d545f98df621ec13c93d30b06135456b93d51f5e04b468e80630bf121ee41581530e0a1b3c38c887b0d722b0455d8ab512ca36ac614866723be4f7410f858320394f7641585890a6e3fc448f843f0392253c4428889110e286495d8a630ba54f66382802f0d9e054c41593d912514f6e06a8659001204e29ecc80302064cd438c53d78b823f329eac6b9056d4cd655b8ac115762f0c4168dab0c6e0614333859526694f4e2c48ff1039209f408d822aa7a327a4594527780fa0b0493b8184a79b01c45d953c98e323ad48295361a6c228629e3d0d127414f1642f8a9ca6c329642d75283864a0f4a8e4c219229f3ebc13e50b986c21d227f6d01d043e1622507c49d05e222244b9427984f209dc121928310b20a9468a49cd9a9e1992338c4ad068117563608646805f4f142ea802f125a4f1a212c76511e502d607c90b8805f00bc2ea8671229d00be01784250842283c3db8423095e103c20d85d50ce202d449385470a4615e45238a491d664f14323860323922732507c5d50ce202d450793c51fda4d7e39e91db8d8a0a0a7f6c02f084a108c2ea8671141e4f1420d8521084212bc20780b50c8e180c99f85450aee29146a7802f084a103c0b0882b1e071c443324cfb81e608d41374a0f805e10942118421095e103c20d85d50ce202d449385470a4615e45238a4518b2353c6148a0f0dea191c6fd860326be16548e487ff1056326438892bb123e478c33488871ab1283e01784250846103c2ea8547084212bc20d89270a4615e45228c59148e19c405a93c51bf61654781882b0ffe283c03680811fda06fa507c02f084a103c2ea80b50ce24f146fd882b1e06249c2118547084212bc20d85230af216545248c2f148a33c452693610e721bf45078713020a326467d91daa6c300bc212840f0baa02d433893c51bf620ac78184230a8e1084257841b124e148c2bc8a491d6630bc5228c590be6084c82981bf035a3fb2781c5d50ce202d432380af0d563c0c0df44258baa19c4212914fa78a453a8d1c4b10a8a054c41587110afe29146788c5918523a2c14e899307ae0f548f181d703b20d7c86ec307047a33e44f050918dfa1cf2212d3c52792175433880b5005e249c3238dfb0c061654212909108121054291882b0a8e054c9a88d650b7201fc0398a47148a292407783b3239231646a783d50cca198c1c783970d3617142f0868b0e92217c54f5091a12210942ea8671016a4f140178dfb0b2a249c9e491a30806148c08c90dd02a215244c451a382a6151c4c45091884a175449393c9005e14949b084af279910962ea8671016a4f1401786470c0637ec49393c9084a468c204841502a6151c415852326be3bec3888a4519e231646a78c291d160f5c33491e3123e013c23a83070d4242429afc5b526961c4c9af8439086e15a41228611279f390415b92b980be003a8d1c4250baa19c405a93c5005e191c30189272792468c20192b90e2205442a485231bfe2914678932f853a08cc14152b98a4612bc9a59347010e37fc618932ea347054c2a3882b1aa245fc3888a4519e231646a78c291ae24aec1ea8669123e477c8f180cd1bdf1a844d544258baa249c9e4802f26c2175449393c90ce202d49e2802f0c8e109420180ff23464d2c35581511bde01b4308914aa34703fc292933a96d32ecc2a192b8884b14946ff8a4b18f629247598c2f148a30a462c84af02a6151c4158425274e4aec9a58087030203b407c8ca11336414c10891a30d3e07ba212c42516d14f360458ce12566100a9b0c409082a03fc9b053cb83de26744ea53c9a78a175449993c78ce2453e05a914f0c8d4f162ea86e6a7870cfc1a082f505862eea9ddc69708a635529d9c02319454e9e29f82f107ad4e6628d8d96a72b1be46a85329a75e435c21e52f983e23902972c0af0d5e1802916cc43015e0682613c4b1184d400e12080b3045132260438c808ceb0ecc95645d5805e19d420684090806103c2ea808b1912143c28d8d009aa309141414d018e0a1c8463f8fef158205340a380fb18de3284336d2f71b2d183e36786f90e3e03fc80145d5805e19d438285d5081a100c204860f0cda4e546a884ad140919b605a866d005e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4edc18c80ff0e263e1c5b853b78b1a4edc5af53df8e261cea9ecc80d0fd221026e1c475009e370a698c21114d611d40278d30a44313642c643fb924a158c9ef88d307f53e1e63d8abb2441393e128850c8c1f094415b43fb87f2102c20289250ac6163426c808727b20c647c3870507f62d947f743fb924a158c2c684d907f2102c202808708760c642838e4f16e20fec4c38b050c1d3e1e49285630b1a3e1c38993e18dd21cea9ecd3e104a24f629f0c9250ac64f7e5af858ca7b30fe41ee8563266b234c28652218e0a0c5618a871ea3d721cc47c460f9016210c3fd88fd0e0a183a4becac512f930865d988191a4e210c3d28bbd8f322ef241ac4b323d517e6037807b17650fe618c83870ac6162424983f90bf220d461082b903aa120472791eb10b207c428383f11ee643b28f5c0870316084477fcc2f1305393e07580ff0206090c37c843d08b234aa610c6c51069253e0d58e4e906b158c2fc82b707f2163c49290210dfa1e3e8cc91548bf3158c2c7892507f21ecc18c8387204205040b8816f0e0a455440c800f1cbe2c144a78c3b0bf2090c0e38eff050117e607f8e8487f3158c2c48319070e40845d483f902821c143908ac1105a061c07f824316c90fe62b1858f124a40842c484d5070e12f45d483190bf21e3c15b8dbb1bca1bf41fc800900b20fc4390880b0a122aec625884306a6432c3fd876d0dda23fa3c7c4d5097a2ea42b1878e8bf32ea42b18e550572141c12682430dfa0fc487680ff0e420c344058ac11576003c89c882d189600443d287990316061c42180410fd21d2493883b2870f158c18c816d0b120e1c15884bd09aa2ea40b685630bf21e3e28383f1061a07ea2fcc16d056e36ec6f283f9001201641f887db10621d2c86543878ac6163c492858902da408418c878f0bf237e43ed8b6d1caa120441a8387245e00346dd48358902158c0b68df90fb610e41be84e3167e1c5c0f8821f033e003c4188125006a1e3433f85fc8bf31e3c2b1858f124a1ecc18c858902da408423f85f9063a1d3c5b68dbb1caa1c1442c821b06fa067c0078121024a20d436c8c2096db038c8f5478f8ac616240b683f121da11fc3c7831d0bf3019415843198ac60ffc99a85f906320fc4876878f0b1211fc18e8009228e1d345b683b49d7f279c15e8336863317e499a83ff0ac60dc41b9922f1d7e0c642c783ff11ea1ecc49592211bf20bbc18b93dd01d60ef2910c80b22fb1c1489c43199d7e1d2c3b9856307fe0dc447a85f9245e12cc3d98373266a16242c7892b063237e4405878d0e0a45f40078b6d007e0ef4075812b024e1b643908ac115762ae453f92211c9a36ac6258eb300d6069c41e8b1903aa19fc3f98d5904221d24333865f0102032c1d9517d824645f40cf431986320c5c007812307793d9e0fd82b89d7f158c1ff8371245e17e499a8f671bf24f6418e80651d7d4f762598087067e498c0c553d987fe158c23f85889ae7021c85545f9a66a0ffc2b185f91ae60dcc0078ad3243535ce2fc83ff0ac60fc48768ce916fa0c3400793d70ea21f5c4d28d72a7af0b6c1da45f987fe0b641da856305b24f4c01493d919d24f5c018837106ea0f9421e875110f217e29ecc3ff1f5a0fc29e9c3ff07794cd60b8816f001e4cd49e953d796fa0ffc1a953d580da0d4a9e9c2d907fe0ef41da802907c63eb2764c7b11d914cd61ff85630b1e2494495932d8f66484669391c18e0a46667298b04929f23d44a78b07105a48bc8bcc08703114086495858e929f1ecc42248f596be24942c545f9a5e62ea44a742798a92396a02ec5f900ba00bc367840d12521bec13c80890e462adc5608abb178639344168dab1a2e1c1435c8e1b204245e40a888f5030603ac8fc51798e0a02242b18589092608440ea82b10c2e050447a8ba8a043200c0818183029a414213cc05d005e24a435886fb0bf2103436787050e322b0455d882d1b56345c8bc8fa90d7209e40a8902111eb1edc045887b0bd6386c0c1859b0b32165c2e38db501e22ecc40f8bba84f3158c47a82790d6945e636787050e322ae47598abb1b562b044168ab71786200c08186370c6616642cb86051b7a4394919815103063834039882520a1439624984d50f6e22aa810c4d523f209ec11545f980ba00bc36785f91272151c3918ac118de20b42bf8fd50afa12943788da5a70a04042888da503153b8e9c28103202a143c6d2c18700fe36946cb45f980ba00bc36785f901121c8c5608abb105a36ac68b870502a620ac33286671c36060c30286070c3a171c07e8dc71ad917e601789290df617e420c805d0d621b3c382815310561c645608abb156a25944608dab1a2e30a433286670c0e170c2e285c717ca21ec26a858911ea4cb48cc809b1f5d23d613c93d290f71edc04585ec8d6b390497c8217229d17e6494805d005e1b3c40181030e0a054c4158719156e2b0455d8bc3105a36ac31b81850bbe199a2dbc7011539017601786cf0bf2017449c88f50b6e1c8c5608c6f105a3b8c20186b516c21bc4080887b05b60ed41de877106e600d409b4ee3805e1c8c560882d02063b8c56b90ab0a1e146c2a1806f00f628649388bb28b6f017449c85f90d9e16dc3788403005e040435a8b610e0a1c7c5608c6f105a21ec6488ff585b60ed47f6c3e506a521ee2578e5b0b02061c0c585430a7a) (ReplayFast.packedGroup 6 0x20744228afd160e2e844b2826f01860f4a76fc4930a2215d450c8bb3017a50c40f8800f024633bc0cf81410e46207476f543197de06ac3918ab715822e844b2826b01d602fc06183cf19dd50b647e88b111fd364e0f882a3001e048c0cf49f9851e1284257849506520cbc0458079010a0234036802f285a27e46c9823328621c8c55b8ac117422f0c637857d0a2228640888bb301ea181ca1b826aa86308cc3918575005e2adc5608ba118de09bc07a88b69b2701b4046808500f2022c1978329092a12bc250828f13f250b40178d930a6e15d4a18841b286a14e450c81111766181c39180f5156e50e65d08bc304e650de3178597038550d60b68cef1caa045c091926ca86315d4017810b0e0a1c7c55b8ba11e8209bc38183a0a50f0e846638a009b2701b4046808500f2022c1978329092a12bc250828f13f250b46c990d58a42344a6c9c06d0836364c0b68cef022e048c00793a903e21bf472a86b90ace1c6c5608c6f180e248460d4d939b2600bc3918ab715822f0c4b28c6f0afa144450c8d9717662b3c07a860702b218cc31783d70f82166440249f9892650b412290d528621bc435c92870a8e27e420d9433833e4184621543189260914a1890d493f300bc291880304420e8c4fc8a0118b230ec1e883cf0cba1c62a18c2450522508c37e8719158225942a3942ea1ab103c0b68cef1c6a07c477890d4a85f20ac11083d0a85b00bc36786d90dae24841228dc128470a0c943ce3502424ea2110c35d0441348e43988fa851f0a3c367849300da02340428079092a128404583351a464fd4943802f0da2508c093802f0e0e1c845608abb18de36ac2a4857d0a1e28645d98a9d02ae50b2a11c02f0e0e1c845608abb118231bc6d594230a8a14ec2078a19033e2ecc54e8141285b181c2e18660a84715f4141823328460a729facd7516094a1e367884528564fd414188472856211411986c90c921654383872115822aec4608d170bca196c14e8299285a075494353f5a8561b3c36b8b731a564fd40e38321077a206c200428f811a021403c84950942022c19a8db1051d50b63e085450a762f846cb819f08024f9440a8948a85704a45b98126a84b003c0fa843c8e0713e4066810c8523049c141428f805e348c0369425051e1c0c148942b143213bc689542b97662a7406080cf0b2e1c8c5e2862e851f00bc38f8ab715822aec5e18c6f1b5650b42be853b051e28645d980c1285550b601784ef14322ecc06080c72857033c31794298bbe1982a13c5490e121c7c55b8ac1156a2f0c4608c6f185215f42778a191ad626745d98b3b0182031c067829f0c6607b4352891f12361f0446f88cea84b1c8c56088c118de152438482270afa508e0a0942102ae103c5d9819f1432143c09354218a8a058414e541da08a0e92a0cc8f1282f27fc5a1540f8de223f2691d417005e1b64691802f0db2392c2498bf11a3d348e69186d91c96503aa0bce4b283a5084691940fa81e15d45d1826ca81f392ca0b851114322ecc79a89c1118209ac05f829d052e1c0c6e74d239c961a24a0c81ed281e1c8c50c8ab715822ecc5d088c104d6348c1365421a83a1c8c5608abb118231bc6258d17108a1524725857d0a2228644ce811103861a2434a81ed0bca195c14d541d8daa50741328d5503861c0c4c58721195e2b0429d8c70a83b1b5436d86d91c96507429d85751432365c5d98a9d159e1c0c3908ab715822aec5d088c11896345c1348845108e03cc05f87c110120a643af86a30bc9507636a86db0db2392ca0e85210a2228646cb8a9d159e1c0c3908ac1157623046258d170536211442386a30f8220243af85e4a83b1b542be8a47148a29345d08cf1187609a4a0e8dcf283f1c0c390541d85360a5c381941b817e2eb2a0cc997133e284c89f85110a76505e13694158afa504e4df8a4c973b2e7438f54118efe1792a07c5110a76344aa06c1c9038e10f400784e9017a0432a05c68d0d1550263d88b72a80f20b4637818b030e47dc039807f280b050c65054038ff6210aa00c71305654ffe2a48e2ca7fb2bf47a083a6a7eb0a0c9f4c6cb11fd4b36741884696e3107c4294a418fb62db251fc5630816162a1edc9e125990c66444891e854f4fa438982a707f2102c18c93f501fe4fa42b1892b080a0f6c3d982b90282349c583882d030a2dac9f042a7a7d2158c495858d09020a9c004871303f6156610f93e0854f0fe4205831927ea03fc9f4856312561634249840507b61ecc9fe86fd054e20646938b0715f620b44f68c2916e221640f884e9001e0df428688c5122e24744448559147e290450989dd057e0d0419c807104494ff69f485631256163424083f9080a0f6c9fe800d1b3607ec42c53fd8902003c0b881f1056e138c374845b21754fee38982b8a7eb4fa437b8563125616349fa93f7848a4fda9fcc8d512014fde37b8a4f12014fd62b1885927e7090c9f78280a7e31bc414053ef838e085c77c8e54a7db05bc00753eb91a623f29f4c3f9080a4cb41ed53e7818e2eca487c889093a22aa348c9c1160d142e4228721121e22aa1fdc69104250f6e1fc8563124a0fec1ef83db244216345af84c10a1637921edc3f907f60f7c2b1892524420f6c2c682b9098201940fd53e58fea4f8e3d48846a76f20347c3c7e910850f6e2b1892524420fe420583fb07b6)) (q (ReplayFast.packedGroup 6 0x121c02f9284a14b02340458079010a254c6938afd15f63d0440c871118e24294373873d0d8651243fc91e0a897022c03c808507560e8c0758221081644a2852c7fb214a1ba439e9449a032164c897822108154296a24852d20324292a24c7fb0756256c07b8ec18dba2eb273bc4170b25254e4a981f588163aea0bbc08d01160a3c19a832f00f202140368493046205dc0e381cb03ea164c2058423082e5134339881d0ff6042c4208afd1e820eac1d285270b1a08847608ff092a7206c2ab867302c21feca2541f5811a022c147806d092608c40bb80310396071c0ea833506520cbc03c8085126624ac498849d095207d473b8e4b033e05043888d2712a62c1a0fac1f31fe21c4c21e825109d20adc50c814102da20645d98d27160e25941e9835f082e16220bbc08d01160a3c036849304620cd41978079010a05dc0f88c43001e02f45d99449087e0724389824f056e158ca278933125624c42c2881b093a069c0cf8a190ce603ac08b851522ca200c0fa544f8b261cec21184170dd21b9c40c87fb0a5a042c0fa883ea89307c400781f31fe210f4126827b8e260ada0bbc08b051e124c19a832904f605dc21f84a912625124a26cd5d0e815126498867d0ce6163429b8487103210f42ad81610b260f5c20b8c590ff62bec420427b811a022c147806d092608c419a8465093a24c413d9448a897210468783d6a893164c2058423082e074c8168ec1903619cc0b087fb132a343c420427b926210e4a0641f5a26a0eaa0bbc08d051e01b42498231066a0ca419781f5087210dc0e4846103aa022c03c808500da07f402f827b0dd21b9c35c8ec10e7e164c2c6867d0816105c29b87f719060584110852d021605dc5834ec1926639dc760427b84f6503449989311cee069c0cf867301d61c4469386e30fee2bf457d8bc318e2184a73bc40b082e088440d85570ff239dc897540d8b261634886c571081509ee495873b0d8623ea0fac08d01160a3c0368493221a1bac9d481f512560a0c3a0819b0b2507d6046806d010a01e4045832f051e4434249823127521bac13d940d03ea38d4141540da81a10f4141806500be13a40758129024e28643fb8bb3181a2bf47a083a506b60d7c205855b07e109ee045867d084624cc894827b0e81443624981d3046139de73b83d098e3170c348c887144d0a3e19a832f0926125425784a1051e31c4046806d0d5a08c40d5808b045e01e404294470d2211840e5910d12462eaa886d4470d5a1494a248673221a50ac075812b1c7a1fe40fc83aaa8931494a2386e30fee211c57e8ba1184a50fc47881f1001e02f45d988c91431511e356867d125a27e46aec6b90e7d1a46046806d0d5a08c40e980310356022c1178079010a4434a238d5d0dc61fdc292943f0d22211a6aece4b03aa1ab4491944917662864288853b0dd21cec2be86fd1ab951260ea860702ae511437e8299139236ac40c8664a88f1ab438981f3087a13a450c8bb301ea181ca21944592464f82a21c6e30fee211c3199441950a2c12a1fce4b04d950ee49194318dd23fe2886c1d50d5a19cc0d0814128265094a158e4b221950ae3739346a84b15242a3816ca827248c3798ff8a21b0a5c6798c0698e302340458493051e01b425786ad045e08c40e481c7010a01e424a84a127521bac4fc8c71066a0cbc88688f6a75309241259424a21b075407581291c6a049ca1581f50ff62bf4583843d1e82230427483ab074a28642ba87031766032414b49f98cfa24b43a048f78dd60a0a147c4a1092a022c046806d09260a3c4fc88f7048a44349d48bef03e2504671a827c9b1f0eac1d188f101ee363a9d4c06d011a021403c8245011607240e38c71188639542b3867f0342069c2138126a21b23dc147824501161bbc76fc1290505363e27d810c98e307cc0f8940c91ef27e414784a1092a0cd4194832f011601e4042808d00da23dc36c86d5275231c40959437103a21145838b0512ca30ec651913f076635ac1b3815907a5328e37f872098e314846c78c711946286408881c304d226f45d08c4b148e2adc422857d122a1c82651c52106c613cc651857d282609a2638c52101e60e5c5d9884714322c1c2798c709b1f1484a088a191dbe03cc6508e470dfe363c3904edf8a420e8476f89fd1e8209a46cf8afd0386211442393e5131626443e0910d14ae16c42f254118a4204445d981c301e63b7c13453a98daa1b6412f825d0e064ea41d089fd1e82367c5238afd0afa211442393e509ea1f0450c8d9714b225242d89410a75304aca1b881d108a2c1c4b283d107a613d4943c0c718a53b7e4de89ff074204ac76f943691ef021403c8495094223dc11989f9051e0cd4197808b011a01b494394310a2228645d980bd2876048c00793a90dfa50f640c9122a877022c0368ba3286f1004677543184661c8c5608c6f0afa14dc5d1840128694a1e3818521250e03cc5d98a1909ea344a47bc9f9066a01e404288f70a4250c413780f317661c8c5608c6f259550c64de8ba11896291c55b88450afa245438f48f793f20a3c2508495066a0ca40458079010a023403688f708022e8e3918ba315753b7e4de8ba3989636e247bcedf11ee05a40cf80eb174609ba47bd4311766286447b9077822e41da47bccef033e14e40a0857d103a23daa18c0bd001e048c677819f0282) (q (ReplayFast.packedGroup 6 0x20946cc85550a9e39fc2e69466a85f1e7c68c512b942e108c3838825110a1c8455a8ab918523acc48f89170a6e23142c588f90926216c4544eb79d6e1c825c9c8c511f1285e497842328ca00bc211946b125e346450b87070e362b044608e4d157651a45c9942f0a6e51b424984d716be08448e291a909d207648958d96a8db108c4978592a2631ff43f58748942f108c4978a1728c940164629004942f108c4978d19005e51ac89890fd1056163c29b81610e0e2e4c38f8ce715822aec55a88c11b5630a414e90cd0cce19946cc91df0b8a181c50b51318de244c2a35c6cf0dae44c25c9c423125e34640468b92a8d3108c497858ea8cf076c513542f9b5650baa32c4d90b25516628a826ea8a713642c554518db21c6aa27c1611ffd5126137944904e550be2e3815d252544ae8958157194148ce0a180f1030547860a7818892a7153c50c432f8832340a147c67d218505de36b88c90e0a1c6455b8abb184a345c6eb88f111de17ac70d87eb10be46c2087c49300da0234042807901160cbc147817712a6043c0178929084624bc36b849d09521c1438c8ab715822aec55a8ba11e822f0c61288c11b5630a48f08d8f263648cc0e188c911de227c939891a838732bc6cb898b1942181c07a862f0b2e177c0e18661018e09c2919c5190b12365c29b85631942392c0ab829c9b1f200c6c785171b2e328430380f70c65363e4018d8ea3c300bc890c82b23be365c65081590c0e19925f8c80328b1043e4a98177051e0cd4194832f011601e4042810f2242105c6dc8afd160e2bec7a08c2512ca30a440d91e117e212a411083d107a615346cb912982b232825f8c81b23c224945f887f922520e8c1e883d3088213ac05f810ca25308841af9457127e1b6c36b8cbea243124c036808b06520cd4147810f2242067c2c481410a6e20744bb5121821e05dc046808b051e0cd4194806d0926162489481270246045ca31800f0b12448421c85890a6e206c2b8884503e22c1c5f7896508ba0f441ad83b4a253043c0bb828f066a0ca403c8085285d2fc649287f9103647841d283ab08820882087c08b051e124c20592330926022c147840b0b12124c036808d01160a3c0428079065e0cd40bb8953021e44a498d840b0a6e157c2ad8709087a10fca25819f01d604ac36c8bbf156e2b0455d8ba11182312c60687f7124a1274725826b17e20a6aa25cbe102d6519298dc40b024e4c6a894c06d092644a433f840b02524c6e0cf8cef17c205ac0e38bef289e4a12894c819108a2c1461d945317620a9a087c177011a022c147833500da043c2058ebd2252069c0b68be10e0e048436c943c821f05dc046808b051e0cd4087841702f244a440e87070256049c36c9122821f254c0bb808b051e0cd41948079010a01b440d884515fa2c1c57d8f4112ca30a4a2891e1021e2494254822107a20f4c2a68141086a068451b80eb0a664c6a087c08500f2022c0bb895310360cd44228afb18524784a288afd184a3d0419787f9126a512c220945707460eac36b810ea8970a3c197808d0972512c51685171425478623391e0a8a305dc4a983351036211457d8c29160e259457e8f41051e0ca4197808b00f20214046806d28a6249424e84a904420f4429b881b124a1274254822128a20f4489783d30aae15343f487fb028235ac0d08b3b0e9244dc467888503e2245c37e82b8a8cb072c94254518fea51449f25463886e121c71254619c6a07c4778545f8de20a0aa2ec60301d1516e0e4905721ad516611083a3074a145c07b810ca8af111c22088f2821f0d7c08754558df2163414190d7090e140c21e54538db61fe4296884715fa2bec7a08c2518520eac1d188f311e203cc22387d109f62ecc4fa8a1906de119c236881d1b3151262228e4a92a7254c0bb808b051e0cd41948079010a124c2c9840b082e1634a17cdb9224210fc29b8b0715f62594614881b07a208848f0c46d1b3144867f890a5903639de8908bb092ef0f5c687884492a7022c14784931a8505de046808b051e0cd4194832f00da124c0bb8bef045e1ab424e84a912ee254c6a1c4230b25254e036808d01162fbc11789771cee0234036808b17de08bc4bb8079010a350c33987290ff6512457e8b071e82259433987fb12a628fc110942f225e14dc80e4d43811601e40428d27214a2c1c20589650442206c1e983d11a86050429b93fa92ef0234356808b00f2021449987350e5624ac4bb87f9214a102c2c28cb10442206c57e8b071e82259489783d10aae4072852c977011601e4042806d2252069c0188be11886350c6878d2692ef0234045806d082e44a40d381791a4e20640918141160e2f844b2897682ef0234045828f066a0ca4197806d092605dc3568219093a12a485289330e621cd449591e1082e44a40d38123022e4ae28f0c08b00f202143fc91e128a6102c65882211036155c583896507a1514e045806d034e017c0fe944f890e16228f0c08b00da47840b6840b034d478603c80850442206c8f050a5811a0864356808b00da39dc8528a3f289e19f4211858b0556069aa27c08500f20884389808b289e1cf437486eb1a4e1fe4a28d135225d513e11086730e5e20743fd91e190822bf47a0912f1e1d4296045808d1cee075403690a523c1350e11081611a85512664181f4a3c319f4211858b034e) (ReplayFast.packedGroup 6 0xbc54f865b164222a44448855101624746df88c91ad614ac0dd925304e618a47ba4b2190be464c6df4a9f984a00bc8988749118e23ac42f868b110e464c48b447b805e1b644278bbf156e2aec55a8ab9184a30a47598bd108f644c43a4946f118e207c7f584ed122e23ac4438a3d911239e223dcbd11852309432d847b153e28f448d8889262e35ac28c88ee947b23244818a3c953f14ac4308e268cb715542a78d6b0a56218431ac8ef120e22a223dc91d123e36fc46488890b2e35ac0dd8f7487cf285c3838827005e44ac49486d70e322adc55a8ab918523acc23d85370b06196c1f3891d1192231c31a91cb153e213c3d587b71b7e1d242cb8d6b1eea06ac0da8bd31ca12a7e01784230e0e285c89589290dae1c6455a8c2908f614dc1f3891d118e18d4464865b1582393455b882716422a7c6df87491ad606d41098f7500da16542cb81a9034e17ec0318e34953f00bc36b871915723acc55a8c29157636ac55b8bc317a2414ca3880b1215206a231ac65b225624a401784230e0e285c36b8719156a30a423d853707ce24744648ecb110e39e44638ab91d662aec68b8ac111822adc6128bc3104e228498d8b2109563e9c21a8d6b135e28dc898874924a6168c54f852f1eea0e64101863505360a7c065823ca637247446388c9005e213c98d93571ad6434c2cb87491b8e081c7ba531b984a11142208dd728e636fa869c8c926ae284c2cb8a2d0bda043c25a43e79d9611ec29b802f142e1c1c89589290dae108c38c8ab7184a2ad4614890321a642044018127077220ac7d4929907ce12cc38b81bea1a73b2c481802f142e1c1c89589290dae1c6455b8c2515723acc8699317903e3a62869c80b084600bc47588ad1006049c42a884f0f6e20ac94c4ecb8cb611ec29b802f08461c1c50b912b12521b5c38c8ab91d662ad46148827123e246c40587c911923b2c3a48d6b21a6196c89589290e0e00bc2118a170dae1c6455a8c2908f614dc48d88c9104e247c3e48ab91d66202c76587491ad6160c55b8c25095212aca2b8bd3100620ac98d4ecb90ba22943d58eca8cb744ac23d85830a6e00bc2118707142e24a436b871915723acc55a8c291582393461d882708ca10bc2198889123e196c590884f1056156c21e81c9147a12745e98aada1424a1251ecc291236247c3e488a917a2217c98a931718e1196e24f81d91156285410882ef00da0cb41ab447b805e285c383912b12521b5c2118719156a30a456088c10b12124c556865b03b222242aa847b053e247c1778141079a202c6fc465b955a108c0178a170e0e209c89589290dae1c6455b8c250b12124c55c8eb3156a30a432d8dd724a6200c3f59131024e0ef415e8a3d1192235c6b588a912d606d46de4a3d91de21846b5854f1d32246a32dcaad084600bc50b8707104e44ac49486d70e322adc612858909262ae47598ab518522aec68b8ac1118251b409383bd07720d6c732884f109251aca378a3d155651d432d88e5115a1edc5d4929905b60de42ab8161061e1d42a3ac8c911b614bc454844b1b7a51ce2cb8f748cb723ac4308d6b09d213bc2a78ba9053a247404687b70cb617aa555c8c70fd62aaaa37d1310e92231c555c605103e2aaa732c1a9034a015c0168e64a8db108c0178a170e0e209c89589290dae1c6455b858909262ae47598ab518522aec6d58bc30a2e14a46b5946d28de51c40a090a9035202c4052905317c21d242ab9096a8e3069c0d280991c6951be50b8707104e44ac494802f0dae108c38c8ab717862ae47598803157651ac3a488c70c0a207c3198393155551b601788030846213ca3587490c0a231c40f8aa9072618ca556c423005e285c3838827225624a436b8719156e30942c4849315723acc5e18c3b1642213ca35885909aa439427487b7110e22249b688ad19ee29bc4308d6b086a1d248988a37103e18cc9298aad072614baa35caeb17a12c8636b8719156a30a455d8d171b562adc5e18b3f028242a40d48ac900da2f4c057882b0f6e2c84a34c5990bd942a60a086d701d638d4093803f02d6200c8288557105618cc31b8d990cce181444390a8967f069408a8b3ea4a7375c478925311e544ae211912b0b1d50be55b8ab5184a30a44798e99123d44ae29b8a170846164c23e8837285e10f4274855b1056108c2c98493005e285c8958707104e1c745608abb156a2ae44608dab18523acc48e88c71a06213c5e881610e920a7433289b50c0e08f2a33c71927922ad455c8c291d6650fe9b68dbea85f285c2118593106e124c29b802f22561c1c413843f09921c7455a8ab918523acc82988531016366448e932b9112494241bc47d1dca108c21e855b0a0a23e443f874d0e9620dc429512b8d9e1b5c47e85931202163c282845b08fa21642718ba8a16312ac24f8207287d2c866d58d17216236d2413ca17110a285c0178827156a2c8473784231252164ca17932a904f44ac6149467125207d44139318a8cf00bc36b8719142e44ac2118ab91d6630a46a78825123e15542a79467114a39e42e68a270526199aa33c7470e861e843cf908f17a651a2895c7470e86285c211802f225624a436b87090e3a2aec55a8ab91b563acc41294670f421e7c84780b128d3213c3338141034d44ae50b912b084650bc01786d70e121c7455a8ab91d66519e61488850e12)))) (q (q (ReplayFast.packedGroup 6 0x1c7c36786d9038e054471a8d2aa93300445608ab518de30a42bf857d092a1284a4c8ee9280a2c6c6cb84ef09e20a6ca4dc91b0d4a1df2774c1c7001238d477454998022144450c815d02ae2ecaa4bcb8f095a51ea874c6cf21d15256637857e9b970ef41738dcaa92707640ed8ceb942633aaa48c5970b3232caa47c525291b049c1dc548b80f242daa3fc65f0cca01342e941bf971e51fc0df5489a8a2396aa43c581149a30ec5df4c3f80ea0eca0dfc02f12421b5c3848c3f037d5216017891d11e2202c401841b10a9520607581a0a84f28649838bb302120eaa0dfc709171e152401789210dae520471e857f0afa125425084ad0a26148c20d81270e3e2b044609427044e50840a081bf29073ea438b5427943233e401786d7171e08f40018005284d52065c7802f2902248436b85490e121c7c560882d118231bc7d6857f0afa125425084ad0a26365ca0282271b1201c4a135481971e51fe2578eeea8f715fca28cd7514994b7e61d9088a4772b0484452338a3e2862800c0f117653eb603e80fd03152e3e0bb8151171d3e1611980b31f0a0a6a736c991204d384643088ac982710344294b8fa00210347088c131cda2b7449490f31d7605dc912802f0e122ec45608abb156a20b46d58c2903060224037807b28a2214c3a9880b1efe199c5c786050ba20ecc3a48b35110a245c48f84f7119d39b68008e11081a39b47e0923b200239b47e0802f0dae05dc6098e11244a10343848e6f156e2b0455d8bc3105a36ac0c1806d01123eb440186370b2a4b7c9198adca8db33a41ab52df8bf64a6642a85c11016199a919c02f0dae1c247378ab7178618cc560882d030601ec037808915723acc55d8dab11822e3c3028bb32466472c10284ab12a60a7a919c02f0c66181431b875920e2423c41286669f5b103494c8faf061a3eb47d25225881a00bc0758103253139b601786d702ee1c24736806d1b1139b670884c920021034384802f02ee48948448ac1118220b421f9233053e254c736895f030539b6037807b17660d5c1ac80bd1cd948ce70884c920021034384802f02ee2b749129089156e309421f86d703b2075c0ed8d8900f60d5c1ac830d05ae0b74401800f1cfa02f428b810ca44b40042068e1118262b74264802f039216243848e6f0a6e2b04460829f03aa3bcc68a86b119213846708900102ee4894384840d005e2ac4a3d5225a00210346098177005e01b40438ebb12521b5c384871f158223049124e11a00210346098177005e1c1c70889291cde2b04460923300da021c912d09f01d6040c1dc837110b2162429b855f244948ce36b8d889c2305dc800840d1d76021c383802f28a2214c3b68e112466060c63d8abb1cde3a6a919c0eb02064b7a708c087176212cc560882d1c9a23040c192330422084c07e81d704aa2ecc14e8e11036a254a800c177005e400408180eb08320ee41ad946d0e12155c415947f15821c6aa3fc96507a951f604391e0a573163c2c9847d257151ee7898182a0d7126c8355479867e0cdc3ad82bf1a7551de0e48288a8eb266c0f65473858620041d2546d8832232aa35d0a3030d40068519000a8d31bc4480545991961c7a800d00102ed4c5e650899b262e07b24a9c55512a550160a49404a8a310346e55371829201c46c4531ba8a200ba98bc82b13294c562c5855b0abe3dac21e52b98a0215c272cc1010db239628c9c59b0bd944ae0f38c70a1530dcc1da5081846a04047058e4726e232823b7c073030517f622e81d280d300bc3b785fd0f2a01a42ec437986f214323b7c03b0ede16fa802c48d11313e9e340802e9d970fb42c54e9d80da0d62633c237052d304e0bb8151005e0404516c6d9030e31ec55d8bbe906f08dca2c482782a20a6232dc45708b60ed41de88f901b23ed225ac077216511ee47c845f07cf1db443f417782ee24a450b84230b1e164c494883682ef285c38383e70cb600bc36c882708f6514455b8ac115722e8446089651d6605dc24f84ab096a44c46b582370a9e14641368203053512d60178c25093e394425584b30926108c92985191ad628b425a88eb10ba227c3a4881f122d12d628c88c711b612d43a44a2d909e02c442a835706b2202c17782db16c2155c78244b58f5616647d381b11ee905de0178707142e0f9c32d847b0926514455d8d171b562b044608ab7184a2f0c55a86d9104e108c633817728ae304c92985190b1235ac5098537145a420425a88c7021e1edca3487489827155424e846b17a631c414f8ddf02823a720bbc423142e1c1c41383e70cb611ec249802f28a22adc6128ac111822aec6d58c6717862e8455a86d90ffa1fac8988177085e10cc4448555093a11ac48f8bd318e20a7c2c99315028219542cb81bf01d618ba0bbca310db205dc5e984b5088a11041368273046a03ac0838623033e0ecc0a08c1282ef12a408787b71ad614640bb4e51900614b49294e279ad644c2633c02f0df61b6442780af0352069c63380090062048c94288030a5a11949294c6782822f8438a855710560a7448e8665164308cc8024a9f846208bc06a80312571196e01786d918ce2d4a23dca170e0e209c1f3842308f600bc36c9451156e2b0455c8c2511823acc32d87531bae21743fe852b115222b44758855110e22243ac890726ae2d847ba816104ae0a7232dcc251742) (ReplayFast.packedGroup 6 0x2c5c41f881b06e60dd48734b178fe21f94a8182fb1291127601789310f6624ac0388b17139212744f487f10772540c17983fe962f2c5c69c4da9910a1e2258bc557162d34e60a48931005e1ecc0388297009e53aa24ec02f0f6627144e489c7184a312c759883f101a204c4a4885d11d6240c45241e383c60bdc24e855511122854238c9cb052d027612d878f020203e407f80ed01d62b145d989f1013a3e4c28c8b9d08e22c5a3f0c3ff09aa0b5ca8744719f26053c2a888791a72283462c8a0b130e272c57d8b51052e11c423c86fd1a121f8446f89189a7315441e783d508ea11dc1b682970fa2272c5a989189a1310441dc43cf879e0f5c3e6836c98d3053c40e8f7f29e60f5258bc3ff07710276075810101fe1e3c07680f91766454c1d9826104b616f404e8b9c8fc300bc5bd8d391a1224c2172c8c1160d08b63b282d4813b16f4017809d045a1f8458b83ff06ea0dc487f83bd087a24c415e82d705ca1ec424e808b0ea20d043b989e715fe53d442288470f821d2258bc35b029e154443c8d050116104466e8db290f3207401747e1811207643f0814f0aa236a48f047e181120ffc1b883bd087a0af416b87b509360d046348208845b124c116808903b208244d38c7b23c20ffc1b883bd08ae10f2116c4d510b213643da808b06e2478493190d0813b21e41ad809d087a0dc4280814f0aa208b41de841105e20f3c50689cb052e11c40ea81d90dfa1aac0598d390b0e08ba116c55106b600bc15e83ad0b12124c11684d509b20bc43d983cf224a0ce2116c551045a00ba171c81d07a908b640d81d907aa419c14b409d88724b143f083ff077a0b8c22e8457001e1554116809d010e126c10489a119e2054414b409d813a1aac118422d83b21aac0ea81d9013a08b23f0c66b07121f8458b487986b60dcc0738377029e154421e92c505e20f3c506898716f619ac58b45bd8de624ac48088fd0a1210f422f8879077a0ffc7da800b01ce191c32485bd0cd5454e2328b9d0de624ac1f38fab920223f47c98fb50016039c32386490cd61dac2de4f9392561bcc47e890107720eec7c98410973b14642958a1887cf10dc7e083ff08761bcc49588f5077a0f9c480478f81f203fc076810101d61e3c8a98b9d07fa418c7e88cdd077210f401f8465176635c45698faa9ae3144428e8a18973b454c12d82670e0e545c5ce8d70a2a71c1c8a9814f2a2e15142be8a45149a33c4a8a5517829e040401780ff0f1e1c1c075841107720d6c40d855707aa28344e595159876545c14e5153820203fc3c780eb07fa54548a981510a9215f452689cb1876089ca8bc25d177d545607580ff0f1e04046398fab87fa3374a858fab1f2a544e7e08e66aa231de40238d6caa1f3f042c45153a2a6418c5d4515387fa33747e0950b22a60ee29a6c7e52699454e1fe83eb06e6543416c9153001d54361fe8350aa170ff41868fd088e30a742388298a2e31f048b8550987c62fe2a7dc3fd19b91e3e3838101005e03e4076878f0db653ec38f8abb189653d49b8950787662034a82c8150e91540e19f833b08860b52a7ac7a90fe2211a3c7c101005e1c1c3c794f4a9fb12842c054f5820200bc40c8101005e1c1c0a894fd011601c489c80f901da001c52e8151020200bc383879d29ea210ca7895019a9e53fe55a8bb0a9fb03fc38380eb031236244bf825d19e23e34113829d07fe249429b92d8a9f71b6c38f912315761e743d48c4b10861f943a49371076553e60388188a9ef21cc45c54f5960e2bec58288c11a9e30ec33385d30d461c6c12e8298a9e71f4c1b654f18cca53be3e29158a9db0a7423881eca9d706244c1898713ce2c1419d833f108e110c3b082d4a9d30ff47e852e981160ff497454e587fa136ca7254e787fa53968508fd0a58b104466e470387ae0f5417882f30e0647549628296a9c71ecc89c54e190321c443334d558d2a008c6aa54df895e12b435654dd901e21026b7c7f51add46c62e291b0961b04943378b0c98930234259821318921c82a6dc2a527e15066464851728324092a6cc6bf0d96348aa6bc85f0d15535614081c91fe1534e36b88030c6d534671a81a49fbf0d6c7ef54cf8202149471654cd842a09f2a65c8730dee2402a64c4ad0afe292c63d947ca98f221c34f891ea98b091413e54c3882a3002a60c4ad0b014f0628d93c0a97f12c42bf54bd85660adc24381faa9771bc478754b9883e48da65dccbb1cb552de7238a570b5d0a8e151827ca96b407410f858ca967108414354b1a372408c11f5249857a4922a57c6eb0e7152b605986ab0c0138de71b8a46a94b1bac8714a55847e16bc52a89ae9a472484691549d9822249a773c6d91dcd4c6e10882950311372e5c7802f294a0a7264bcb8f1b9633c4522912d037e1c246e58cf1156a4c6c4e48c7b005e071ca548e6f0e3e5274367818701d6325aa55c6cb11f952a60e380091c6a3b9c38f54a78a4215f27ddc76d1f751f263e488cea92f128428e857a9b9700bc5c780110e12525c113829f294a06fca28857f0afa125425084ad1dd21b642908e4b0e3e106c091804f1582372c4b2882b07ad52963908ac1105a31bca51857f0afa125425084ef1b2d528e0c3818901e2527e0388ca0a92f527ca4b54a18da21c7aa4fc709171e52667308e5aa92f525c3848b8f293252763848009005e)) (q (ReplayFast.packedGroup 6 0x28544a991e484bb0b440ed870f06d60974413436b85a2076c7d5878f0e1e221c080802f01d603fc1f3809d11ae095411b8a15041a268c4d48c2516564d3445491cb10ba5492168c78f020200bc07580ff07ce3eac5ee8737013a03e4076836b0dc2217c0d8896713aa35140eb81d90b5a4d3447788f311921fc450a8a1917760b443cc896b1646472a2d6c1b1168e2d144e08e4d144a09b411b8e4b2a4e285422a87670b5935160d886e1005e35140378e95168e270472690b104193a5642f802f11de23cc46487f1142a16b498e820c9a8b06c442f86e10416268c5d08c2504da4d3447982370fe228545dd87991d2d259e2088bb3007e3f4246bcfab013a0a6c14c854f12a605fc50a81af1d290dae9318d450f1e3eac5ee80eb020203fc1f38737013a00bc07c80ed1c922a747239405194201bca81836b168e2704726826d041208dc50a436b9c8e328454e89f513aa39249a6836b2a2e285410489a911ae15544a98e7d1cf21fc41688966aa0709540d78953052d285624f84ab1431235e72689a9269a235c73e88f311e2222424f8a1510ba0c0c53748d78fe22eec409879911ad498e6a2878f020200bc07580ff07ce3eac39b809d01f203b412e82631c922a7472389d5280a3284a81829900de1554486854f12a639e42558209134630944b588ed0fe20b426a2c78f020200bc07580ff07ce3eac5ee809d01f203b44e289c7184a30bc6a295291c92391c9318ca1269a01bc131820aaa5305245d64d45938e30bc4e28c251742230401786e110be06c48d98a2104da1fc42d6820b03b2549a2d6c08900de35142d65527841646ac0eb8e4aa4c7271c6178e49153a391c4fa8ca106d601bca8b9527143212ac9315527938e30bc24f90b2aa4b1e645dd552383ae0a7aa90c74913ee0daaa8fc5c71c1d545e2a7823708e213fa88fc85f223d416638685c31c1d3eae5ee80ff0f1e03ac08083e70e6e24c426b950b08220d4416b8fc10c792f7608080ff005e03e40768bdd18d136de16d888098d3206c2ab814f0e2228dc6dc8977008a2c1c57d8ac5118225946a789f1237631a2633c3d507ae0db44f8894506022b1246bcb2d16aa2a746de89d512320b4446b88c91b6e127c4534bdda0b203ac08080ed01fe03e43c783e70e6e3eac01784110aae206ca8b87f10fca15443cc89450e9227c41d9803f18ce13545ee858aaa2f040407580ff0f1e0f9c07687371f56545c2a8551d8e1e076c987c91f261e0a7aa8bc101005e206c2ab80eb01fe1e3c1f3809d2a3a545c8d9951916855476080802f1036546e5a895199896210aa8bc02f0f4a54563888dbeaa0709743708e49052d39168d98e44a0b34164080802f0f1e206c2ab893101d603b407f80f907ce053ca81835b07aa28344c38a911b72538467a88430f4a1f94a88550382021e3c07580ff07ce1cdc68454f390861f944a2874913e20ecc633c14f00de075c0c48d0512fe0db46788c66a5af27cc6cb5059820200bc3c7881b0aae053c07f80eb07ce1cdc20892d7160d3eae0a7802f08223eac49887b10aae206c4bb884505de2c1c41691e100da022482c54eb85b200fc05b4fab805e104440e90c51a120d6c7d554dd8fca210aa4fc7b11b713eae0a78089031234144c185370a9630bc2c5849321650f9e379892b1f560f9a97fc1d724c706bc10451ad960e40fe4168cf49f6b022c67a4f6d901e00ba39bc101005e1cdc3d9809d01f203fc0768f6d15fa2c1c57d8c25118227b461492630e8a1f94463880d236623b44308fb5110e227c723949f207d3ed648b89190e1e3ed281fc33f06820b544e791ad127e31842a78149009e40fa931cf6d160e20b467a8f6d15f6353c08080f901da05fc03891530e2245643325153903200ba892c7e529b9443e58c8e46a1cf279c759833f044a229a7b6c1011eda1cda7daca9d12a53e4e16a89d70e913db68aa802e9b8b38cc54e4b179b3e17aa39bc101005e1e3c07587370f6a022c51bc8191eda33d239bc66b0e6e19ac37385d48aa31aa43358931221d12761ff837117f1078e3f28d6c813b1e3c08080f901fe03ac133825b04c2027424e8fb50aa20f9c28c852b005e075c0378149146e24c43d984b303c608246578d97134e26844e78c4b13d233c458b82970532245441f4a378aa20f9c1ff802f03ae01bc0a48a37052e0a6429b854f0aaa1c3c489858b092608244d48b2b25b216f63d98e79114d0f9e1f385bc946f01bc0a48dc48b7b16f47c94959a5fe0a5a2a8c2f303ae01bc0a4947d12fe260c4c38cf112b230bc4f38b050532082422082970a96154421a8caf1b2e28dc4e785310b8e1bf4017866b21ce2c5c64150e7805e1ecc39bc6e70e6d3ed604e80eb020203fc07c878f04ce096c24e81d700de052401f8fb5031225fc6788557052d3ed62088fd09a73062443cce81108d127601f849d08223f4420884d50b2624c42c4803f005e21e45ee8d391b6701cc7e74d398d563244117848703f92f7601787b1264219ac242831f0f2a490224ec149005e01c424e90ff103a0bcc8f0897f130631644f383d70a6e163424984d90f660cfa24ec071029200bc49589310a3214ac3d981e3195e365c4e7849d06b634e44e48bdd10f20bcc1e9896514122c1c4f38b17107d2f761ff837110b2162429b8bdc9a7301c40178c7b189627a45bd866b0d56) (q (ReplayFast.packedGroup 6 0xd261a5834924071fe42918fe51df50d2e0e381c9029e29144bf857f030e478424980eb00da08bc9d482828693053c6788c5907aa0f5c1ad834910862c1c4168c6f030e47842bf857d0186011422084690a2604321a4c14f0fee04cc14183b9077608cc2168349052e0d2c90155279a560a0411980d70456124c26c857f148a292c6788c7b052e06040ea806d045137067c68dc0aa4b1bdc47e4dc18dee1ab44918dc10e75547642195179d020612a20c843288218daa81c23d052d53c6443951ca9df11a423a8208a7d71c449f5549b83721b7c13553eb9036053c2ab92e912fe31641eb83d5130e2c146148cf100064fa696c829ca61f1a940f652d989f22474422884323ca1f443aa8949128a2cdc4f888cf0ff20db27c6cf8d25b2428c974c14f030e004c8f04f8d8e12206c2ab814f1ba60f5450689871396061c0608f8c9ba7030c0668dd3030d4b660a7855710361c2497491e525b20bcc1d9930f07aa44e419687a923c21d244c387c7263b2c14421530f941a31644c38afb23c20cb442252e99036155c0a783d71aea283296cc7091036155c0a791e5255647ec022804f23c235ee6bd829ea55711dc23a930ea3cb1dec3c28845123e30a457d4fcba3ca52ac8f2823301c63f4407e80f1124624945d887090a922b0455a88c118de30a4113829b0afe15f40a4940508d611045d98b1b143213c4a4d431187fa3f2c1dc8357062210f2931c15129c142c604384ad17fd038e071809d01d60a0c69590b127d1038e7e8809d01d62ac41dd91e50a0e1b2c07188ff1a5623543a6838907fe0ff42a48e5b1496312c8aa83fca3cb02742d651259522199a67fc4b1011233fa858c76d11a93f467e8897b013a1be407586cb0d9223fc85886488fbb1d343ee50b18ed623546954fd1813a1be42d6c0eb0505039600580e50b593f2e1fe906292f7027437c80eb02a220644bd8711124a23f44628fd10a6e155c1ff92d892f702740a885491f96248c38490b12a0226a406287cf0c1a29ec53b897b166e044c467801309e2321a858c54902a220647e8c91d16aa2d4441688c11b56312c0c4829d053e26a442180130182010ca774fcb813a1be40758e9591fa1b2c1414d459a8a23443a84d4591a62e6a634c5c70b8a35da3c7c7c71ad916b67e58648813b16b4080802f01f203fc076809d0f1e31a49748a368f1f1e3c08080eb1a8a3f4204ec1010f1e03ac74a809d1fa333d44bf8d4f0dce19ac01786470c0626a640c89a89bb33ecc3a84beb87fa0ef204ec15117d63a5404e8549013a062463d8a4b12fe33c407c80ed190e15fc12d85110a3a125c6ec829697d7040401787b51d2a16b404e878f01fe136c5f581511fa21514a734fd1831231ec52586ad180e3f425f5c101005e1ed42d684db0f4e1e6c74a809d01f203fc07680eb0a922fac0a4814f07660ff485087490f7e1d4416d935b06e62fe25f5c101013a062463d8a4b12fe33c42d6878f190e301c2bf825b0a2214743798923052e2fac23587511ad61efc3a44e958b5a0404017809d0f1e03e407f80ed00da05fc5b78d450f361ed43d3808900e6136c1d98bb30e921efc74a875105b60d541ac82ef07fa15148a183d718b2291460386f312462faa74ac4db005e3a541ab83fd0a8a450c7e887e5207f301c7f2cc3710853f46379892327d62e6a74ac2ef16fa1e4c2a2914307ae319462c8923148a301a6a2c78f0b5a2dbc0bf806d020200bc04e866b0bfe17042a4871129c22a4c4608c6f053a096c2be4af18f321e943e288d79fca18322d6c0eb020203fc3c7802f013a03b407c85ad11ae2bc45258c4b1a8a292475989e70cd63a543d98fd09d2b00bc3358db9108e21143e088151d2a3f467b6803f1f571b9c5674f6d927e25b40494e95895e01c400383b313b61d243ae8761114e0ce423b83089a8b040404e80eb01da03fc07c878f11ae2bc45eeca4b18f633d2578c5ad15e2328401f8eed0d5612bc6488bdd180e1514a744be385b61d42567cacf1bf52f7633586f30c022b3e32385b50c22003a46bc09d01f203b425888d7160e39346378af10b023284130806f03ae082246bc09d020203b407c802f11ae05fc0378ca115e229146a78819005e210c38894f091af40fc08080ed01f2235c04e49678a7615046cb48d7952600bc4b387990f4a235c7b688430f8a26a63888f7e92cf349c01748d7977625245d98af1029232122d6c02f0f6216b446b896714e22c1c42288470f8226a40a4818918f6292c5788acf10121d7c581c5c70bd1173e00782d90b9d2bc69268be323ed26a63e0802f127e2bc4404875f2291259e4168c6f03120524a028bb312cd235e0398bb31942235c5838c6f12cf47dc9268d7091af00bc413c7b11a4d1cde5818dfa8b9f0ff466e9063087a33a4261834e8b5b00bc3d885250a9238f45258c4b108a211c89288130fe22eec5d9814900e6321a1b5c845108e1fc48a1409d8f1e040407f80eb07ce1cdc5ee950b013a135420887e117f24aac1a742d18f624c8212ec6e1153902767d580f901da0b44443870f03b602745d9814900de09744e3829f0532155412a95271342173c513425d8b9e28a204ec2d103b63eac3c7870f110e040401780eb01fe0f9c04e80f901da09744e289c7139630946178eb314522d4c1b5820d1c6622a4455826310ba4d34a88436b8956) (ReplayFast.packedGroup 6 0x19dc2ab89ab16d626844ba89332059268633b892d134126ae0a791e11a0a25fc6e98cf118b2353c14e829f25760f5c33384f905ea1a8c4d549a1810e1bac9a1497590561c442ab814f1cb612bca648a4517fe33c462c8c2900e201f414e829f07aa2564066931692b3221c387891e8e07222423488aa872f1b847ba40e38aae053c40d80e307aa316457d8a0d1522261c1a493eb1b7226a4a70884323c2061c3d2834b818a1f14a8841818f4a1fd441f40e381c60d247c6814f03020d2c3d887b30cd649042e0839723c225fc6a794e0872f0d241a587b103021ecc6a293eb1036155c0a78f6d008a010c1eb8a0d13963a221a5cd4501c64fac40d814f06960d741cb8db3108a24fc5838975105a061c04e8112872f0d2c27684f9086206046a293eb1f1a206c2ab814f072e1c0c57d8db88e07155c6788c59053a1c3c38143978d56053c648839723c225fc63d8cf114960a5c2be81d509aa08ba1cbcf6d008a010c4ac434b9036155c0a78977030235141a493eb1036155c0a78fcf008a2b1400389af132e21145838afb105a23046148187013a540ca638f60830335141a493eb10360d2c1ae8361072e06048af808709663a4498987f513ce2bfc41f4181829e155c40d834929e24fac3cc87a51f962eec3a48cf9176601bc17e8d6b23ca269c4d08c7b19e206028f2c4ab041206d454e515f872e0d2c1b0835d1a8a0d2440d8557029e457c037804f0602479467c8db9160e20b4460818183020a5c04e823ca3cb28545dd87f5107e2c1c4168e4d11824fa40c0515f872e0d2c1b0835d0aae206c1a48d4527d62ecc50a915f0e2247928afcbb323f62eec44487f5107e18ec57f4fd3919e24621cbc34b06c20d746a2834927d6206c2ab814f07ae283462c8a0b130e2bec5a88fd3107e1fe41cb87f5030201bc5d98b391776233c44289189fa7206c0a7855707ae28344e5834927d61e643d28bbb1766075c744434b86b6038c8af92d929e6021c2088fd318b22bec1a54fd39a8a4fac7c680e3029e155c40d83d71fa6261c4e59527030d3f4e96c94f3010e1044071915f06b62c141a5c34b1fa553ce8af8d4501c60d249f58f8d1036155c0a794f3160a2d4c50687111a4e210c8ef87a50fca319aa79c98713960604075809d0dea351c14181d729e5549e075809d0dea351c141804f29e708cc14b52d9829e155c40d8349297e29145258cf118b230a462592d907ad4fa614b825504114b666a2881b0aae1c4496c9420a2bf053c2ab834901c63f448af92e7297d457e0718f8d07ce206c2ab915e9e7328344c381869a8b030c0a78d451e71370650a8bbb05fe1e1450c8861114d35160688d4f135125ee379892b1201038e1a493eb1036155c0a780e3030e25fc4c38cf118b22c141ea83d7108a210c3cc87b30f4a1f9c3fd8a990e92276c6a28005019a370418340e386924fac7c6881b0aae053c04e80f1020625ec0718843160e2bec41688c112ca30a48f083d7008a2ecc562800713ea26bc4cb83d527d210cc27d84f91232247414b869d03d94fa61b687d11232247434e847703da540a071c103013a1fdc37b80e292f703c41a493eb1036155c0a793e912f652fc5258c7b18964784422884300de1e643d287e71ad94fa61ea8d0518b201bc57d8bb3108a210c3cc87a50fce2eea4bdc35b020603c4075834927d6206c2ab814f27d225ec4bf898719e231645828297108a210c27c87a50fce319a9f4c10301e203ac0a7897b12fe261c62c8b0507ae211442187e71f9525eea3e8d0886930d249f481d903ae206c0a7855712f62c1c4b283d707aa2bec6a7882d27d6061c061947d23f61e1ca7053e99036053c2ab897b160e25941ea88c1105a0d249f5829709f203340a7818723c202740378cd69f971dec0eb81d9176647ec738c7a917752dbe0ed889092f7206c0a7855716de061c4bf8c5907ae0f546148cf112f61c449f44b6f9ce2206c2ab814f16de25fc62c83d51f960e5c4214fcb9f1a027437b8fca96df3e34738809d0dee248c1a491e101122dbca7981031f9553ce37b8ab38cd61d024bdce711036155c0a78ab307aa28344c3818701e203bc4bd515f8e22457a927c1b1249d452e54c8ae10f7939c61a493eb1f1a206c0a7884510861d543fb87e50ff20d2c37a81331ce225fc0c391e100da02245b7806f0cd6351c32380bd229539c69f5881b0aae053c6788c5907aa0f5c3bd8749156635126e0c475052d35161eb83d50766319c02784f9052d2ace2ab814f0e22374a1a5c81b10861fe43f288450eaa4fac2ab814f013a061c4c0897f174233c462c83d507ae1dec5dd94f31ba62f64066870f052e097423a8e708693206c0a78349013a061c4c38b0515663de47c6814f0aae206c1a4809d030e25fc62c83d507ae351426c8cf10d5a3dac1a58ffc9a8b061c4c38b0518f6292c2dc857f108a210c288851d08d21dec3aa87c71a752ace2ab814f10360d2404e818712fe31641ea8987160a31ec5258d4f1f1a1ab46e089230de62acc2dc857f220a124c6a288fc95674fac7c68557029e2acc38894e11352374c2e387d322b1370671e893109b2164c2a8884510861ed43fc84108697155c0ea8e8886933e343758f8d0d5a155c0a783491a5603aca9343498aae3e346e086ad27d6206c0e4834912621364632858d091222643a588811755))))) (q (q (q (ReplayFast.packedGroup 6 0x543a9cfc93321b94d263c380531ab14c5e1ff8588a52724cc895c81910853a2674088429cd331ec4c38abb160a211c3d98931124a1c247374dd38c6218cc34685ae9b971ecc645cc8b1cb528e646389188373374c6e5871102a2040c1978e69081a43740458185130225fc4168f411786353c79c8e8925262eec4a481b91422200c6cb90510dba2a7489590fa8373040c734832f1b9643740a8808b030a20b44c08f4117863ce44bf8d4f25262eec744840d0e2206e41608bb30c0e3c2c7bf41b9820605440458185105a26047a08bc31e721034785894513e2252451c8bbb02060544045818512fe353c4c08f41130636d47bf860706de2ecc1d08943089606e429952938e22207c3028f7e9e731ebc2cc82c310022a8431b8f390755374e6e5871102a2040c197882505d2374c86e42e981160ba286ec40d20b53a266e5815102060cbc038818512fe39a42068e8920b719dc6814e89881a353c38885c7252539a66e58dd2995b4d2465649438582166c4a14dd382a21c442a48103030e25fc678829d04663a240ea8c7b14962d2c9d6857f0a461bdc24984ad29be1d047fd822f050619dc6bf81389b971c440a88103171e51442a4818716964eb42bf897f0a36125467884351b96089c4d7800304792a5e34985ae865f038c017814f0aae0cbc484808b1cd2416c6e98711152d26660f68999135d416e496898912650b1e25382c70681374e19789090116038c017814f031225fc6a78c5919e2260c2ab871110563a2495d8f7f0cce0a746828dd3132a18142e184f917ca0db44f88999143e10d456281ed03660b1407e8942952f20ac0458103030a34f4676898112fe260c41686070c0a171c2e185c51e822f0c62c8d4f17ca3a7c4ca9307152e1ebc40090871bbe2a8479cc6cf10b6239c4804a979ffe36d43a48943037a35aa484c32f152e01cc03f80e3005e155c0a78909171e1c2479c905b158220b44608c6f030e0a7414f857f01e213bc220846b0219416e5d889089e7300bc2be85b9149a040c61d841528b124263888a9712124374197807300fe038c0178557029e20ac6e98bb3262e27d44e48c7b1b56282c0c38f7f07aa040c30284ed06d9374e0a78dd301e23ce41ea4909a1ba2a5c2ab814f12121c44415905b030e25fc6788c59053a4c5c06683d4a0b720ac38890dd065e2a5c039808900fe038c0178557029e03c40819317139233c463d8dab1416291482d866707ae15dc2e2846923f54c5e197807300fe32844d8899b10561c440448557029e3a2414e823d086613e40f683d50b8644968928a0c92130cbc039808900fe038c0178557029e24b449389330b7215f40788103148e29146508c2519e2316461493170e1e391c36e885f1bae23cc47787eb121223246335317994226c42ab829d053e4c4e11e843308624a7286ec32f152e01cc03f8557029e02740c3897f19e231646a78711053a0a7c11a8bb313c220ac33383d70b8a11d41834a97829e43740c4897f19e22a5c38891baa5b31b7c0d8826a95c316644008630952f053c2ab90dd01c60cbc0c4897f19e23164388882b1d120a741eb8ae108ea0cbc0a7818912fe353c62c8cf10aae1c444158e890cce0f5c02885c5060e170c54b4ad98596114456c50c59266107c86251e58946146c2bb51a38ef61e1c2f450dd81c600bc197814f031225fc6a78c5919e2155c388882b1d123dfc333829d1a0a0f5c30385c70b8a13e423a90dca10300dc1a74ae1805e02740c1897f1a9e199c2e185c7046a2f942e28f7f0c0a260c6cf8c2f130207645f491a30bda2f0c04e802f15c21d6c3aa90810dbe4142570ca9915c21ee28d1cdc7235634ea8afc677134142b65f48fcf802a3db27e5c6e3100623c2728c6e31ca13e3637182729b6701ec9c54a2d8a4e0eaa197c711065d25d634988a4865f053c2ab8975013a061c4bf8cf1185231644c08f411306038c4d58677005e0a7414f91bb046a28b41978db3134220ac4ca83d507ae247c1b082f50d4a3e34843889110024e7a7c6c99507ae247c02782f5260e421c4008e911b7a01f40dc85a5128536ce0718975135628b46d9432f81c625d44d58a2d126619dc1978a2d12ea053c04e818712fe33c48dd8c2918b226ac071852d0a4e19dc2ab89a1105626541ea891d1ad60d847b0cb3b119d36ce4998677065d28b60a78975013a061c4bf8cf12376155c14f8c7b149630a462c8e3d0b7215fc28e846b105635ac1ea891d16761f4446749ab813a038c017814f145925d66d980e312ea00bc3848557029e20ac4d5807d1b9627246788c7b1b562ad40c38f7f0c421c7a6d9c0e312ea1c242ab814f105649ec6a2c02f01d6040c20a88cb18b70ee438f835b18b525d6071867712ea26846a2892d0d52038c4158711005e155c0a78db300da17fc2e08667152636ac41688c112ca31bc5a88187053a0a7c1ea83d70afe15f4078810309f211d4021844117b536ce41587110aae053c0c48bff12fe124c8564d4581c619dc4ba89a110561c440178557029e35147bf86670c0e170492094bf234629145258cf1185231ec6d98bd7031136ce415871101c6155c0a7892716c62ffc03d91df19b13516415871101c600bc2ab814f152636ac41688c112ca31bc5a88189030e0a7c1eb924d23c603f4078804323f52686499841f1a0525d6415871101c6) (ReplayFast.packedGroup 6 0x41bca164a77983a108c53b840b222b1c2440d9586a2274e4448e50118866223c9b74f4b9a662efa53bca77183a102c26c86ad286206740cd822f1e96123c37481fd0b1a15c421c940d22293d2e26c86ad18c929de26c8f4b14ee1abc632901109b21abc057822f18ca123c0fe805f001a002460e841728ca19e42a8813d0341404653b910d09b21abc057822f1e96123c0fe800903a6136453b86af015e08bc2478f4b087a13a460e842303aa102c20e87090aae37ba53bcc1d0816108c20e87b52896211c57d8c292b82570c60e841d08461ed4a258847160a30ec57d8c291a9e2c1c4b28f4b177e1b3c36d86d70252444c36b95c50432119460e84230816105c26c86d30e0e058440e958f0cca199c72385c514ee44ccae3929520220f4aae3c7d306be1832ae2cbbf0db61b5c36781291a55570e60e841d08461ed4a25884715f630a420584d918ca570638488830aae206c48f544b9e96512ca3255bd845e067439f54658d5a307426c86eb0e8206740cd822f18ca445424781fca8971ab47a584d918ca3ff4247940d9ffa0a240e9800903f93d2e26c8f4b0b19443626c86af015e08c27a5c4370872443460e4f0588c2378260ec4d90b2613642c494652b7a3c14a068437087213642b8944b033e3d2ca328f05086e136421c85712896067c49887092b7a503460e95b9a5d62aec625912a983b24c438494652b7a3c14a0684d903923bc471a81290462019436b86af06ae1c6460e8c0ca8cb56f4782940d086e10e426c8bd3015e1c5cadc87b528ca24c43848847160a30ec97581c9022a092413e55bf8db6318aadec4d902ee54caadcd5b902ee24cc2c955b98ff21fdc2c485711f313c1626c8f050b11224e53c8b1c892312446fc83f111261f6c418501185de1242782d465124a24c4a9a84d90a6e3f0478286af015e08bc0ea8487087a13a428090112b7256ee3fc87f702560ee2adcc81b0e1237bcadbc843183a4baa808d011264137be0b0881b10862c1c57d88c112ca353c61482a107ae4aeca708665123e033c17a8dee9e0b51947828fc0a02301940fe4f05926254d440d870909b2404438c8ac11576259462595b517a60d5c177881b0a6e3c12adac7b5108940464989535103614dc384892509b21b3c36986db0dae568c77481290e2e003c141819f2022018423283570f6a211457d8d4f1852247c7ecc7b502c2563c7ec8976ab67180cad8c1610cc956be3da9138ab5b1c5c08b8f96a81b10dc21c84d9124a5032822c3ab208a18daad5c399067156a625888bea4030cc42219200ab4f008c2278767240156962048fa097931b64ad28695179156961398c4f9742313a411c60510461992ad1c249022a0a0aad0c5972361567e24a959d8a7e15daacdc27304de08fc62989af0376287aaccd02306c2565e88e8d9687ef022480a83f70bd5565624b8d96ab271b646895589ab1215faac8c373023e2fe2ac7c81d0b861bfc3334c6b85e2126c635906aab1b0cec1e882c1044144be110912ea3334664423558b8d9e1c8aac4c7b5011a195e5248a4b149a367c6258c3b0bd6211432b8720ab0f34cc390554985ae552256cc44315b156166258844ab0712941105581883e162aabfc3b3226155f60808186aaf710442c45579a096061aabbc92b0615369628e8da4aaeb30dc4225573908a55c661b857eaadf08c411781cb24d948562b382b9056e07cc90a556d89324bd2ab5d31101f63282988c1870316010498855678e120cbc5608abb105a312c9db95652aba2eecab381492ac6062429b854900e201bcab4c4d52a59559e93d80fb241955964099536aac7230441681490312010c14f556180fa2ecaaafc813108955763fa87a5108d556e0a888192ab33a0c8b2530d915622a43d2930ca73f2e3c9cf5557a73a0a62aaac917110a221c2e955539942182c4a45551829201bc0c1554f830e062c03d9404aa9b1ec40448878aa970e941d3844905a52f3e5e783aaaa9310441ac55478e461b54a9c4eeb8d723baaaa2c7492a8722246b5554186de54fe4fb8748aa7b14341ad8355057a0e92a9dc009001a04da98ac925080a4c52690c7f90a5a348440b8842955b08d4306490992122ab2a9cd11b1c8e2a7477e87f522862524a9bc79910893bf642388430f4a450a556caad09aa101474e4aad89aa2ab498b80a706e6101477e8fc0aa6b2e3c4994aad955a2e3c86255339262164a556caad1402261c20284d5031601b474ec357214233a474e950e955b101426a8589080a13542af8fc1155a1fe475d892b0e1254bc8508e9caa5f01b47f74aad9f82157c20284d5155a3aec49290a11d3a01b464887b110f13a761ac845d25092ab620284d5155a14b41d582bd1d3a101426a90df2a5e54c6648835890f321e40c5552f8316261c5828b2f0b252ab67e08b5d03922ab40368c91014e3ca40c586cf18f6261c55d8b05177e2cba556cfc10392157c20284d5155954b62028588aa57435ca87552982a2545c6935527901a2eea3f0c3ff09aa1f842c48fc113c642a4053450787fe141aa81c3ff0dea04cc283c28321ae3f042c488590a0e0ee2a79c007176629745dd85d310ba221c45254c981fa01f40c2545990321c4444285cd123e14dc2aa854f262e124c2de53eb82060614508807d00e2001c5d98a5d12a6256448f88850ba54fa620284d513c6)) (q (ReplayFast.packedGroup 6 0x8c411781c904ee07c40f9800f087a1aec1bb80e8ac4f1ab411788f72c4b08c40e493a8ac4749b4172841aabc7578c337417ba4da100420d812718860b9462186ad045e017c0bd80dd11ed58867f2857ca4db049c0fe819f02823ba46218be1097249b401f805f045e1ab4b108707050608cc5cf9420ac431c1c2a286cf0dde1c6c5608abb196a23046378dab092a1284a10829f0afa13bc50c8cf9133a08f40f686070d461982936cee9024e067c00780df291907f62098bd309b60d5c1ac82d903fa049c0cf80611f6e003a0fec41317a6136c1ac82d705b207f4621819f1c4a045c936561f925a587633e8d0283fb2f4c26d841306ae0d6416c82d703a62fbc03281fcac3715fc2be844108d2144464a561990b63782b0bc54502c2207438383d7141a31644e58c3b148a508438f825f0af907f624581fc9d9b16247668ff0ac2b248c35688bd046221d40e9561384e609bc0678be8ac231e0c3508cb29c2f1fcc70b4a238b2e06c4511560f924a3a6aa8dc81b2a364c62897d307225d583629381af04e528b615f8a2cac171b4c54e56098a921c2465a84af095a0b92914d2290e41581e0d88212986712b404694c103b630cab02c8110fca20fab01c9250e12206cb00c7f92b0d57fe16983aaabfb06046d3435585de0d52ae4c7a72b911e563ca8352ab7f1fe4adf511ba2361b547238a9d223a211442387f5228557ee26b8356abf316dc5dd55f78b6e1c82a32c12b28c957d60178b5b1bf530e63fc8523187220faaf9c6f312561cf2af8c6e71bf557be029804d07ad57b62a38c06abd7105c0d24c1787ae0f5417a8c16abd30c24af3c9550e913e4e19f834105ea113c0108f92a17f1b6c85f55e5986e20faaf1cc4b2b69578688e8844abbf101c1a955dd908a576c2f24aef8db61fe429690bf0f622bbaaedc9631609576639195d78ff234caaeac1d50419574e25694c1186330c410955d1842239345834c2d8f6612cc616883ea06f1e7481b51359ade44d40c04c6d83ae31b2ae7c2c30745573608290c0ab970b040828bcf23e556de6b58b3aa8ab287c4458944964b2c9448f53a3a746365aa06cbef250a122c1a74fe18afe50342be4dcf8e0e32dc891871f0eaa1de45608bbb1182267414f846b00a21a8c0f64d0f8ff610040939483033d2f36850913685cb571438484b910323f845e68d0f28aa1b6433793b905c9343e7f08bcd1a1e56dc33795cb1b9d56de7f08bcd1a1e19fcadb95cb9dd22f827f0d5c51fc204a43fd81269fc3571440c870909721524a2a86d91fc204aaadbc0af2b8a343c5e6866f0ff610040cf4dcf9b9e101c5e992ab034e19fc0944dcf90324fd4ada42e590321c2436a8dcf0cca199c3e295cb236208d43d3822705ca21126e7c8190e1205740ab95cb0cbe170c40c87090a9232d4adb846b1b9d572e3e2860d14f244e43aa95c98f362eea5e6cd0f179a101c5e981a8979b2064ae28d0f0e1212e49fa88450f3a1d543da93890d5e17045e68a45149a353c61d865f177e180c30f86cf0c8d2f360578549179a1d2494a8ee917c206825e6c7bf0fce4edc5e684011f31571638495c39032561a955c40720df2f4c0cf4d0f90364b7425c8d0f20de4aac40d870928aa1b3c36d86d9238e058409595011fcd519620981a2a8ab1c242a49454a557206c384854925ba4aaca2acbbf224632dc5608ab528ca1d546378c2908d615f448f891d0a221474a2a52ab90364b7438485490daa1b6433781612a02199cac786650b8a171c72387c513be44744bb92ab060d4b763849586a0df343c5e984db10361c2425c854925ba41bc11781d52b6d57060b0829ea8cb1c242a48ac115762ad44608c6f189630a414d857d0afe211448f891d09fa11043aa9464ab6f1c242a491392b0e1c8465a875515822ad44608c6f18520a6c2be891f123a13f4220946588da51563bb87c31a754b766878bd309b6206c38484b90a92561c39087f91582104c4b2816125b9512e20981a8a77f136c4f1822f18ca123c44c874b277d41be39086f120de2ad294ad2d10afe525c2889294a8630bd41788890a81b144c28f9294a61f1efc3a84a7790862114a7a87e514ed3f66470891c9a1f206c38484b90a92343c7ec8b0715f631bc61492d10afe247422084f1252b12546b54fd990361c242a488451fb22b043904fd992ca31bc968857f088212541958d6b09da0f42687c81b0e1212e42a493f510862114ada879d0eaa1d243f387c50f8619bc48e938916a217046d5865e94ef1e743a444b9983a105c20e8423081629dc49889250e121fe42ab881b252a343c3da95b515fa2c1c57d8b051e8223044f689651a9e30a461d91df123e37bc25c8a310d12223c7ec4a31a48e1c6225cca31261e05541d982c1010a0cec1a082f1078612e429483a2a61f26d44cf8557132a0f541af823d261e0a826f7c15b05e625da687cc1d14ee136494a8423082e24943fc89310816107435780af045e075440d85570e1205846f788431a1e264a9c8cd331cdd4a5660e840b084629dc40d8417124a1fe449887092b6d44363da912294ef3074211841714ee1fe43fd910d0ce650c2886cc1d084610742058a77082e1fe43fd929509b24dbc057910d0cde08bc9c88f6b1812074a9c8c12928a94dbe384881b2b5d4a5640d85570d5a1abc37687090f6a211457d906f9852) (q (ReplayFast.packedGroup 6 0x13640bd93a5083607f405787170436131c0df8191022e1ed4249881d1e9e56d41268b071cae52529d2c17b0e2e131c1bb90e1822e0ee2459cc431ca906fe1bb811708020ee20bdc17b0926131c26c88b3005e106c9d281bf21c21b6438294330aca58eaa19c547196d43860938243286506fe0bd84c709b222cc9d281fd037e1c1c01784930a92511c65b86cf0db223f409390e0a88f00bc36b8493196d50ee2a48cb6a74b22cca23500b837e24b2459c17b287622cc0fe84c7274a58f409586732c6a068480592058ce613642a38819092614942bc8a45149633c462595b5240958f60bd84d92876131c249963f0a4a20647bc8b0718de15e471e85370a8e58f2b1fd3a502f6131c093900aa74b22cc375817b09b250ec45981fd098e4e94b1a86790ce658e45838c6f1c7a1594b1e53a5903205ec26c943b0a4a22cc0fe84930a8e15e45228a4b19e2312cad08f792b6a04ac0d092058d5a134c26c93a50e22329c74381d324093d6e7ad8b06ac7b1004b1dc251286958d62008ac91daf3b5c0d355a1ab6a19e2a1dc8b30d5a50eca2254a981ea181c33195a10c5d3d3ea549573103a3d3aa1dc17b116607f426c8493287619e43da87132c5b1524ab8c8192ae5325eab88846916705ec26c84c7092622cc0958127024641dc36c82e5188607c490786fd196e14dc1288e54916705ec64b84d909260b94a1b88b30a8e206c2bf8a4518525854b1688fc9167136424988b30a8e206c2bf8a451852585447f962d8d9e32f2b0ac8c52bc71c1448e55c18a8e32f2a54c5451e9f10048314cb98fce446264bcf4f2952570464b8cb8a95305ec263812709b22c1c5828c6f1876578c2009437033e1c1ca548be0abc7124ca43824304fa0a0c10b81c718861ae490754878a8a15fa65ccf4f024e05ec26c81fd098e13a424994f52b82211c42187b50f3a1d24af186d7024e2074a4394370a3e1c1c65c8d6aa90f2074a439436abc719bc40e8401035157060bd84c71e9e049c0fe87f72b82211440e840106e256eaae0c7b50d5e19bc60482e524593d3e0bd84d909263d3a43bc949166d1dae3f29171108505ee3b5887705ca05ea64bc80f108526e63ce955e82f721dc3b5870710ee1dac0bd86fb83fa12e40df841b10a6152464b880b005e1b6438f8ab518522aec6d58ac118de230455b8ba10e2a247448f88c5110622ec19086fb284258b40b08e3d046e2cec41188ce8df700bc36c841b16c22e945c288730c2a1bec29283bd0d9a03ac4dc5295905e2262743c5452b8121dea2386ad046206ac11781d50ed612e40bd8877287614942a48e3d148e29145d08cf11d0e03ac7c6812a9d0f06840a08e8690ef07f43b584b90d5a08bc0ea817b0cf219cc3da854910321c4443b88450e8e18145838afb18de353c614857f252a197c48f8495163e44362e1889098b72204a2248778a9220643888845160e2bec4608c6f18520a6c6039295123a08dc7b0476b98b61ab4117823103e207cc83b87730ed61d343a78899117e3194230888112451dce20d867d03511dae62d86ad046208bc0f8907710ee05eca1b876b0ee607cc0fe881b0f6a443433995e31886067c20b8547108a2bec614810d2c2a511444186fd123d04362a3881b0f6a2114583896525762bf46128bc30dc61fdc292905111e2041c464810cabc721dc35681fd0022072c01b8713087a13a4a2283bd082e04362a387b51036211457e8b07178630944b28c6f2576151c3da85250dc61fdc775857911e64144435849501ea0432886c1fd0f6a07c483b9437103607cc356817921f2068420b85250282310c1569425108a25dc00881cb0e722bf458382f105e6443421e86cf178630944b287f71dd613a41ea88f320a221ac6cb80c3194121de33c922d00724b923b5c1f30d5a07f43a8889918ca24c449689230a4a22fc42d88770ed6074c005910d0dc61fdc4798b431896303433c94aca21b19cca154eeb8a4a206c2a386e30fee303457e8b07184a2594637934d11e215e446484950942365c84689f312ee38961e880c906d9337e57e8c2511e6216c5d54c5b82f6316c6218eeb1c4a07c40078117033e105ca1b841b103a07cc21e824d06ee03a427481fd0a8e337c3084eeb98b6310c0fe87051dd608c45f786af03e2003c08b9437033e20acad7841a9dd710dc21c8c5b188605ec23095e3221a55bc08b9635049e3bac15b510d8e0a07f43578219056258d409586d92c762064886563b92423a6aaf1c45d03561c1421b843918b6310c0bd81fd0db6578c007956f03e21abc15896350e3203ac0958ab715762e846259639083658c42928272ac7320643da96378fee20f2af1c117170a06840cf841b082e1494af15635a86e067c2b48416ac5715a415b55e3903a151c2be8d1314961b64af14c5b824650dc0bd962b083658c420d819f028200bc36c85470e0a20ac62d5633805e1b649b48920ac6324bc834562f83962fbab15c123286e58bcb158231006e0ef2b17c41702f6048ca1b81fd001658ac118822f2ade00e40f9843d09d2589c2a3881b19be19bc9724cdf8e0a1b6468991230e3e32dc28e879d0f522aec24a8d971896337c4a440c184e609b4060823eac5b151c94a562b83fa1abcb13ce131576588e625926d903a56d20bdcee9024e05ec0d0926d0836589cb118d512c521abc33f86eeac53) (ReplayFast.packedGroup 6 0x499c1044f55820221cc3718273137630d6617821285cf0b9c9484177827e100c017817721ea19dc045946316c230d481e8f551f4e147ca6542e787d605c40b78faf001e0b9c5fc4fa7805e022c7aa84a1087e31dc2c080fd01e229245258c2f13ce367c63d8d950312001c0a0899713b63e9ca47c71324293e9e2178211042607bc2278dfd066e1e8c1844f55894214747184c35811643ec2508bfe906730d4a7e413f8806214c5b08f69080604fc01787051cde2b0463788330a3e4e7c6024833906653f481e413fa1ea3e9c09f4833880604fc01790f528c62d8416d868110661d3c1f483b490670f941da474f88063e941a98373129915be26d9530827f100c0bb885308062d8416d8ce515a221445fc83711ea904ee09d800b027d0efe1df874f106515b62b6843b0add4ade29292b69d1f1ecc747548182ae52a279cca871e7149562089254a77b4ef43794ee38a363b8a9aec00926b94dde3859376a8c7100c42940e581ae039294dd4c92945017602e892e8ab7156c94d545d80ae2be24a1c0851285447e3b1911e9d97101476553d5a93a24ca9d2c3af25614d160069344a68319ac9a04f158cd63c526b4c7a51ad12cbe597893295d3104457453698842587a511c6df14454d2e24995a89f9714b47e55201820652026c2c1011b0945be083949aa2b7148ca4742d18f660b42638c70b18e1283e2a98a0e870f102c1c350e1810e4f52848c47d28c53b263d98ec89fa31c148484f8f8cd64d2a762c5231bfd38fe04e8ea0988b1064b18475b8eb648024d0cb8f13412a7e68e8a9e96e33f440174add8ce6336a45fc679268522e620f8adc8e370ffc8ad46fb880e45ba325c66f0c9517f6762802e89bb2e3c8af4483925e2dc20fec0370bf906fe28f8c44832716643d785ec82ef40f40bd90f5109e02340df84930cfa064c01786d90802214c382871b1582393410881d518de2adc5d0882f16c21acc24188b908b61db443984dd077a05dc292847d01d6063c71f4193a1ea1004429817b032607f445c884f0d6619f20fec12716c210043b683bc837f100442990f50cfa213c0bd81bf1fe505de0bb8549095a14942bd41bf82f6064e441867d0e0a202c427808d21fa12b43908ac1156a393461482111b32075429b94250a920ac20bdc1fd02f61c5c0df8193117e402c7c790f50cfa1c1c37d91009f1f064c20d961d0326106c45f84b91f1e1c1c0b0854510a6202c870835b07aa4d8e7298a0ca1c3064c20d948c9f1f064c45f8707037e1bea45fc17b032600bc20d81bf0e2e045c05081fd02f2310cb18867d21c222fc5c086d92c663e3c0f9821d07720ddc21e8de126d221d27c7c24f1ca92e0612094cd1ca922feb1893632c660904a6682b3170234540e483b906ee10f42448f8f117d4d8eb18936307720ddc21e84891f1e22ea9b1c439086e15a2870c193083656b40bd4ffd8ac64c5a7efc96513da0cec7ef83d09e070d6c5fc4eeb8dfa3c0a5c0c2230d722e02124c1f3048239520c9c19302f609740ce90e10e2d064e086817b03fa02bc3da871706e6206c8be410d82f609740ce81bf0e2e045c3568249292e043449183b906ee064c60ec8751bc1064e21e81f31ff904360bd8249292e09743398193033a02bc0fe87b5012a1c5c03686e30fee3074498872d0a4a2064b1c8afd160e2bec57f8c2518de30a46cf88f111e64d34464810d06e64d8c29b85670af210fc24a8d6b16263bac3a185c510de165c2f44eeb8ace10fc46485370af212546b58b1f1b2e3bac4a488910b32170c2f453638572360c1f881f31ee53bae46485370ace15e448f843f092a1c2c6cb935710d22522086c7b51dd61d0c0864c1d84ba19cc3fb817b037e1ab412494970dc606740fe80af0b2614946068afd184a5864479424984ba1ab40bd819d015e07f43da81bf0e2e045c05084b90492152440c8711108a2c1c57d896518de30a460e8c070afa247c4918bfb11060c8445e4249849223da60ec35b06e620742a2816107a909760bd871704ba092460e817b0e2e045c0fe825d274a4d8ca4b8545015e51740c88fb6a8bb1ab4a5786fd103a0584ada8b0715f625946a783d50cca0d6ca2e54978e2e045c0508c4304825334a0053638e0a05ec05781fd04ba1c5c08b93a5103a56d45828c3b26c602549b78718a88f0af41ad83baa6df1b3c86c536383fa05ec38b8117274a4dbc0574f03903a448a12ecc1d02f602bc0fe87b50e2e045c03693a5288e09742a39363103a56d45838b0518de30ec65194971ad64c0212ec1fd02f601b40578717183a045c9d28f03288e02f487c881d0a4a56d42a38b0715f625946378c290af212542508d6b1b2e286453d8b1f13e60974b1188c706da18341e882f50219588e48e89190d3a50c432983d6a88f144429c96229e0730740bd8717022e4e9405781fd0f6a01b42a29363288e3c0c28896238afa588c52554478a8a1ed4250881d2ae54d8e24a82f126c615fa781cc1d02f61c5c08b93a5015e07f405e8d9713e6151440e81612b6a2c1c57d89651a9e0f541b687d31e05307620b8c1d02f10976a238aff1b3e2bec6a78b0712ca2bf461285250f6a151c95d8ca12c76097432f85e90e16167c345425d8b8a170c3a4825d269958ee6cf87b5292b16842f654478f6a5814a7a95b5102e25229d2c40115913d3e2a3857e837f)))) (q (q (ReplayFast.packedGroup 6 0x24a401786d709b213542498faf007e07c49348e550282361c415802f0dae532438c946715762ad455c85531b5630a4759919f224129f66a78a7caafb181c5d643f98aba086c2c7858909b224d41fc52cd82021fdc966478f98762e421fcc55d0436162426c84d50f6609441fc881b108a2c1c41683ad056e4be40a0818701d60ee41bb8174875b1ecc1d6421b84361e3c4695391924a4882775cb7b1d0256d23c7c41907fe206c128821b0aba3bac97c9391056e050420c83ff08221c143c754cb8db634d2a29ce89030d4e467d786bd275d3dee37794528f1f1b6c97591231b122b0455d879d0f5201c403e832d105a2594625818707a6210c076878e9dd71b0c10d48038fee4e42342cfaf22210ebe7d7906084370ffc208841904a2157428683af06ee086c2c394cb04a2157434286b910051a16128855d1dd61ed43d980b30d5e3dec118800f00721804abe86c10d0a1922abec175056d3bae7758802a99709442ae86cf05061b6c49287b32a62200e15b92f902e90eb637e9138843709442ae850d075e086c36795a90505086e2ae82510a1a0ddc1d683af04350f3635c82828437106491084110f6616341ff8eeb10360adc72092f9299621140a0821b042e003c1e68b07007a20b4abe85b48ff3200c3fc802eab5b04c419045f7805e0ee42fb83b4879b1634910849309aa022cad490ab079a03fc87f43cd81161edc3918c8121562b0455d80ff13da312c20c833f079a56d2ad4c6cf0db623f2ac0c0b900ae0ae2a98c6fd103644e2a8bc429054d53f602b8174a997216412186b4a9531c4c40d93e10d562dacada9261a4c22c1a9f0c92b27c1499ea589267126652a2933c06d299624c439682b71c820504933951722a9532ea5494b18e263902a54c21b0b1951ee4999580a4cf324410e806d09aa55ec34186e728f61fe46ce926729472074a4ec1532a3936763969293056e2c1c0a08d9ca937054c40e87b10a6e3fc4693843f12ee2c1c57f882d12ca3acc0c283d50e0601fc0398220a92f091438994531c823bc47f8545383e24b4a52aca551f1e13541178a5528f608c40d58ecd03e21c4c39d89331032459457e8ba11786309459089e3048a514c86c4b21900614b43718fcb04e22c84319547b92561cec157858c94ab3b3437486e710062954399867724ce20740a9884315fa2c1ca4b8f41105a51ec00b8184a92f2954399926702a619dc40e84d5045e3b3411886bf0e261b9c37488030dd614b436781ab03e22bf45838ba11e822f0c416896504e251ec8dc8637030a52c43b38f6d135e01144e883d705a614dc21f82b703a62d5e005817494ab135411887131d9a1b9c37488030dd614b436781ab16ae1cfc498929315fa2e847a08bc3184a09c4a3d83a70c6e18cc8d98dd7019e13e40128a549e7f14dc2c28ff10ac6117440d8f3f069d3b3626a84111d9951ee26a822f03e21fe41d5852d0dd6278c12290d90e26514e7f88a9f056d499e2b1840509aa162a8b5c7b322d532263918abb18962b044f687b3010e12cc6448845079a0cfa927c837249e09ca8cec6cb050143be317839f0c593fe61068213008607ba1c8c38f072218da7d3c35d0a720f527cfc1f10de238d486c4f5590e6378278dc2f50f420cfa731c7ef0c0a18ca5ebc4930b192f5601781031e39285e21184b91fe2514a0fcc527094216040fc8a2c930b103c68c413f930a04fc20d961c827f26140bb813f087e285c5eb8bd49bd7106c68c4c5b8836213c83e4a178836285c7f8858e930b04fc197898497af128c2a2947a930b26145eac1771346128c77a813e930b05dc4d184a3027e2f5c0a98ce10312112c4c249a3883230120bbc13f02f605dc4d1841909422f5462d8e6311f237ac04586770dd63fe2731c13f02ee268c20c84a102f600bc080851d0b0233f65258c7b1e39316e0bd813f02a6398c5258c5b19f9398e09f8177134610642508f4e98b705ec0bb807100fa04fc0a989a308321284218802f148e29145258c591a9e31ec0c380f1158a27c438288230a8e00bc1e78325065a32dc36786d70c56189c748890110b61da25eac4a11dea1ab24d1c17b027e268c1979068934705ec09f81770942268c46595c0934705dc2508853027e05ec0a98547005e15fc52589a318f655f24d1ca4b18f6291462c817b065e202c818867702a6022c1ea818506b63e7a47cc6eb27bd1e2e4158d98857707c47d74177882a214c5ea843f027e10540bd832f09b600bc0bb8c651bc21e2c15d82db200a0d5c64886810e26316a2fecb511b310aee1a88359091a3c6a0bbc13f082a05ec19790690a8e1ab44658723158231bc2be84410afd04fe201813f02ee0aec42990f50cfa19dc2018b6105b617f447c8b9906e20ed247ccb6105b6100c5c1835906a207fc0148e628bfb100c87a867d16c20b6c2fe87111016054435690ff09b615245c18c6501d6220c8778182857704fc0bb90f50cfa100ca318b6105b60aec2fec06d17ae467215dc177087e518c5b082db027e100c15d871309b64d141a8935b1b360b9e674843c857704fc81e84a302ee43d433e843f0ace100c0178b610e260b9c28e81af1eaa0aec1f783eb1f490aee16d8771005e43d433e81010ace100c7d382bb13462e842fe8272857708240ea82bb0d9623e27d3c1010ace1b8c1de8273006a26ec09b8c2f01ae) (ReplayFast.packedGroup 6 0xf041ee81850bda03ac07f859507fe190c308817487bb2dac039807f2af61014638852d0ff246e48d98bac87831b8c08087f70c6618dc0c2859b0b2e01cc638957c870f163410f873a842f002c2ae8e4125f20504196805d09d21ba4373838702020f0410b858d2442124c26a821f0e7e0f7433b8419081a1edc0458175030a02f44c189e7278d0f7626a832d0f664b3210bc6e70dd2050449982170fee2064036951c878301742ae8e410dce0cb4005838702021ba436781410b12163c26a84d912661ccc3d987f71032211457e8b07178620b431b81850b2a022c97e438780ba1b9c37486cf02820cb42ae84e902da059438b83870b12163c26a84d90e6634340bc80eb1266086e29687f7103a210c57e8afb1e8230946a78c291d1e44d4479870b04350e1e0ca82170b1a087c39f42178b0e1cc4118400b8aba390497c832d00ba10e410b85890b1a55dc4998931070e1b9c3fb81d30d7a002c286835b07ba05d420b8cb10a5a042c9fe43878aba390410b858d0b1201742ae8e4104321ce40ca89331032085cabb81ab25f20cb421c81d300160e1c335817507fe101407f87f9011636721c3c195065a04043fb884315fa2e845e18c25164205d41ff432d80ba157412187130c2e0adc375905d0506085c10c8a9e823b0cb4621827a80bb157402e811d04860cb462188b3056e07c471a83cc865b0484830411d80ba15742748439070e00bc211811d0db249942c4849309aa1c1438c8ab91d660cb462d87b721ca2c6451e88ac865b0e1c02e842324ca10e408e855d0b1200bc36c87050e322adc7a084d509264f2461284e90a5a1fe447987f9005e042c29683a706b61b643828719156e2aec55a8bc3184a36ac61486370b2a0cb21c3c05d070e0f040bd85f7240f1fe440d94ca8c1f157430743c1870e207402e83c1083a43b63d9917ca037233c48b4e4f910e244c87643c1870e157402e84e90b12206c24984d50f66211457e8b0715f62bfc5828ba11e8227b44b28d4f18523acc61d901b115a22ac44483c1067e0ce400b920708a225dc50c80c900822eca1e0c35b0aba0e1c40d83c12c2a393a80dd01b07a20ce42a99207915a22ac2288887122635ac876d13f0e31406e17982f505e2406c6b588ab110e4c0280dd01b115a11342298451068201b40cf80eb0742048c83b812b03e21b64459823304e1406e0a08c4300221c1433386650e3222b445586d510ca1a84aa98e46942f207436d95d9082d212e4628e4e870f157402e840b070e16242c7893509b10cb642d802f0216108c3fc83ab057a086c0b690ed0ee22d8210dc10b0ff20e9c8d9882b1b4e154c1e28e791ca21734333411d925e285a02ec21b023a03fc196805d005e212c15385f702a620743d98e8490971fe41c2460b98764ab21c2c7052b710476196805d005e086c128855d1ef6395408e8385126a13642c48839085214260e38ef8870b3dec72a802f0b1a41a4214817127de3ccc13e411d8aba3dec72a81411c821bf401784e9054e545c37c8b650bee20742c4828105061ecc2499155023a3ccc93b8afd160e2bec01f8f41105a25946a78c29030a2654333866501160e1428688c5122e55544428a5d1426001c15f835f0c160e943fa8a98870b14241c2432d80ba086c128855d09aa0cb47bd85891caa101441c884b0df217dc141811d11a614341c2c3850e9a481a425c32d04a2135402e8f7b0aba39540178589080a2074720821b0ff2210c57e8f4110961ae414180eb1e661b0c030953c90971bf440e81410ff2210c57d8d4f0cce30a4583882d00da029c6488185017a037cac785c70b8a03ec2868ca1118a2c6c48b891d109611cc448483984fa34745f745f78aba4e421fcc2a7080a14b43fc86db2b7e1c8c5a09249156d0cb610d80ff0be20fe202ec2510aba4cd497c82b7065a086c02e84d50b1210149ed81750506037c80d405d84a2157499a92f91c820adc196821b0bee071c10b8219001e16242c68a9f02de10a441c805d050517de128855d266a390497c82b7065a09f414086590bee087c2c483dd20371af428645f7865a094413e821b0aba4cd415b80d5027200440a085f70dae040c54f849309b21c1480d810300e21c1436b87f90e324f2455b8ab917863acc73190710f42472a99ac32d043609442ae83cd0d6a4062934ca7d0cc1361e8cb8d9697931fe42948a11178f505c479484b89aa16242c68935083d1ad60e381390d86036428645f78aba094410d832d27e2071ca2f813901b24cd21bbc2b70de20a0414181c701aa04e2196c21b02061b641bb832d25920a9a196c21b020609442ae832d10960fe678e84d50aba54b21bbc37724ca103410d81031e3a1b6466743778aba0ddc26a841f0b110dde10d82510aba0cb6196884b0a5a040c3fc83ab05860b041d386d90316061c038808b0282032415b83b30dfa296c3908bc90b5e2f1a196c78f1401086e128855d0436163c1fc802f12521b5c19681010bee0ddc35a83b886ef54ec1bb45f7805e040400585f70d6b4b241b84377801e0ddc06a850d0d860ada196c25107f200bc2ae821b0b1e24a42c486b5079a3ebc0f88e55028249a407586fd0dae136426a94670f5a20ac6c394c9030a0cb438c8ac1157625946d583d30cce199441180d12a21361e36b8d86a8cf157410d858904a21ad437e858f07f2)) (q (ReplayFast.packedGroup 6 0x1b6409e80d70e321bf4159497592ea0c6c0ca8929054e206c22e8a3f0ff6210c57d8c2915fa2f0c7a083ad124a002c0f98f9f087a042c36c843f204618cc6f48b35086a22246cc498f8196263a6f4d5e31b3b1f3c4674975863606544948925054e0eb451f845d10361fec4218b0518762bfc7598afd17863d0400588590a6e15342a98d7f0b1210743d989749aff0c6c0ca8929124a0a9c1d68a3f08ba172c40d87fb10862c1461d800b10b235fa4bacf9f02161b645168637143235ac727871912ea16da6bfcbef1e9234360e3824511652c8612088b294ab002c91745cb90361fec4218aff1b3e2c1c4b289ed00da02bc38b8bd31a6a458c86880bd0bda17ac2cd859714aa153450c8d6b1766172c3454a55abde380a22eca3f075a065449482a7124a0c6c0058859082e05e42c48ff108ba3e7c52a8ef088bb05e436c8a550c2e067c83b811703e22fbc22e8ec91745295633f80ae947f065418d870512520a9c40d8925227a065418d83ad0e0a24a4153881b124a192ca71841c88c31c140a98f1d139a25fa1d6c31b075a28fc0ca846112520a9c40d89251f1203fc876841090772c1c416883a947f07cc005884d08792256019933288c30eb40f9800b087a21642c484610392536a230c00b10b2162429b819512520a9c40d846102a62c82230d22306350eb60ca8929054e206c492800b10b2225429b8ff10b0a29541d6846102822c8458388450f6228fa590c82d12ca061c1ea80eb01fe4b6a51fc7b316410eb618d8195112a16147f88929054e206c492800b10b228fc1d68b21992237a45f74461912a3fc4005885905662c8468a84611a1934d63d987b11921343615986cb0d7e23fa590c31b032a22547f889250016216436586bf049e1ac40598bef08c223fa52ac895109a3fc251ec2b30d720a022fbc2a90bed225644a901d112a0ae40a0831b0e0a28f244ac6c5112928fe3d89530912b1bf40ca8929054e249400588591caa050451e85f7087a1ae414186591072453444a874b1f3528f60ca8929054e206c492831b00162164789818701fe1624a718410832b002c42c81950b192346825818a90731b2c3618e40832b3fc40ca846112023fc40ca84611ec506567f89069109a065418d88390dda040436792c90ac520e6005885911a220e411848d186363fc446886b11835234618d9069032a3fc442685630d5e234440d8a3d21da43da51ec0ff1f110e0e36c838291a300bc36c8101259120e618d9069032a3fc4426856300da225c41c8c9111a200bc36c8c9a91a3206c876489798363fc2426c24503924fc2014c029027120e641c802f0db2040485548398ac6183e40d87b122f9065600588590b1a002c42c831b032a1b3c30786ec8c2f0aacb178c428c1f28fc211881b0706105a0cac00b10b228fc211881b06363fc429b841d032a183c05795b515f630a440d87052225183e1188461120106560ca800b10b228fc211881b06363fc420e860f015e1abc3d98845160a30ec41c861703e20aac7cf81a11e9244da30bcbef0c2e072c6214839855e1b0c41c41959fe2002c42c8a3f0636067444b8195055e213411748978016216451f842310360c6c20b86cf0dda0e0e3fd8d34832b06740cd81951fe2105c0058859147e0c6c30b82a5109a55bc118846111f61b1c1c180e8909b066c86b8423083a183c357866f0f663d92307c423103614dc20e95b50d622bec43a8c292c2a23ea18dc31b125641a218dc92b0016216418d8a3f0e26183c33e881d0ce619e420e8417032a066c0ce87b50ff60f0464185371fe21ba457e8b0715f62bfc21f90d70e763d045e1896502161ab481192bb0c2e07546388a0f0c26286436f8a9c8c2f2fbc159846121750c6e389892b0016216418d90f70b1a3fc430b80eb0206161c37990d68c2f24ac00588590b1a0c6c4b0840521ee107c35e861727c120e65f7846111f51e5e053821d049e0aca35ec6ab1922295230bd49b0d59183e374873c8baf526c35543dd8012074a18dc5d71256002c42c858d1fe2158c18d83dd08c21ba448043dd9a2a2fbc1ee86aa8bef072441c45d792560f0418d82b30dd252aa18dc92b1fe241a42b1856103e20a94374831b0e761cf435686ab0432225c82e8587295221342eb88fd12021e5c46891408b0f03ac07f810107cd0f0600588590b19085e3738f8e80bb1b8c3fb86330c0e32845d98d97173a41d2005c05d0e26183c128800a82631b3c3718216806f04c401b8bf8870f1354abd432d8dce085e3398738801701743898141065a01742ae84e91c8207540058217070e24cc498892b10320f040b6816518861c5c00885870d56087c3d88589083a105c6dc852d0ff22bf457f8f411b3e3acc50791b92916467c897458784621ce424984d52b4219e433987b315f62bfc63886e30fee3acc5078e8f26da2a745ce43c180ba15747208217070e24cc40c892b1262002c97c8141065a0f042c4849309aa087c3d98739108a2bf45838aff178620b44f68eb30b0e03ac07f81010cd6022c1a082bd17f2127406f81748b0f1ecc0c2808b0cd61b8c3fb86330c0a472a1e0c05d0aba39040ea92f9065a161c1e082310e72499c07f81012af60ffc33583dd9afe53f21e0c58700ba24cc40c892b12620504196855d0d561cd43d8884515fa2c1c57d8aff1e822f0c612882d1b3e) (q (ReplayFast.packedGroup 6 0x4f436786d70dc61b74499902d0e7619dc0a9882b0dfa022c0c28d3d19da260441686051e823ce48d8432d805e04f419686cf0dae1b8c3898933048a5354a5a432d812a00bc081813d0ff20ab4a0c83c1065a21845e4432d8d5600bc08187f916d61edc70385970b360cb453885eb24be1edc4c189e721a228642e18a9c878300bc08187f928320f044168a03142238ac03e8071030e11740a287ad06661e841d990b90749117684481871572465c759890f1b2d0f0691d802e865b20b44f6818521a2361a156c02f012a04f46228103055a1ab436b819105ff24bc20f8960855b0ab47f8892f00162164782892f001621641568c45012a158c29b802f020604f468a82311bc20a94036885b05fe4174632882b1106054c6f68d9885ff00bc08187f90a5a1b8c0c58e0513010ab649783c083231ab440386ae823b1ab49ef40958016216404a8191023a108c497858a839710742c4411d8322002c42c858d012a05ec0e5813d023a481c49841cb8322002c42c840b0b11066e11f82708323047409e809502f6158c0cd92070321066e04a819b055e002c42c856302f604f408e852d0ff2168c49886ad1036210c0988cde833702540058859033616140e586ad0e2656f20e5c11d027a1b6c04a817b0ff2158c69b8190833702540bd813d0ff2158c0c8881b10862c1461d811d20d22e444984191812a108cb18411d8016216408e8ff1039206447788717022a2a6a0c8c1f1054a504208ec00b0322002c42c819a812b04f408e81cb012a002c42c821d926a16320c8c1f303e210f471a81c92989047604a800b10b216240e5813d03221fdc04a841d082e102c658881b15fa2c1c57d8aff17423d04612896518520474371810b0a5a46e481191b3145a0eac160821d141e154c4ca94c700922eb210ecc53261609c208ec2450239065637590d8832302540ca867321d60ab40c893fb0396065433990eb083a1ecc09e840b103a105c3fc883f160e27b4156806d21a2458c0578afb18522bf461281d51ef6087429691b3065a1bf463891df14350ab60e581950ce643ac20e87b3027a102c40e84170ff220fc583896515fa309457d809500162164373949702d214b48d981a10282264c4ca82ff03aa07cc156843d0e7210fc3558a1918e22a7217fc6730342310c3738bef0e2600e472086c90c85065604a800b10b206547bd819b833634345f7419b81422c8438b4169a26e07c40b482b0832b065404a8a54832b04f40e58a170815025609e81cb0ac6206c2e58095082e066c8b28b0518760654339870525d60bfa0cac095082e172c2b181cb103604f48b28afb18522bf46128f410ff2066c20e8537032a0bfc085852d226a1fb48d98dbd1b310bfea2d8ff0832b025420b85cb0ac6072c40d813d22ca2bec6148b0712ca2bf46128bc315fe10743d9819b1fe214dc33c92bb032a1bac86b41958ff2042c37185c90c26531c50740958b96002c42c8ff108ba10fc2b181cb103614dc09e8095033e03aca3081950fee1b8c2f786790f6220f457e8afb15fe2f0c61486330c6e385c30285971b7a36fc8d889190e1629bc9ab82ff154d0656075881b0ce604ac38286db0ff214b40ca40958b963fc421f85630396206c29b813d00da02bc5e98d352b6a2c1c57d8b0513da30a461d90d1012a19cc3828d9923be221c30b4095839634d45e9806d0ac6206c09e80af2b6a2c1c4f690d115fa309457f85cb03323fc42f780950b9241a439990d6812b2f4c2b181cb103614dc09e80af2b6a2c1c4b285cb0bde4aec3fb8d3500da27b48688afd184a2f0c38b80bd033202542b0800b10b2164c39687330e6a3f7c342813105ea414492981070d7f2ecc5ce45ef827a072c49a90688b97002c42c8ff108ba17bc2e581a68bdf17bc7f8843f0ac6072c40d8537027a105c8b28afb160a30a461d87051b32477c44388890c2f35ac51845ef801621647f8845d0ac6072c40d813d0bde069c3898585083a105c39e873f0f661fe437586e70d7e1aac41f82b315fa2bfc0ea8c25141e17222f7c5630396206c09e806d015e2f4c69a95b515fa2c1c57f8c2513da43442e58585082e40bc37586e70b9314b43fc86e30b9239422e5c1cb1a6a2f4c0368563103604f405795b5160e27b48688afd184a2bfc00588591fe211748758179167e1fdc72886e30a5a172673e888505ea1724553445d82ca1c5c30b41cb88ba158c0e585a3801621644998d4288bb002c42c84230b11072e0058859084649cc0e543ad97a60d640fe8bee839704f40e58705105600bc36b8719156a30a48ef84231b32221444491311ad6295421f8ff08397108c017813d03960c6e52a85371fe210fc36b870510561c6455b8ac115762ad45e18c2512ca36ac61491df1b32247418d8887110a222446386371b2e4d5c2d189488637042441587050dae366444388891cfa14a41c9912107aa012c1e841cb827a00bc36b800b10b2108c62d870510561c6455b8abb156a2ae45e18d1718523acc0e580eb24e6366448e88871112231c2c483bd1fe20b5c21f87b721a6472a0e5cdab10561c1436b86330c6e386430285970b3646c46df8dbd1c1a057c1e490710f3e2b6a0cac719156e17bca17413d8016216418d819512522494153881b075a28fc22e87fb10862c1461d85cb12ea2fbc6bf8ff10b0a185c77881cb033e) (ReplayFast.packedGroup 6 0x16140f980bd087a0ecc5d9843f14ee1c4c1278afd160e2f0c61289650f2e1fdc08086e30c6618dc44a8141132a1fb42a68a18912b206c15b85370fdb1b8c0a9860507ae26547488b9d1ebd0e1e2fb8842842f0ab404a876f103609241c380950ede054c1fc82ad012a1dbc40d813d0052085c3fb81012a391e5e335942a8edf0fe408f800b10b2158c3cb806d0ede4c5a3cbc58502de093c13d476f827a1fe43b7912b05591dbe04a802901fe17de7158b068b0b08bcab785848bdf09ac28c823e87f300a404a813d0db6092408f800b10b21c8c55b8ac1174220b41fc818b030e01b403e8071046206ac139826b0a32031c71443f9812a00a407f83f9055a002c42c881b1ff90fe6014809501f203b407f813d055a092436d87231576312ca7a800b10b22114421879d0fca1d241d980711902052c7fe424980520ab404a813d07f217bc87b85f700da029c05e8c91049224c440d86db17461c8c6408ac11576052c4168c4b0316210c07c87e50c2f2eccae44249812a17dc648806d055a00a409e8d3504ee185c07582488d7b104429b8ff107aa0b5c78142498bde0924342d2c51fe1185e15683f9103617dc03680950d7a1ec49308844849317bc12445f79d9a17be04a82ad07f2047c014813d001621643fc852d01fe17bc117823103aa07cc0d5843d2ade02f430b86bd0bee527c0a98afd160e2bec7a08c25105a0eac8d981850782005c1d98c710d15185e04a802901fe04f429687f9055a1b6c13989bd18f627fc62581871a9a0e9a2fbc11f012a00a407f82ad0d7a1c4c498873b0e7e1a0c37345ef812a00a407f813d0ff20ab41fc806d29450fe6005885902eb158ca96411f855a04f408f8095005205d43d983f90d561b6c5c88c6315822aec3f887e5105a312c42285ef00fa01c42eb80ed23f917be640818b01da03e40a685d7876654121fcc2ad023e05d43d9813d012a00a404583f90ff203fc43c42778db62e4463190ab15822aec3f887e501da03e44168c4b1a2e363442282770bd512fe6cf914887f3002c42c8ffd02ea02541e382ac87bb576c2f543c7903a0e1e0a98eea854b1a6c723419182de0dcc1f841758322002c42c952d0322025401482ad027a05d43558b91156e2b0455d8f41105a312c12487f90a5a03fc8b283a7078e061a0bac11f0d62047c15687b1032204f404a802900162164389949f15fa2c1c57f8f41105a367c7598175087a0e1c21f87f90a5a03fc8dc83ab074e0f0415582a482eb10dc0f98e410572093ca7e817507ba2fba155c07f004a17b2152cbb30442275444482d30eca22920c8c2ad027a047c04a80290ac6206c0c887f901fe210c5828c3b1722175a0c8cff1023e0ab409e800b10b243dc20882d7126a1c4caa480a70f2e037c06a8bf8823f025401482ad027a1ab435786db0e462adc55d8ba11e82309462581911fe2158c40d8d21108656d442287f705ae10449628b41023e029a13bc77f1ad9092600588592af5087607692ec83230ab409e86ad00521b6c04a87231576312c55b8c251e822e84357821d01fe437c690819100da0fe210ec00b10b20ab4abd85890f6a36e41ff4029855a025409e800b10b20a943fc802904ee0aac25f86d7043a09142f781f3043210f480c827d0492163409c88b1112917be80e88190dfa307a25fc2770b9600a21efc68d10be23ca1e6c88726ad0cb6389901c8557002c155843d1ef609dc01482ad012a04f442c85890b1a172c49a88af048a1bbc25f8e550506018432c83de85573dec005885903923bc41968d1d24d509de00588591fe2072415582771ef60cb213bcff10392015c09e82a50ff20ab42b1881b10864b7c5824057848a4172014c095055a0a9409e87f9001621642d1806d00523fc42b1881b039234547bd8103293900a600588590b460a9404a80571ef608540144249848209f406a82b68053091480c827d252203540144057801621642d18d151ff6072421e8057056a003c12480d504ed0ad62fb85a284ef1ae486c40579a2a0ae47208a9f00ae09dc86c42a5812a002c42c82a50b1210441e685cb0b4617bc0ca8ffb0e26560415a419583e206522e5c713203a091410c905c879b002c42c82a50b12104498b8095055a172c40d83cd0d5e022cada8245160e20b430b81f12391185e1228e55203a050435c85ad03090f36152800b10b2168c1e681f10bef015c1228e54879b002c42c82a50bde168c2fb800f048253341e68e408bef09141d745ef82363ebc54f822b03e209d472a45cb855a002c42c82a50b1a24d409e445d9f5e4362152c00b10b20a92156c02f027a002c42c82ad0832164c499809508ba04042c48563005e172691e908888bb0ab420c800b10b21624152cff103920a94155832d848a28f2152c1f1054a453a155c2ab0bed0ab60058859055a158c2068588855b0cb415690c48783052c3b7431b97422f0c61282730c6e46cc479845327650ab6017813d055a0cb420f87f906350cb609e8095005e0f0422e832c8b4708c411781c90b0b07cc21e445d8206054c41587050e322adc5608abb156a3d0441689651b5630a45088185299226540389120865b0254017813d02061fe41e09419065a24cc0a9882b0e261cfc33b808b030a26044bf8f41178631646a78a110c6e38644ca85971c1a28643858a9c87830cb404a802f0206))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xa42058ac9167e05ac71a422b90321fe43d9883d15fa3d045088afb185230945e187110a5a1b8c8d99135075618dc6d3874b058216bc52c895283eb00a42058065001612e418181f509262164274822b126a3aea115c8190ff21ecc41e8aff1d662bec6148afd0e2219e43398b1926da1b346df874b0aaa14a450d41f580ca002c01484b90606102c0fa89350e6a1cb433c87330ce61c542c48fc1039208aa3a5c8190f6620f457d8c2915fa3094388874b123e25646df88890fb91d2e40c87b3107a2bf461287110a9e15543a586890fbb1b7473e474b90321ecc41e8aff1d662bec6148afd184a1d2c3ee891711da221c73c47dd91b2241c452474b90321ecc41e8aff1d66367c57e8c25269a39f48d88b19021e17aa38ac8190ff21ecc41e8afd0d9a2bec6148d4f184a2f0c7a087110a5a04c40858fcb236618dc4648da71c1a166c2aa815d00b907d601481f486072d740148bd309aa01943fc8819001612e449a87350cf219cc9f4822f0f62042c371852d03aa20f457e8afb178630946388ddf0c2639f42e2888506062a92366c5990ffd18563fb87b3103620fc583896515fa0f541eb89950b0a0bcc84682210b4e1ffa254c029082e04ac0d442ed8f6620643fc883f15fa2c1c57d8aff1a9e30a475982ec88ab00a42058ebc85db2594388855702c24aec98c91df12b2247484b83d5132a221473d835f037a19a46e68d5929e616a43ff41bd86be4c1cae3915914ea10d450f8529095206f422a4065801600a425c89ff00ca0bb420b8423090f058438887b31036155c6f7884512ee2c1c57d82f512ca30a41ea85851326256448e835f090b1ecc4678b35158a251450f88630b52338a176c06513fe1fb400580290972164ca9a892b10361ecc73b40658fda00a420e8589147e28f40148bd3083a27fc3f6800b0972019438a82ed17de121c2b884852641121e37895a30a06141414186cd02521f7430a42ed80ca1fb4014800b1dd2107451f8a3d17a627fc243857106b210e4280948d05da4c843a58f2280cb002c51f8a3d00522f4c20e87ed075a121c1ac81fd250a01949904a3f805210743f6892b0b2528f6014800b13fe12e45c787b12149285e4a48a0f966e233a4ffc02913fe2f4c20587ed1d3a002a4ffc02903ea24ac005953509721ecc4ba490f86da27dc59d49098cde3af23f6c4d5001600a425c87ed12121ecc48789758e12206489c490f89aa2424005802909721ecc249892b117e07d4388881924da155c57d8aff18523acc48e88c5273623ea484c00b005222c6a9a8b8f115f108cb0e47ed80161fb45c786e88fdb1b3c26a800b005212e43d987ed0dd1225644288891432298c6ef85d28fdb1c24a1e47e19112246c3e4c7c9123d1dbe36c87fb18c516161b0881107a9025619788d307fe3f0447a402980520254005855f813a49ea26cc23704d1132e0a4814317650fe6492858c85131b3c5ad8c6284971ec4631422ba1ae3ca411540958052002c5c78095065e1c2412585371f82157c26581c905121ac45d88ac12ace230487f89350de23ca47c282808497002c1978029171e02541258859055a4c5a125c00b00520cbc04a8b8f04960fe449a90ff2ace2efc367828301d6556a1fcc24b065e234c2868371055b559c5d84095812a1364014800b065e1c2415683f9262e040c0a8909e87f300a40058709055a39bc55d8c4b171e1fdc19784d90abe3f040e482890d5e0fe44588c0d1e6224221fccc0d16b90ab600580290e122e3c19784d9124a16345ae90ff0abe3f043fd81c907f20a2204ac4d900161bbc04a89250b1a0cbc7e081c910ea42f204ac00b00522e3c04a86ef09b20cbc38482ad0abe3f040e490d7051204cc3fc83f8855b002c0148709065e2e3c04a84d9262e1fe415683f98d5e1ed48cc42ad89b2002c156843728ed0ab6005832f09b24c5c3fc8029171e025437782ad050634ac0e393a91efa0f6e8d6912a855b03ac8959279160d09266fc80df07e5025600586ef09b2242407590d7065e1014a87402980160cbc00580291212027407584d5080a2d7404a87312a55025600580291212027407593e9014e02542af91110dea040c3f04095aad200a6014800b065e4e7c04a892b12621ecc0a888190e22455457e8b0715f62bfc7a0882d1a9e30a47598189030e26a4931807d00e203140038a5d2aaa231ca79915927d6516210bc2c1246902560058029065e4e7c04a8249042e002c127c8191d1238fa124c00b012a0274014832f273e4d042a887b32a51025601480950cd61bd49a14095801600a4197939f1032054487f82170206514a014c00b065e0254a9a8028812b002c0a887b5012a002c197808b16f6260c4c389e7160a047c07582492a061bd486b8fc1049e1fe41ce892b17ae0d02127c8191081092608f800b16f60cbc08182171cd243fa10bc7f70ff624ac87f409580160cbc045809d012a24ac75d90ff081a062c3da897f1306261c6788d4f13ce2c149ec821704921c444d492630b86171c1ed8a79133a1834001823529da555a124c7b5013a022c09e421782a2002a09ec7fb10f10256005809d012a047e3da881922c10256005809d065e00bca9a86e321fe14b40dc81510e2208dc2a789b68053103475d400b87f20ab404a8249023e00a409e800b10b21dbc40d821700da022c03e8071045e) (ReplayFast.packedGroup 6 0x1e1c0d280e100ca1bd432342c7832e00a424391090cf251c408a80dd058e1bd414142c7832e00a42439109022a19e4a3880df077202f403685a715fa2c1c7a089ed12ca0b1a243c0290a6619cc0cc84b9090d14ce014800b017640cc0d28127097204a20cbc81d0052107420b819d032e14cc5498b0705da12e442cc6f50e2b191c38895b285db00a40ce8417083a169c37a859d05da24ac78a45a7903a500a299c029033a105c20e881d00da058450189ed12ca1cd488480bd0e2a0b1e3fd8161103a152c0058557132a4aec2c283d707aa4c1c17a87490f520b1c6418caf0442509c57e8a350212169c2998bc30ed2239c31b47158a96002c37a8557132a16141eb82f50e921ea49d084b30b3b24c4354874089731ed400587fb0e2900a60b0800b005219f43398679103a167420e8417011a1ed43fd8c83160e2bec57f89ed12ca353c6cf84a909721ffe2a587ed0ffe126c6b5454b8a962ee23ffc341067e0b0c16082f11ffe152c6b547ed894e433a2cec0290cfa19e4339800b0b3a1fec3c387b50e2b1c5464147878cfa19e4339800b00cb1854388881d02c21ec403280772a3d1676014867d103a19e43398161024e067c653859d0e22155c30a87b10a0624ac3a5c7330fee0a0c41e8233160e230414e45038016164c2c78ba90992140c85a461589ae54ca2cec127090f121c49892b90771121e09384870b26163c37590c8890f19f40fa892a805300a420b8127035100a6014859d0e9603ac094878702c2002c3d987fb19062bf47a084871256409450885570c29121e3d987fb19062bfc7598afb1a9e12cc0b086eb0e7a1bf441191cb090d1f76161908c8f0f54d42118d028e9700a4005859d0352108c3a587b30e2a349a3a5c0290b3a06a421187b3103a0584005874b12561fe417687110aae32c484b8b0715f62bfca8d8def13da25946a78eb3110a264c1ea86670c2a0d7ca79808122c51d2e375935e8b3b24c4014859d08461cd4354902c8e6b002c93687158aae1ed4046881d02c22c1c57f89ed12ca367c4c9899525760f5c1ea858506be4e84253908d292a08822cec9310b2624c42c7800b16be133428186eb201900a620e81a7035238d403095fb083a06a471a803f0252049c2ab882b0e22058401484dd0ff6210ca8d8b0715f6221c442888912ca353c1eb909329c100a620e81a91c6a00fc094812700160194a9a802880cb155c415871102c21fec3d888432a3625dc5838afb15fe2214444830712ca353c6148eb313b6264c2c28665123a2abc54c8a131b3a12ac5e84029883a340a005c00b0052019445845079d66472a27bc2c10671135673c88ad233e043c6b584b98bda165c34544a98e1a2502115c7cf196506f647988f110c221744a48d97046e13dc14e406580ca002c01484b9037a105c11590ff126a0a84339800b005212e403281bd045643fc49a8417054219e43d8873310321c443fb883d15fa2bec57f8bc31a9e30a46cf84a909aa03ac83b8127007e1b8c82886130b8a2564638829329c113566128bc30052105c032800b0972141c0cf86e302822f8433386650022171c2e186072afa2f94309885f2366098434c44a980161c44032802900da1c5c0cc80bd0a0e0b442f5815d0dc62f0c32885c317ca18b2168c6670b8e170c5f285ec85432b24b1a81170e2d08ae0de881900161c4403280290972155c0b081f517a608ac48e8b511b56312c33385c105420b443fb883d0f6219e492042d1805219cc25442a180ca002c01484b9037a07d426a8417126a164a115c00b02c2155c40c871104562d545a888c11b56199415080cf05390a8600580290972019440c822b16a2312c22a871102c236ac332866716aa259446388c90aae06f420b82a10b420f64177878705a22eec41e8a790e290a864f889f5128a29e43bc96370c1908ae03288c71192002c01484b9037a07d40b0855710321c4498c8959110a22241158a931a9e23044b28afb08aa25243a4899b12aa27dc2ce81ed060e0a841ec80cd06d9167603288c7001600a425c88190e224c64442822b1a9e2bec22a874913ee25244d88ab51526259446088c9037a07d45e981610aae105c01f800520ee0db40d483d905de013c16882a1107a08f43fb92eb0ce508ae005802909722064388806526322224442855712b2231c46481bd03ea058433386650b3a267c3668a0d18b2272c57d822b08aa35640f68bbb0f620a8453c883d019e1c563fb860c8b3b019400580290972231c40c871126323a64442855712b206f40fa8bd309aa105c53287490d161fc43d2845515fa2c1c460822b0ba616743b482bd06b11b364aa89f70b420f6402983068b4303441b644558fe20c0e3d2883c8457002c0b085570e22014414f41f582c2155c40c87110f6637bc4bb8db905ea0bc45838afb12ca353c61483d50cce19948ef8959123a1f3c068836d13e2297c21a8ac5128a174c16285a11ad106f640c800b0e22019401484b90ff207d42ab81611086546c84b8afd160e2bec443888511123d044b28d4f18520f541eb89930cce199448e95ef1cf608ac0de8615142214a43108e8e84570bbc1af8065001600a425c84d5083a2f4c1a7830723f60af44ed8a731532571c2d38d6883eb019400580290972102c0fa8455159203ac181822b09aa2f4c0d3816b17c200cc018940c8607)) (q (ReplayFast.packedGroup 6 0x24b4461817718ca0e2c5be9004a1cb16643b450df8d5a1e5a869d56d1ce243462be85810a7a12946b540d386be034a867c56727e5431601781030372143c5a550bd8d5a27e285dcd9f13ce1e8c8d1833a928704244a150b9820a07e284fcba1212f08fc137466da596144c28f866ca0eb12542bf4b698ff2148c08181872476280e0208a0318de0eac1d385810afa110c00b80c916d141a60179015134541862118c04a097020c8c95019a0c63ec27cec1531f3a36e2800c5471b313f9e5b095a496eb151c5ba8f1c8f2b002416c879526a529d6200812b0cde29d2671c66f0162101c6718c09034616cc89b830d21953f7e09481a09f6310f45cc946c9f3724846f54f978e0a5714a80861f0cc93e160938291033e09048844985924226127beccdf278237b27bdc81928053d96427840f28e13d8e07e90009e970c3404f83569e63203ca6e4f298946125c6b54f238cde04a420381a49e0b125c9054ef1a6722c1a76ecf9722113b661b883e517320d5a766d07715a20c341d883f09d9302c43378a6128c93afe90d94e89c1f1fc47074ebd8b0215fc738853f0a823a3a75dcd810316061c03d8e9d828e2eca747c66f080241f273dc1711bd139c6289851f1ad539a63a4881514ed39460088013031219bc727c0b118865192710c84710861dd47104e2b85b24fb26c0c06f1b0138a640a8e21901e2522707cab71576309462588eb0eae211a703ccdf1bda3816289923297c72df45f14e039e5e26964d287509bef10cc2a18fd29bdb337c2be92270b0137a61fe8fb0999b32bc6664db7886e0c744d24d8785b64e3a51fc9ff01fa03c451f4d7f8e3e3624560806f00f620b465080f1030d2f8e075837b87720ef41bd8be29a8313ec2be8d4107a135a62738b989a9b1e7419f87811089350e3ce8817108934863f993e29a2b10047cb4d0d97423d045e191f3075618dc3b394b699c702c43004cdf892e4bd2659c109230d32c62a3881b1fca15fa63ac0cb1759317e2a39572988b0ee4ad683b4935726ac81e4c1f846614325ebc8191e952f26aeb92ea801b00340b28dba97731b6462f4b9f96be2d6e121900c96830dc44b48d83266e0bbc0a08faf03122fe475f8982827b040c09e4b3f8cbe199c065860c964303143064adb902a549a553c79d1ce12a6e42194f513721f945dd4a7583463e648844a678e121b5c5df9371100636245608abb102620345334a739f3a210a533c143105a312c7d694f51ad9297e208853301620d5c5be830d0ea241dc7d9488188be1db44404a5593fe03bc07d8a3fa32e32840378188947b465c1ea49ff8316061c03d919692831b643fc852d18ea42223eec7ed06821f7419f48af828e2f92162c8251b7a1e7c2e28a9d143e2ce453a860d0c4218643ff85e914e2299c68b882d13da30a45528b29115e497c16288b1829a0612162ca9d13c255f418284af29920d044538653058a3b0c73d8916915f10cc2a184991232229c46c8d9c8fff01cc03f957c8f2701cc9044787a622365a3a5c92d02390c7e18f8523005e040c9bc431f82a600bc18f810125a91cd652595ec863f1cd43a584db063e3ebc0f8809b045e3e24356474b8e6a10540a98089031225fc4c18c7b18b2367c55d8e13125a20ac2a38e21027e35f41eb85130926125c1778a1306ae0d444ed81ff05b2003c01f8a6b060d1cd6075831f005e03f4078841502a602240c48c7b1496260c6cf897f18b220ac2a383d70afe0bbc2348a6b09260d5c1a894eb23f50c7e20a8153005e136c18f88cb1056151c64d870500da39bc1ab8ac105de3b7218fc4db082a24b43568bab18ca4efc053809b04820c7c13e83511db236da2feca5913e916a63d988468ae3042407b8bb2891b13c448e431f891a1e4c18f453381620b6c1ac45038f3a1ea43a444bf87ae13cc1e940e182524c0c8844029801600a45c780e1014912e66d58c4b0cca210c3018b5b0c8d065e390958715762d6c0cb44879576065e6d58fe681c31c1c0b0855701c22e7c86640e182c21c1c40e8557032e0f5417692bb07ae56bca7180e10f524292176c7c70fa6210c3328a911609038617a8557103a058454c8d59162a5384a188dab0bf9029620e80a5016206740148b8f103a002c38380e110060b1e26b9106833b04a433781a8832f3c6450640e18aae1c1c0b0872129e22adc5608abb156a23046d58c29053e0a7433386651046247498c81d709fa033c4428dcd19b2356436888630b5206cc34c40a580522e3c40e800b0e0e05840328721157636acac786670cca17143908ab518522aec68b8ac112ca23042ab891d26320a7c14e87cf03b213f406786cd19b229ec58f8749010618346fb889080cb10745c7913d09ae580c2c94029805254d4457402980ca029420b8735005202940ce841700ca038440e806d02c2002c1768b0713da25943ff87b30dd61672052c0650052002c24391090cf20294a38811501ba09f40e88439086e11642b8858880cb038440e802900da0584005841d012e028c42880b11c6a1c4403280bd083a002c281861501be24ac3d8906d1c1e19cc2e387f7076620f42cd84bf15fd038640e802902c2002c0cb82c7012e028c42880b11c6a1c442ab80e10a06185449587b101be41b43a5867281bf037406f827d17f20b5c0e840e180520b1c0588197012e38d4428800b00cb) (q (ReplayFast.packedGroup 6 0x2343da86f502664c5c69584590356138c2329155160e2bfc72689ed1b3e083c19f948b1bfa386c61e5267a2fa48243fc89310ac6002c0469266a4e703bc0a38184a4cf00bc6068b07105a2b743da8879031203fc932c14124931c4c948523b930e2c14a7a5235905a393498d523382864a3a917c08d1385447e4568025223d401e17890068983158c005931716be13041218de509cd48ae0998d50a2fb454c01787b522f9489e20581a5035200b45f0522180da19c2905c7b1280e2c1c42351bf813a14942588581148e292c5d08c7b2aa246fa903c525096230445238a4b184a312c47991b310ba391c7228e29240d38f67f28e3ca41324c481e4e8183063a0441e52078f3220fa8fec67302da102c0d251879c820ae411981412af209ba89fc7f917423d041379107074d3bfe88485b517c2068a646c4b10f623232724ce3d0a921c4440c8b491489383e24d82f7067d330e9db95652aba1d22627c8451ede2c1c57f80ef105a367c6c6956a863b016c18e4c158fe61e9c63142958a4a2e8414a4b11924a18f2135c6db04d63202468d4fb25e51e3e0638186852b0a54233828a852b1b6c139810104da03b407f80f9052a10c42509331194200fc3c7854729d11e3e36d8d12852b314c27a828b980e1e3c526426b8db60a2c135800b0a4a1c8c55b8ac1174231bc2be800b0a4a09b427a852504e603b404e80f9029a330c060428b985e2ae45c8426b8db6082c1358295189e0a2a135c20b0092084c23586db04d603e408080ed17662b14017800716222e744d78b91132e2adc55d81ef17423094625868904da03043b5843109fa23bc60a8e0f1146175c422426b8416084c23586db11a209ac13980c70a3214ac6294d438016350c3918c81156e2b045d08e4d0416054c153828b813a0a2c1354d4380161b546a18c7f031225fc4c18c59185e084c105846b0d3e44fc6b58eff1c923744027881d097d39260058e49103a2f6277fc709054d350e36a800b02a60a9c04e81431c92062c77f820a994b1fcc3fd82d48043113c0108ca4993b409c34a8c9c95970bcc03a833e95672074005808729ea350cada884510861ecc3fb87e51776461c5658ab2a30f350ca7a88430fca2eec3fb88450f6656d48c3893101c64cfa8f8c519239308dc13751878016021c36d8b9119022b040a2814b105a2ecc07c918695672acc39187210da616da559c6a912621bd455951ad92624cfa8c9d4f51a861d244088a76a30f061c0c58145029655828a7c5750a8614f41a084491b2d0f2e55d8d17158231bc4f68e4d0f6a12b4ac4808d0426530419f844b09d60f2c69842a58ff221e44238c63233203bc5838aff0da620b46cf8d8d0bd655ac152514d811a1ed425695d32982292461789e71b3e084433885ed0bd6008434a85b10d4648aa5f5c3fd05b60d641a88beb00b62c2a386c70d0cc9300e4938c02a2831ab489ac713288944ae50c8c530222181ca1c510789f20334629478b8a8e1e2a2e4c32902061722194c329065e441c20c86d709261c8c55d8ab51b5630a4895806d010e01ec037835905ae3fc42c58177125e127c3829120a2571b5c1948723158220b419791070316444620c849301d6164c2c4892f1fe212cc96251078dae05dc24b8723158220b46378ba71432365c4ff80fd1ec6465c0378c809aaf365c64a8fad232e4a6a5d3c51323e10ca600586d70a8e42245608abb156a20b44b28dab18523c7438281531056326c07e80f11b32199c1eb846d008e1e0c19491fa888f4e147b182ff830e062c0a2879282ef11746ab832f0882111c22182ff02ee355c5d3845d0dae1284251844509260ff48508ae306e61c2438f8ab7174244441dc4ae387fa42845714d5785fe11740bb86d7094a128c0bd87f91aae515a5e7c7112b612e0e5f092aa82ef0bfc0bb845d0882230a123c2470505230e2a488190afa30dc7bc417788ba0bfc25084a50946110c220892d26d20544820817688bb0bfc25084a50946110c220844509262e0c22e892d118605dc3fc9107179e3e32461d369125a40c433b831f1185441e07581030cfa52ca22ec2ff094611742528b830d5a124c2508bd3045e05ec3fb8443088244ac075810b0329117617f87f70926128c25084a517061ab487f843f08ba03ac0809107195220744218afd184a4dbca2b445d8fee110c220845d22570eac7a08afd225544be4c38b052255441e5c1871288bb0bfc3fb8493094612842528b830d5a43fc40c884315fa3094a2b86cf0dc6117287fc09b03e208ba654d21502e232a25c1c44708821b5c8838b829acf00647b64ca982de4ad25c1c2ff0dae1294251844708822e0c0bd87f919512e0e17f86d70882359c17f84a5094611042238443174e128420a86d7088a10fc24990a121122adc5d09111170643fa888c0eb04e63eba87fc567082a2154655868102de15bc5e3c2d9001d2e9e36b87f902062f1c1d542ff8886111c220843f0926002c25584a7174e43fc17f86d7220f1fdc65450ff9fe224c42c590f728f6101420e87f902060eac7a08afd1a352e9e00584a7095610fc2498ba7126243fc7e084050b1543fe00584ab174e129c876c32f083a18525d3c00b0956129c8768b8f0fee1c8c5d39456a0831fe408183ab2082061a876c6d70dc624c45ae832f126202945ae50058d0640ba461c6ad0812) (ReplayFast.packedGroup 6 0x195ca6047618ec222d6079808d1169317e40d8c5e8ec303cc011808d095a00bc3da8cbf267653045248a4b13ce31ec6258671067e2dec42288471a9a007402580bf0f821d846b64cbf804600bc65f80f3095a1ed440c91612ae63d1429e8543073211246664cbf81e6008c04684ad005e1ed465f933b2982292452589e718f6312c338833f16f6211442394f5003a02fc2ebc04b0f82175a65fc0f3004600bc2918133162e30de37a8d50962f147c289808d095a1ed41e5872311d2211c5838aff1c9a27b46cf860d9a620cfa1e5c7b515760f2cac240f3805e03cc306809515bb248c56e4a319036359461b95b48c1b03cc45b8a31004600bc58b87b5103221148b08b0701f603bc3064b179462008c28d850f01163402518c0f3020a04c445bc6f30b63248c08e4131805e008c09886948787022c01780230f6a321c2be804d162e2922098c02f0f6a2064382916104ce448a082c6f9245503ce01780230f6a16c40bd87f9108e2c1c63780f32bda008c017881d0f6a1fe44238b0712ca2bf47a08523020a04c41af815907460f4c1d38323242504c601780230ff2148c082842721d619cc3da87f9108e2c1c63785232b3e20745828c3b15f630a46a7896513da2bf47a085470e0a4aec2bc91df09424c1c6b5833b074628c41e1958e820b04a4011802f0f6a211c5838c6f2b3e109c40e896515fa3d04036810f00f202140cf8579028214e4082835f25060e8a082d307127e32fc1d540f3805e008c3da85b102f61fe44238aff1b3e2bec6a78b0718de2bf47a08ba10a4605b445b86730d5a20646358e530bda17aca4585c3020a03cc62483a7145a1bf40668d55026209c2082c5230ff20412775c341067e15e4160846f18d104162c0857d2596125429e8bb3260e04141d54e538ce61392635c02f1032008c3da884715f6353c5838c6f15fa3d04036810f00f206842bc80eb226e049429b85430a7a0eac0f893071e0e312245bc5b102f6008c01785230f6a1fe44238b0718de2c1461d88b698932af43328bd9819202fc1d34abd818a03441d348b78e0a328c9688a308b6316c404588b5805e1ed47ce45b1a2fa22d42d8802f00461fe4291808b0f6a211c583882d24e631bc43c8d951b924b2a45ac02f0046149434ac7b5103221148b08b0701da03e4306c82d18de365445b45b182661bd415ac6ad21b20a0c0ca8d2b04860724263856705690aae121926e812b1ed490840238016183404a82ab00461bcc49586731579008e45a800b012a12cc306808d005e1ed4383872118922aec55c8d171d66452445680230d2a1d8c22991c2855722d400580950966023401787b51ca631b4a3e8c6b12fe260c62c8c2f13ce367c109834122ae0aac2278fdb0d2a16c45298a59127e32bc8a18bd89ca722d4017800b012a12cc04687b502a206244c18c2f13ce367c835821306820cfc8ab8e1b29160aac7ed8695251923d65968b2b246a394a45ac60d005e0a9c40e800b012a12cc04687b51e8a49b45838aff13da367c7599149115a3f6c012845108531a4c8e140958c1a00bc3da88f5012a22d42144c45a376419c2a548b5805e20744928e770de619cc39e87410d8650b2214c0950c1a249456e88f52c4e00ba04ac02f11ea1834492800b012a10a48858c04812b18344928c450de625ec60d88fd012a3fc4389873b116a1632622c00b11ea00bc40e8a41811a1ed4ad795b51dd6458457f8b05029605146cf8c3b0bda17ac391801f0d360ecca0548f58c1a249447a90fc8ab7102c492812b0ab523d6306802f054e002c04687b5148202740c5897f1306261c6788c2f13ce367c582911f0de623d43f6815127b22064388884105d233442f6875f1292365c11b854f053923d6492890107fe306c6228fc106e223d2520c60d124a2904005511f8c1a00bc153922f0015293e07d84ca94831be4449c90111fa1e063658a4e8ab70ef4831855b11e91836005808d005e1ed43c0860d096636e440e8aff1e8a367c75991491bfa447a306c02f0f0245f43da893114822b74014881d02c21c442ab926d12ee2c1c57d88c112ca353c614829d07aa12a45e79319046a0bb430688932861442ea3e8987160a49b2520c02f078e1e024f4c6f524551e068be800b011a00bc3da8a4109661e0493c840b0ce6002c09581a9034a02ec88595f08f03002c52084b3005e27a48be808d0f6a1e0491987f90b5255345838aff01f620b472689ed1d66445c10987ed26da499e4c881c48f0300bc25987b5013a3aa4aa68f7127ba260c3f287f10f0230bc6cf8eb3177647148ab88ad14b24862919c02f001612cc04687b50dea04cc69581ab0426269c63d8d1703162dec6c6923322ad29068be893121fa27a452087f924cd4a160d5905ca4cf00bc3da884723fb2c1c7dac82d1f6929068be920893d345f42b189e90ce6102c0b691fd1b4644dc095812500b2016c73388b314820fc24f4c00b24ce12cc017808d0f6a27a493cc7f90b522c1c57f89ed1b3e3acc19f916b0bda17ac82988ab26da29ac2d8805308ee294c4ec830893d3002c93384b3005e45f404687b524f227a44d38b291686084c8d591c520a622ac25987b5110a20647a2916105aa098413189cf269a29424f4c4b3011a1ed463d8c4b13d2345c7548d8d0b522114a7a8341055603b43f285d6a4f300bc00584b30ac6)))) (q (q (ReplayFast.packedGroup 6 0xaac2ba8441005e00744698511192a11b440c8d991e322d4a469c44109261be40a78f0f0392091414181330a1e3254232843d11a650b2155c441005e148c29285130556022424b8f291b2e286407981192239182e58286ff0c150aae099801d192a49ac23281c9055610f251ac497088232bc2d48a35276e14d2680c13311a116a624b84411e5232bc3a48a350fea14d2214c8cf223a2cda1eec7932b91053e37c90ff25a504663f29239101a34ca079c0bf0e461c8447492470d360f7442340bf95822aec4168d170312062c6c685ed017e007c5d940238a9216a4693401d803a008c07984af005e1ed4b16401d804603cc257802f023249b45838c6f0b0200bc01180f3023249b457f8eb31b3e20740a784af0f6a00740468f45115a45242248765004a10a200ec02f003a008c079811924da2bfc759814f095e1ed468086f30ce643ac213812b0c8e22b43638eeb90b623fa680c02f004603cc08c926d160a30ec57f8eb3160e31bc25787b5115a113440e95731faa1c8c651853918d71a3c50d4119804603cc257802f0f6a31ac08c801d02da008c07984af005e1ed4680867321d610046938b0715fe27b46378d9f0af214dc775802301e612bc01787b500da3ed2775c67302d20682680c119004603cc257802f0f6a142e2c08a49149629347598c4b1876142a08cc01d004603cc257802f0f6a0464635c08d1a4e20645838aff1e8a27b46cf8eb3067e386ca459149115a1c0c1848025251648625bdc819095e1ed45bd853d2ae52dee04687b51a4e20645838aff1e8a39344f68d9f0892183208cc1190ebf148434ad1770caf04a46a84119825650dc68a8716803b00bc1e38023005e03cc00e8657023232343af914c8caf00bc3da802301e612bc045801d0cae053c34a9155160e2bfc41689ed18de367c5bd92731dd52dee3798d008caf195c2c0401d805e03cc00e8a4b1896455200ec02f004603cc2579155160e20b44f6808b0f6a0d0440c857f1ede36545bd914f003a02fc65041e388de11cc19f93d11155053e01180f3095e00bc3da81e318d6053c6dc85450b5338bc583414f829e45f433981e3004600bc07985a9025610043738ac9011a37fc5248d9f1bf616548a445a983c6008c07984af005e1fe47ad85a898d7008c635802f03c603cc2578f078f6a3c1a635c14f22fa19cc0f18023005e03cc0b68c6b191a1fe40958401034931ae0a7917d0ce6078c01180f3095e00bc87584010ff216a45838c6f0af214dc0b4802f004603cc0a7917d0ce643ac20087f90b522c1c4f687b5095e05b46358aff1b3e31bc0f181a11f6b1c5c05e8eeb9dd617aa635c1e30ff2053c8be867318d53c1e6dc8b0718de151c2bc4eb582da50dc5c08716958f484401741e3829e008c07984af005e1ed429185250a26147c0958ac703c619cc37a8d2b05ee05846dc8545103a25dc57d8aff05e2353c7598a1909521d869b68a9c85ef10040d481a500562f820f1c7b50e0e1d848cc414f804603cc017808b1d6a0bdc0f1814f1ce2144c28f8d97026205444078815031248ec3a44eb5804603cc0178ac703c534060998cbe83c7022c25787b5250237fc5248a4b13ce31ec6258341067e2dec2d494f51a9a007402580bf03c52b1e011802f01e6148c2928133158e30da65fcd2b21b207240b8948e958f1ed43b085a918c62bfc4738eb317291d8647288e9172a3ad439143c3958e2022079c761078603cc0118cbf160e31bc6808e539b5e15248964daf8ce6504a680c3c301e6008cb04802e997f00bc3da8d26993b170c2e288908ec31d84079802f00461ed458bc549103222d6aba857c8ec30f0c079802f00461ed4291817b095a58b21e1c761160e0f0a3b0cfb501e50f0e45a876101e600bc01187b5108a211c3e0808b0a924ffc4098c8716e20f0c0a193e5276922d6017802301e6022c3b087b5116a2c1c69348b5905a31bc0c5854116e2146c28791171b2d15062a0907490670e7c5b8476181e6022c01780230f6a0bdc3b0809d0a4a062c43c8e2d18ee261c3f287f10a7612845828d6b1cd11d86017802301e6022c17b8761029f47840a78545130e321c5828e7123251d8607991fd116a00bc01180f305ee022c3da884729ea1d843f2853b02a239a40c488331ad522d6017802301e60bdc3da8e7123fa00bc42394f50fca39a23b0c02f00461ed442387e50ff253d417b808b190e15f47168143029229246a389e7003a007c19d90bb2bd104c64ef808b0f6a21148b08b0715fe20b44f6813116f50bde04587b50a8212542bf8d7d1492292c4f38c7b18960d0419f8b7b108e53d46a6801d05ee050c0f141318292501400e801f067642ec18440f3804600bc0798131193a008c0798761005e20e63da85252982175e6d78a4a826322d4017802301e61d842eb808d095a1ed409886f31246306c47e8567103220e442281d52ba1175e04684ad0f6a149499d94c101da03e45248a4b13ce31ec625833f16f6211442394f50bad1d860798023005e1d8458b8c9d95ba0f2c7094b17804603cc01787b5162e49b45838aff1c9a31bc6cf808d1bfa12b4a6082130bda147c64e4b1780461d8409480f3011a12b401787b502da2c5c33981a5103210044228f450a460afc5838aff13da31bc6cf833f0af214f42a18d9713be17ac2e285c706112c5e04687b5162e) (ReplayFast.packedGroup 6 0x62c9398dc91c0d470e37a92d3013607c4779914c94e702240a9881d14e5462687f92a8a2fb234c8b0c7f922c10a1614288f2823304643a45161805e30c638295c2981f12c46188580916b151c40d88b4803f21147b78aff003e303a8a8c7a70f361f947eccf290e911d7e38288192422384cac387a70f362b043f2874918de0aae2be85810a7a3ca2079c01d005e03cc155841d12c21d7c153892b0c1f183c4924fb59fe234ce6218589069a067a3afc75f003a03cc155841d12c200bc296907b0ce624d43af80f3003a0aac296812b083a135c92c475f81e60aac00e841d005e04a42c382870ce61d7c37c82a98506090412188511752067c15485888ebf1a5440e841d12c21fe44218afb160a30a461d893509ae162438285371fb21c6234ac00b0ac605d46858ba9097a2144121800c855703cc00e82ab0ce61d7c83d42ab81e6007401786950a221474290841302563e546218d33055641ba699c52108263e54621812b19ba2de4a7490631f664bcc04b830d087a1d443c681f700d51a56079801d0d2a161e09484130b0e067c0518851048209f41de82d703a22f4a2c3c4130ac33e5462142ab9dea151c24b8d3284cf025c6f440f3805e03cc15582670ac21ec47da82a70b0e41d60a9881d1d093ed6079800b0ac200bc3d882ab01120074296851918ae206c7b7884504c203b407c8b07105a39349c2821319072ecc50a4c5782ea542c5d4871b02e205bc585800f05b212722b0c0f304ce002c1558089003a00bc26b893102ea43dc2c68153103a149c07f8537031241d4682898112fe260c58383951e8231646178c832b320f5c23484750421099e079800b0556022401785610f62315c1538ba31036099c7b74c57805e15843d880f300160aac04482768d1b158c75f463d81fe054c7548c8118fe261c37f8b0522351586079800b05560074017868d0ac2073c07f8ea918f6261c55d8b050e461c84380911a839f249400584110c7a3e547f881cf18ad15865c88c7d0ac11a36079801d09ae002c155802f054e158c202852d2a160d5c1a881ff05b2003c733817122a11586044826b04c23aa2155c0f30ac20a9401782ab0d1a002c3d88089003a206c4228b0715fe20b44b28d9f0bd6054c83a92731c36171c0c2855301f60e4c8fd83d28d1b1bd400e841102660a0c1218ba924b10aae01780f30ac20a9400587b101123ed41558abb0e461c843d8808910361c0462788451c8e2bfc3468d9f22ad3ed600e841102664914208800b0b1249545d48c2f04862ae4ac58282854b002c01787b1011200741538b5d080a05d42498ba90992090c88287f9054a4a4c37a8b0705060a047268f3303563ed40ea820ea20b04cc1b8827d006e07422b0c0f30016022400e802f09ae05d440d815325de24c44f486f50b1a14dc2b0855d20ea2c1c42187f91ac541d60a9882d12ca06141c982e286170fe418585611ac53dae3598f6a94ab1fe440d88432b0e2c1c5828701105a30ec52a91890e453d3e00e84d70822495a079c02f22c2147407987b123863d3c7ce8db9160e20b46378f1d1faa03b43c98d709e9f148400e94e91ad305c418683fd20ea4282079d1610a4a03cc379801d1246441460d88fd0e2647f4044917d1ad2054c0c48c7b14963d3a6b4c52129d20ff42b39213061a05c46b4517d81e6458429286f312461c4c8fe808911fa306c882802f003a124c9098153103a3e740c4917d1d11484e29094e907fa159c18681712436139c3eb843d06261d428fec6ad0e75470e25887b10112349c40c8b0715fe55cc4168e4d1b3e36541088dfd1ce5464e1229284a2fb02242208575092e341427687c72b2d45868e19161011200bc40c917d0a36143c8fe91931b2d47f62a18cdf1afa292c1cf9518a38745840178441092e45f42878d971032464e3058987160a21149db911ca2fb03cc4f4516181e61bd4017801d25a6026c0f88ef3223e1ec48a68db9160e20b49938d50a29b07c465f85671f6a172c13a8228a23f136c35690fea2170914a0050bb9e3200ba83ac4cf029e3f6e2b384e699ff13ac66643fb8896113467f42ab98f6312c0c5839f108d03ce0178f1901e5053e26184cf087903ce079814f07f6022438282ab1c2631fc6b88ac1028e05347268ceba38a2eca1fdc14f01e6007426d85210a3a144429283fb29cd053e079801d19d6053c044801b805e20643828e132b0e31fc5608147029a20b4726818b04260e7c00d8d46829f1be426d8f0f029e072410c8245050603ac7998b751f6b159c0b88e5499d7148c469c245026649ba1fdc02f0a8e206c2bf9573148a292c3d3879b18b230a4625884307861f1c3e183d1123a2464380847719d50aae044854319be35f465a8cbd1492292c3808c2f18f6084410983fb0312012400d941a81e700bc00e849305561ec4258849901e635c44698f9d1b721e4c58380ed1e75234e29094e681e703cc15584b10926234a78cc7b12421182e6ca92712ad503ce01782ab0f62126425884410926148c2898e71143203cc3c980bd1e3220746dc860b22713c6600e8ae29b1b0ff485048d3803a1ac40a748179022205c3a442ab8aea110401788d3092e0aac2888d339b2e206438292111c26561c88e8ab50f863172155c8d3055600bc51ac57510321c149088e132b0e1e6c55d8ab5189630a42468a3491a7)) (q (ReplayFast.packedGroup 6 0x232448c4587805e161c0e7881d0ff2210c5828c3b15f630a46a787050f161a1c70f87a70f36231c5dd871914f21b4cb088b3e8ebf07249354687805e073c07988b48b0f00bc0e7801f01e600740bd86870f4e1e6c2c386db17222adc5608abb184a31bc625876b174e3f642c04735882647bc0cf4687903a36e489c8b07160a1bfc6378c3b174e16043918f29248d073e00f801d080e073c1854119823253a41dc8ed924350c2e3398da3050e025c89b4275803a007c2038d5309b62f320e7c02f003e03cc00e875f02f6354c3fc83850251007e0178275003e1ec46dc81cf001609d4044883a803f00bc13a81cf0016022400f801d09ae24c487b8153103a06244c38b0510861fe4379830a84eb073c005801d003e162c01787b104ea349c583882d1d5203fc62b458b880a158c26b89310b1509de3d882768b630074a74436b8fe2411a17fc845108e3cc440a87f11775073e01781cf0f6209d407982779a4e2c1c4168c6f1b2a15f42c0956d0a7a12946cb8a19043a061c0a39310839f03cc00f8275039e09dc37985b101124d4213bc02f0e6a31ec625827706d657243f2911884ef4e1410e82fe839f09d4017801f01e6073c13b80ff2566062c71684671302261c7a08b0509221fe43fa853d116e1a1c251863d9c52365a248c4671086211c1d383ab0f9a13cc221959684ef073c01780f3003a0ff46608baf1032159c13b8c771c5a3dbc2498497094614f43d3879b17d6365c4a487bf0ea22df41a8835705b202dc733817106264a9213bc01d175e159c0178cc107fa03ac8318b99087a33a4a8682d91f6202dc02c8171092109ae4168c6f1b2a2ecc70341cf84ea007c079802f011220640e780ff04c61fe48a042639e1e210a0e7c08919810466a7d8566803f00bc13a81190f1e073c00580890f6209dc40d8ba3228a211400f8263160e350c72691aa839f00bc3c781190016022413a80f3003a09ac31e81ce84d7022436d8b9104d6320455b8abb035a052c0a28c2518962ecc3b58d908f1f046413a802f00160a9c07986db17222adc5d080b51576345c6258ac1105a3094044826b19021dac6ca81b1028e2ecc6508e472b9237f208cc275023203fc3c7802f02a63c744bf8c7b130e353c55d8b050e46563c88d41198f1e09d407981190a8e15f46438e2d149a052c0a280f918760ecc3908701260104663c7811904ea03cc03f802f0a8e22d440d857d0f4e1e6c5228a4b149a31646258c3b10861c8c39083c30daa1c043e38a3d1c8d1e3e85d827501e61e3c72b80891d5231dc716898118f6125c251853d17422aec50c91a12bed395e3c7808904ea03cc07680f90e0a384c63f8ac1029a31bc5d98dec975f13445f58e028f1f00bc13a80f3003a330407f875b2566062c71684671302261c29e8ba11e822c1464a93b7088611141d08269019a26ca3adc0ff00e601fc5d7875b2b924edc3f48f0e8eb701fc07f87930f1e1b542db8721156e2b047a0882d18de061c2c0857d0192119c29e875b07412ebe07f8baf1cae211c787c9e9160d2ebe42291390e022eba72bc7e90fea03fc4098e290e922eec51783b30f1e1b542db8721156e2b045d08f41105a31bc0c385810afa031c064846704d20e8422784ba8f1f1c8c55b8ac1174220b43c7826e975f03fc57e8b0717423d044168c6f030e16042be84670a7a32542218445074209cc0648bae998300741fe8e2b0136029c585816f06e656448318cc09c570ff426d8d8d1616337480c4d91ab920daa627cb0b29f629561fe92f31c560ef2142c273037e0a1208cc275005e04649b58a5482331b6c3d88b9118c62b0455d87f118de312c86995650231295601780f304ea24ec6278a54852b111414a4c4f81122e441358ac1105a31bc75480ad0b01295613a801d09b64b0ca7349e9905a280c0c342a5961653ea13ac01d005e09d4005808914aa0a94153892b21ee206c0a989e90f622114583882d030a09145b249e984ea295437a82a50e6e002a152c02f054a206c52a86f504ea002c04489e90ff2054c4218b07105a0614539c0eb1aa12956017827514aa0a9c826800a94ab00bc15282750016007452a90f7126a3d3a152c275003a0a940bac4d702e9224e044815319c23e7464381890f4e1e6c29c89871e522c1479887488d0f31ec4c38a4b160a0aac42193b7108a1fd43cd874884eb00bc6278d9101121a1c6c8827514e6224a6c8cc4f04ea29cc37c802f01e600746a892d302a603ac099803f223e1ec46dc8b07105a2594637925f00fe151c40e83d70af20b8c2349582989f09d453986f901e600748e18089189e12c46078d9118ed313e00e91c311271be439bc92311251a1e3d88f9c84eb09d404490130d0d09d6343802f14e64e54075827508571ec483a4275805e1a1c5399395026610ac07586f925a607c4079801d1e1e136c13a945d02a6395c2dc4687805e29cc37c80f3003a45f434387051032384cac38ac118de1fa43fa80890afa160466f82ab0a7a128c3a48d9710261e6c62746878df20074017813307fa0ef43438736a2fb46049694a73805e234c3fc921914e600bc4699219085645f437a87f901e600746a892d302a62074075809b22ca2bf45838f4112ca31bc1d582bd0a8e0f5c2bc82ef09260d3a90cd17d11a600bc00e91c3242702243fc881910862c1c4168c6f1b2a) (q (ReplayFast.packedGroup 6 0x211457d8d4f10b135d63d88521162d350e3d887070e42466489c8ac10fea31bc714927c9983104c66e9063087a33a424984b117a60d5a63ec09b02560074209802f01ba1ec400f83b906b631f40b085451cd531f604d8c0f803a2fae2098f95025634545f08851033d2cfe209849309622f4c5c1800905b2071ca0647c18a92206448f891d23c6115499542759fca45b206ec09b003e2cfc01787c1103a15140b080dd04ea1bcc4918beb0afa22d45228a4b0f4e31646a78c4b0b0a0b8c5e78a0f14f2571a5f5c6730a4204a49af4b3f805e1f0440e80dd2406007a3e0c09b003e1f0401780dd003a152440c871104ea1bcc49180f30a4215f45228a359852444a13ac7110a920b9413a8521146a32d23e0c0dd0ff21f0202ac1d700ee171c02a48e382ba2eca3e0c09b003e007401788192b8a38f4079c12901e5185e017879b003e1c4488e95c9163629e444885c3167d03ce33986fa81bb026c079801f0a8a037400f816102560074209802f07723e541ad82e3141a30ec5d886730de6248c9c98dfa81bb026c01780f3103a007c2a2816102f604ac00e841301ba15f45228a4b18b2312c171884306b656ea188c711179e477c2d040dd813600bc40e801f0a8a149428980dd0e0e39dc65a91512b0d037633986f5050606a40d280dd206503ce04d812b003a104c5d79063173210f45f58ce92a1a0b6420990631732345442883108137238c04d801f01e61f04583882d18de501c8fb80fb01de185a3e0c0f311c600bc04d87b1003e557442288470f82054440a8adb129247dc5258c7b24e21e4c0c440f391c603cc017809b0f62007c28d850f179a2c1caae8845108e1f044198151102a061c4a48c7b1b2e292c9264bcd8a1e146c4168c6f249a365c50c9117234a1e4a5d1c4cb030d238e079809b003e2dc4017883b8f6205440c38987160a349a3bfc4cf24fd03ce017809b0f62007c07985230ff2482c42380fb01de2c1c4168c6f23ee185e6508073222d16c63d88089096216c45388b07165a455c2f58845108e2e5c4558bd10d421dfc3f288e50ed6238c4a48c0f237e39b22d8c4b1105a3934637818904220a4ca5f40f381e600bc04d87b1162e007a079c5250266007c0a8802f01361ec42a487111a4e03cc58386f511824cba26cce471b2e06c426c41698e8647ea04dc02f003e038c2d88169005e007c072809b01122b7441983da81cb152441d409b803a136c2d88169003e054438893bd0a924eb430b89230d5a2d9404d80a71e660a0c072890096cb0544117823103aa071c745962513922d9478b4aef8996283a51ec4cb031120ee2be8a3d14961fd43f48c4b1076283e5dd95c92abd185e00f93f515de16c40b4802f003e00749db8a0f130e06240c58143029220cc07d8617108d283e9db87090a1e146c2a48b53149a15fc64a846d123e246c5078429108d283e3fa8e29141d2bbe00f93f500fe01cc00f87090b62143c28d802f003a4edc57788470f4e57245d98bb101de30ec5274aef805e16c49db807f003e1c24287851b02d2007441987f51aea293e2a48b53149a15fc64a846d08d6247c4098bbb099635ec0c345b182d2007c5b8802f0b62293c56ec151030e31ec525897f1852353c6788b4b0a921c4440c8e8b24c615fc48e891f0b8a11042789492949f007426d8d8c82d300bc00f81690a461fe451ec5490afa292c62593b7108e572441dc83b27fe293c643483b80fe1e4c26580ef0b71195e29d857c82d300bc00f81690112183e0a8818912fe30a42a4871110320f6c64388df1239161e2688edb06b22df416f87508a1731f4754430b826653ea155c4db03fb0ff48508de882d30074a7240f38e0e571458b881911d2448a00fc0f3003a007c20e830b005e05a4153860f12c105a6079801d003e1074185802f1e32007c017801d01e605d440e841d06161c14b00801d01e600bc0ba881d02d2073e26b92c51fe255ea0b4c01d003e03cc20e830b001600bc075812b15de04a2079c01f01e6007401781cf03fa2b7418587b1080e151c40d8845160e31bc2bc84b1055605a40fe801d003e0c2c079802f039e2b7420386730a8e206c3d88845160e31bc2bc84b117a612943698aff1b3e259483d850b03410aae00e801f039e07f456e830b01e600bc20386730a8e206c3d88845160e31bc2bc84b117a60aac25286d315fe367c4b2907b0a16068489b812503e2424499e94008a170504621899307aa0f5c0088a1906be2ecc2e380450bd50aae379865683fb03cc01781fd05561ec441d42ab83fa03cc01782758e0a20649088e132b0e1e9c3cd8ac115762ad46378dab1852337c1558b1f0e921f0c3e28917221a197a0fec02f039e03cc13a87b103fa20744228b07160a31bc61d92430b0d07f601782750f62007400f8bd301e6101c6a9913702520c340f8850b09262fdc0fe834e84eb03cc7f182748b0f007c37c8656811f20746cb8a1912e22a742e185eb2bba00640478bb3008a0f5a0e7c01f0b0e19cc01781cf116f24dc66d4587805e073c3d880f30b0e20ee258850a8f1f01dc85b447388e64e8a2c3c1cf005e1ec400f80f3003a161c6a98db9160e2c146378c3b242d1dae43084a5172d1b4e24c959c811f010400c808e8b0f00bc09595bf0251073e017801f01e600740e7881d0b0e19cc83d87f910864eac58346879122) (ReplayFast.packedGroup 6 0x373c639927b11d220ca00dc01d00361aa408c44e5803a19ac9a34387803a46b200fc7f91032007c1c34295803a0a52151c01d0cd60ff47a58b0b1f550a5633584e4823300743cb409b803a437a00dc01b0daa006c005802f054e026c40581190ff2210cac38b07160a1bfc4168c3b24e2360454d86748233006c005802f054e046414a8b9115822aec4168c4b05450a561ff8563003a542cafd81918322253208cc3ff00163ff42668b5f0486441200dc11902da006c04d880b052a28142908705003a19bc01795870e4248443f48ac118de160403284930162101c7a58ac6852b046400d86f90c2d046600d88270df219ca00dc01b02da007453a40c796822eba00dc02f0136202c00e8705018e44e47098c310eaa2b046378cdf02322b9457b8e071bda20246b8874700361ef208cc0c71c262b044168d811d7603ac10e801b07fa0074a74809f0231031e382802f0136202c063864b0a4a1b6c9758d13156e2ebc29e85431e9a0a5464a464b805e026c40581b30c96384c5d7cac1157631bc62592d114ed192e0d98705005e026c4058b410e3e1b3c3254b418a3e144c5608abb18de312c53b8fe10a8635aa36ac40b0549026e04d802f0daa167e2cf82a68dab026c36a8827140a148479e816d003a19bca60857d0162101c29b921b158f44dc0d14a05904e05b400e866f02523f7c7919109048212b43828a0505052a6e03d80fb031526ce5e08722904f384c560882d18de49c46c08f7d1b923aea36ac09b0df21b523afd271030e05347b646f9803a1abc37c875f0cde05b405781a1226e07c411784d31d551d7e0178521158e03fc3af8c7b130e292c58293b700c91d7e40c8f5d0316140c3f482628df3007435786f902da338a37cc5f101fe00bc40c8521003a49c40c3818b029a3db41318015002e1fa437c8ab71c251be65d08f4104d20e8427c89b28dab19cc04d46b7a7ca3cc47344673a2c21be4325d38125a5185e00e866f015e04a40b681a08b3f20643fc91c1108506ce00e86af09b6462204dc02f01360ffc152859f00160a9c7098ac1157620b462581b302e205bc00782a309ae542c16c950c8b3f0ffc2b1800b1ffa124c26b8b5f010e2d020d9c09b001600bc1ff82a51c262aec6258ac1105a158c15381b305461302152c01d0c950a8e40c80871b022a6c10e818a83670ff4979921b0549041632e87208137026c7098ac1105a39346378105036605c40b682a329d106ce082809b1c262b046378e4d105a00740d98a75054712b404394c1042609840c541b3975e4bca082c09b003a3a3c00d8e7b1a01006e7098ac118de12b4043801b2981026e382802f1032007435780c7013605c40b78b0b0166003c08286db0a4a0e1497591230fca2b046278c6f00c904168c581c70545031e00e8105018e324471540c7805e1c1440c958702f62b1c017879d0f521c1440c83c30f8a1f0c06386d51c262aec55a8dab1852197c48b891d0d42150c89940c7805e1c1440c801d0e3e031c55d8ab51b5630a43328917123a053435085432305031e382802f10321c7c8918abb0f521e746d58c4b0cbe210c3e283c2813700bc0bd87051032007404d80eb02662c2c7c58525070a4bac01f91230fca2adc5608ba1105a31bc13782730316061c03280c71f9d026e04d875f242a037637791da813700bc38288190db614941c292eb22461f945608c6f11a201969688502803f148c3fc8262803b007406e809b0016007c19786b70365007604d806501ba007c00e90ec8367026c0d9806512561bcc339874080cb026c00f802f0b3e037400e832f10361c2403240dd8136007420280dd18fa00bc00f861717622aec625882681bb007404d80dd03662ab64958b5c90532ab413446178366026c005801d080a2c447b58fc08367303c00f861702c200bc40e859f0366459457d8d4f0952026c00e80a50ff214b457e8c2523663d048dc8b0712ca155c5e785851051185e04d801d181e107430b8c7d8ce61bec89b8097189b05ac0d34617836600bc3d8859f0ff2007c6268bb08367026c00e8c0f083a06cc30a41cb8cca12a411541b3981e06cc04d801d039506ce017859f0ff2007c04d800b17622aec6258819107a1e6c3d38ab518522b044608e4d0e0e14dc30b891d1b320764463888f08da0a7cae48a6f041a055c0ae81b31765072e26b81ca8c2f00bc2cf87f9003e2ec455d8c4b103220f455a8c291b561c1c29b891d1b32231c30b4c0f805e007c04d859f001602243fc83da8b3f026c005801f003a00bc63e812b181e0584052881d0b3e0f9c5d8870715822aec55a88c112ca36ac61486670cca17146bad1bb0aae247414f8d9d0f9e07643668b3a8b3f31f40178c0f003e04ac04d801d082235d42cf86732bd606a47db90328b3f026c005802f0f6231f400f8711181e155c00e80a5103a058497590bf156e2b0455d8ab50fe21f944608dab1a2e30a46df829d179e1e3c0d883970b3e4e726bac7110aae002c052881d02c2104430a92eb15822aec55a88c112ca36ac614829f237643345e794e1123a247c0ec85c5118e22443668b1e981f303c63ec02f003e038c63e4d43892614dc98b4c7d8136002c044801f003a1044017815101ba43ec3d8885990323f1a06ec01f01364874005409b803e0074017809b01ba1ec463e8d430ce635d409480f3103a))))) (q (q (q (ReplayFast.packedGroup 6 0x206c08685ab0b5244b45228cf118b230a4a108e870a964aec17183d70b0a4c6470f80cd03b60bd4a189493162a2abc4d680071532233c11e87f1217116a62d5810d04ba00dc151801b003a02c45fa85c10baa04a42d445d5805e1c440b08557103645b45228cf118b2353c6148e8705c60f5c334931903b2075cae38785269d16a600e866f01622fd42d481a08b570974086802f00361c440b08557103616ac8968a4519e2316461494211d0e0b8c1eb93191c3e13e406681db28621f4458a89ef06d916ae151812b003a00dc33780b128ca2fd42d4c063159d043600e80370d520a8c337801b005e36bc08680af0b52109c0d481a7033a481454f45a9803a1aa43378739015e136c920822f00ce44dc2ea425d803a00dc35482a30cde4d1a01bc01b005e206c00e870504ba002c01b855702c22ec4070cac115762ad44608dab18520a7c86694e1263207640eb8783230500de151825d054a105c20e800b0e0a00bc00d881b003a30c470991390fea1fa455b8ac115761e745868aa70a0639344b28dab188629644ce80e10b5203ac89b803f0c7205645d98081035a00dc109820b0b56126c324c68903dd18e64c989950cce35ac6ac84a7035e1a8c10645a9803a2c34621866f0c8e0684308910881c3007433780e11fbd0976017801d054619bc00d881b04ba0b942a8950102561c5212ec01d054619bc00d802f04ba15448758427090d15462a3881b186248447098ef50ab63f8c3f48ac10a42143c1ca85a912ca1dec1e84487803a02c433786af09b6302487f91372459097600d802f003a0a8c337825d1dea12b45868e4e8697054c2a3881b180e14945228a4b116a321c2dc8c59189601ec03780ed07ae3cc442183b30ef61d543a442a380360cbc1a5801d0d520a8c9a3434b80360a8c3828153005e206c7c48e1301d6121a0d9c01b02a60cbc31c81b28547006c017801d0cd60a8c187c1530e0a206c0059013186248447c48e1300f61d5455d8dab0cce0d2c33242a38036151c00e8153005e0efc335870510363e247098ab5061e154407582a28c73006c2a3802f1036488c4b28c6f2c360f5a2a8c02f003a0efc3358705103616cc31c93090ea10a8e3828e13157619246d58dda806f0b040d680268037006c00e80370aa1006e017801b0a920a8c3888819006e19cc33a86d51ca62914614891d118a1bcc49188fc8ceb00dc49186f3003a19ac09584010d6e2ddc5868dfb18363bfc17595908ce70a8c33a81290ce519d63de87f9005e206471e801a8ce70a8c3de86d50ff2148c017881900361c442a4801d006e1aa43358675225a30e45238a450f3a3d046788c29123a247c46388c9154e140c67c89f70ce6442405e823d06de0a6c1d182bf292519ce00e86728dab007401b86a90cd602c436a47bd854600bc01b801b021a1adc2a4912d148a353c200812b003a3b743cb46db880204ac00e866b232a067235bc01d006e1aa476442a3805e006c2a4801d006e19ac151815110324eb437a855b1135185e0178c7b264a12e22adc5230ff2588227fc9f106dd0a8e017801b0a9200dc0a8871110320a8c379892316e2061c51a897e854700bc40c801b0a92007401b866b0546183c036808709fe498c2e08f7689ff2a4c6a78c6f15f63f8453b42a3803600bc151806d0c1d0a8e01b801d005e006c2a486a90cd60a8c2ff84930b8215fc6979262806f00dc30b84ff0ab600bc00d800b17622ad46148abb189636ac56088c11c9a1bbc383801d10321adc9f289b9276e1d245dd8a9914c62c54352807501020ecc0ab823529c20a640ed85d28d4b1c1c8d4906b1ad6153c11b8d9905361a9444846b7806e185c205801b003a1ef227fc02f003600dc005861717622aec6258ac11c9a2adc6128ba10dde1c1c36d84ff0ff214b467d91f311e620249f286b7179238a41d98b0f03ae01d4804820a901300dc30b840b003a19bc26b80b11e960d5c89b8b7d0bb206842fd85b517c11ef626b80b11e9644dc3cb44ff803a00dc30b86f90dde00bc00d800b17622aec625840b13723cc4a7a894902562aec6d58ac11c9a30ec00e879700da44248d4906b017a365ca9084fe8f2f0074337802f034605040b394e11dfe422a37cc4d714bd1bbe205801d0cde51c48c8819c8c9714a428b8a188c2f00bc30b801b176249ec4e18abb01f603bc6d58c4b12ea30c493193b70fea5442321c8c906dd185e00d80370016185c04389c28c2f00dc26b864a806f006c00e86170cde00dc32185210dde2ec45608c6f2982160420386fb09263d2c89b46ef805e185c172801a8dab29846714643803a185c337812b080246da185d191035100de00d86170e0e00bc33a8bb115822aec6378dab189600dc782830b29824f944dc851b0a1e365c7148f8712910c2e094801d0cde02c420381a30282059c77f85fb0dde170432186030cc100de30b8675006e12b4777801a807b2aec6258ac118de00740178f3129ea3af47344037880204a400e866f016251941858fb102ce2f841b88eff05b200dc01e46758252007433786af015e19ce53081a08c2f006c2af8617003619cc30b801b1386021c036927b01d60ff418590188ce715243848c7317623bbc28d850f1582125c6cb8a19105a558caa78a9b2419192e1fe801d1e9653a230bc01b02a200bc2a488192b8a54044d492630f8a) (ReplayFast.packedGroup 6 0xe7c00e80b10f2d16ae6d6866485330e7c14c87070ba90a661cf855f073e1c1c390839f02a21c1c005802f007a006c00e8ac1157620b44608dab189649c40c381892aba03ec7b680470086558c33382990a762b6c2b0ccf904790e7e1cf803d005e006c2d586450c9a12c42b08521184e160437f8a4b149a312c61d95468ac30e7c00d85ab0c9a12c40178645103a00f400e80b10cde04a47ef8c430b6a57d44218b0718de16048bb85608c9b107415246458b56101c15245d5805e00f400d872115822aec4168c4b153649c46c0955d17662b6cac38bbd2271173e0288d588b570e7c017803d0b56209c18745ab805e00f4230839e8b3f0c345be85d888c3209c2cf439f88c200f400592bd073d158600e8b0c873f00741cf866f005e00f4094922d0b6a57d4618439f88c200bc01e800b1f123f8c1cf8c30890f00543af4461807a1184017800b003648443cc87a51862384c3f48ac10e9231bc1f54461801614848bb917c87d755b486843c38a7a35aa151c9e3195109fe0a7824327de09fa01ec02f00364cb401e812b01d649ec151800b007a04ac33983be854700f409580eb24f600bc01e812b161600fc075801b003a0efc40e81531e3a173c4bf8c7b130e0a8c33a8c591a9e292c55d8b050f321e947ea8843090e11841e186650f8e1bfc84983d2877f2c2c00e809f061a0ff40b88edb06970ff42b392b107e109762e08a6c821b12c465a403d807a12fc017403d807a00bc1df83fd007a00741de83b91f323ecca7482d705b60f941f58371129a3d2c3a8843d0f1a1204035403d805e006c996801b007a002c086801d0cde09740588a6c807b0d2c383810d005e006c2b08bb1096232d455d8ab90a8a312c7598beb0f66538c01e89b9172a4664407875d078515861a5802f003615843d984af0cd2043400e80af0cde10040d1816717c23bfc8ba8b0c8ac3043400e866f015e512a1a5c10d0baa0d2c086802f003615843d98645103a538c42286ff160e2bfc5828c6f1d6630ec2d58b948c8b006c017810d069615843d984b1003a19bc200816d0b52068c6c183732211158600e866f0162519462185b50ac219121a5c01d021a19bc12e80af212a48b2086c34b0e0e05440868e5f0c9904361a587070cae00bc5d88abb1b562b04416810d0822054493d8c7f1c7e36040098d47018a199440e950b12d22ea46ea465786961c1c326c00b021b00bc0a8801b24f61c845b88ac1157631bc0868dab18960bfc7988a7b16421c3440a86570c9904360178151003620b46378e3f0312061c5b882ff14ca1c849238abb1896043479887990caf1e943a4410d805e0074891810d102a011c2e942ffa49a39c41c382fe8c9b00bc390874915761fc469442ff9ce2195c6b5410d805e36ac625866105fe03144bc810c869700bc1a584bfa65a006a1a5c02f0696193425f4673805e193618785cf9dee006a2a8c99b1b2e112c7fc44bf8696154438284be8aa30ff434644bf87fa006c2588cb50a6e3afa1a5c5cf054619cc560834b08c31934390434b88c20a8e00d802f0cea1e943cc881d0aa20a8c37f834b097e2c1c42187c50786582c5dd44bf803600bc33a87a50f32054c40e801d105a259478e81891ca203147b6804507a612fc3e9953f0b410a8e017881d05462a4c6a7882d15f63c7406283348d6f006c00e8fd50a7e291462c95ef07aa1f1c6ac4673805e2074005801b003a31bc7ea8153105a259478e8673031111860a9802f103a002c00d801d0e0a11843328a93105a259463781891faa19ca33ac153005e2074005801b003a3e746dc8b07105a25946378f1d1faa004c3398551018a3db402283d3097e1f4c2d0915d164119ce00980471eda024c061896d07a6276468345cf803a3244a7d92f302de05c42e74669903a18e62a295728bab105c15245ab9cb653047ea87230a721134635425d805e006c996825c8b5314dcab84561803a1aec5864551805e002c00d801d103a054c3318a931a9e20b44b28c6f15f63c740c48fd51b72210c00987990f4a121c1e187c707a60114049830713b225b2243c01b1faa00bc3f28ba70e9235ac7388387894a16021a5c15306960314963434b9a5a0cd6017801b108a2bc442142a3903a054c333425d8b8200bc00e870510320a8c12e80b128ca0504176d3b90ccd097601788190e0a170412e42a3805e206438285c1003a19bc12ec721157636ac93186670282054c4684113abd20cfa086c0130225038603d806f22b100de6fa857c803700dc00d86e6813702c45fa401b8136002c086801b0e2205842ab80370d9e00bc40d801d01c22efa086c10d013600dc367801b005e206c1c382a50e0a105c38c8abb1896210c3fc86ec821b026c00d802f065e0c3c1c3409b806e1b9c04d810d0e22006c0b0802f0a8e00dc367881b2b8a0b9465b9501176247b433386652246154424b8ac10ef21f143aa896518de1d241e18ba70d99043601b810d0dcd06ce0ea917a821b007404d866f003600bc08691ed02f6109c875410d805e007404d866f003602c4243855108261584a32409b805e006c01b832f021a1bd4379834b0135043600d8153005e151c01b86cf10361c1464d9123196e1c7c19a8ac1157606cc41689651b5601ec0378f1d05c6199406182ed22b100de00e82a30cde00dc2ce825d0e22006c0b08557005e)) (q (ReplayFast.packedGroup 6 0x19ac153821d02da0a9420384010f66148418594c1148e29245258ba113ce3acc6258181107e1fa41ce80c3003612bc01787b3172a22ac7468dbc873b03ac1ce922103410c2e01b830a843b04bc01782a70036030c25f84b1043a1484959858100f601bc5258c7b189649c4610421d825e00bc00d84bf103208747b883bf09790876097802f054e006c25f84b101d608742c08a4b1896455425e421d81d6006c258802f018604bc40c84bd0f66021cab98fc70a86053410e8d70897b00dc379801d0cd6191c25e801b07fa337443f8f42897f04bc25cc0370de60c2e00e8f8e84c7098c2fb412f803a00dc335812f061612e425f85450b67102c8ee85b28bab442462645b3803a00dc33591b68a8b030c388852d0ff200bc40c801b0a9212c47248c39110e1e9490386e11b1512fe25c830b025e1fe400e800b04ba101c48444b98616030c097852d0ff200bc40c801b054a101c20587b32bca37fa185c0c3025e14b43fc802f1032006c07f9165049e2bf45838afb032e3d04612882d18520a546c08f71074e46cc9388a9b030e3aec2b1840506b632840a089f51c8e451c38588870f7e190c48b412f805e206400d80c3003a00dc335812f0256100456482a50e220c2c2a48525096215ec5238a4514922e846788c29185e3acc48e88c7073e4adc3d291ca873f232406182a50e22476485980c3054a4764095801d006e19ac0368013034635240a0952286171004095801d006e19ac18595ea825f04bc1cf4455910a5512097c12f00161c44061809d02a2006c017824f1c7e1fc43f2898112fe261c5d08cf11a9e2c144d495651776252453c92cf0a9e15546cb852b035e20a21cfc02f1032006c0618197052a315c25980870f6645547b88e971f8e2bfc07c80ed029a3acc19acca1221d0a56061802f1032006c29284b10b02292c63d8c4b1b023cc4ab284551776087475d4197803a00dc335801b005e22dc005413392d22ea41fe835706a202ac16b9512825f030c094c09d02a215248da40fb9e823972079c8a7120623b2070c5110a3a284a06ec14323a5030e00e80370cd6006c01780c30f660374075812902663ccc01f80e1001612cc04391552a522c1c57f9031105a27b4759892b030a49cc8b58b1902a60ecc5d989e129ae439a070c0e10036030c257802f01ba04a409980eb0f6605447428187101e205463d898714962c149268e5b0b024f9429d851b1a75038600d802f01ba04a407580c3032e20647b840dd81ba006c01780c30f6600dc37a801d0cd6038439c8819052a00a4377815116d63f1a077ce4d041d038600d802f01861ecc25780e1103a18e414a40e1818603cc07080ef01f604bc12ec02f00361ecc2a48c8a825f00dc00e866b025e57d45f081fb8be6068207dc01d006e03bc35580c3005e006c3d9815116d60e7c25c81891a7220cc63d8a4b298103ce00d80c3005e1ecc01b86db01c205440778b6b10b103be01b86f5003a19ac39c40e1866a065a061c037005e07ec06180e101d604a4099832f16ba556c49540e1818600dc0fd802901c21bd48ed4029865e00a2070c01d006e030c33595f3005e20640fd8711003609740798151097e4594aad87f90c2e2bec07d80ef07b62d446a7806f24c626a41d992e101c229943a385d2897f030c12e94fb1f063f045d49316818707ec12e80c301d604a41cfc01b033b05440c38c7b149603162a494be818709740fd801b005e03142a294bf148a292c6788c59185231ec625881d02c20f54061858503023e9c1af871123c60a7466987488187007406180b10339030e0fd825d1e3a030c9748d811a8d03160fd803701e603140a8839e897b007401b866b0b6637ea25cc02f003612c42918581149631ec6258a9b1b0249c4aae950722c90e7e12e81fb003600bc00e80370cd61c442a488190972292ca5f40c5806e03cc0fd8151005e097400d801d0e22152440c80c5297e53c43cc87a5148a292c6a78c2918f6498c4d4891d1b021f3c6ac41fb806e1c4c01788d3073e193400e80370cd640c440c892b0ff2210c58389650dea09140fd81531aa23ccc04f90850b063cfc1404009856e00245ab41fb803a00dc122839f04ba158c202901d056e05c40b78ef91e6607ec4a694a519d212f4840439f873e00dc12e86f5048a3b7c00d84b1052a03ac5ba439f84ba00dc3898335803612c401b86f5048a35447998171056e0acc29b81d5297e29241408c2f0356083214cc0370e250a5601b8c3684bb00dc37a801d0cd6324412e82950252191c00e80370cd61aac37a86c10e710a560178037003a19ac37a93430036002c49b86ab0e72065c40c85490dfa054430b8a4b0afe124c5b2425d803a324412e819d8826067212ec197065e0074648819702a2002c01b86ab0dea19ac39c86fd07fa454c92085c10cce167c549835718de124c77640c5805e21147e38b0715f620b46a781870cca199c00980c5008e351a0cbc01d006e1aac14a412f803a16d409795f4807b2c1c6378ec4806f00bc25f839f005e006c00e82990cde02c438385d502c2207401b800b17622aec6d5825d0ccd00de017881d02c200f43838545032e45b42908a45149600dc6a78c4b06be0cd43324197805e20740b0803d0e0e00743378129032d17561cf829917622aec6d585d5024a007405884070cde2f840d345d5880e) (q (ReplayFast.packedGroup 6 0x53a13fc01b037a148c08185672582360c0a08681125a1ccc13f835900da0b860538b6318ed09fe2b3849309c209fc9738c10859f0b3c1898b6105c20b7c77c92a286270fcc6f1856705ba3be2167c35106a6124c0368c76852b006c0de85230ff2040c1ad83a714023d044c38a47052a33a41868b7d05320a940a7843d059e0d6416f82dd0ea20c2e1c0800e859f07ec00d42a586fe0df43a88f5326b50a6600d808920290a5600d81bd0ff2040c291835b074e28044c38f41148e3d4c12ec1fb06ad0876375857283f701b480a41f787fa0b5c16c806b0ace3be495241bd803a0ff466e9063087a0ef4035cce90ace0ff416c8ef925e60fc41b9837500d620c2076d2c507fa03b497983b9077a0dcc5698bc681db0ff477c82d9093a2fe45d483e306a101ae007878d03ee0c4c1a6806a805f0ff466e802e803b006c1fe801d0d0247e200ec01d07fa249c076401d803a06ce1fe91f8830324b487a4135803618144638aa8825f006c2cc8bd11a96371a095c01b1302260c5e18c2f1bbe332482840ff92662d7200ec01b0d020ff400e892d01db3e44429401d812253ec06183fd10fa039c5b0801d10a5039e16d8770803b53ec2b383fd10920072061c5bb00350246a7d802f006f0ff45b082db1fda2fe2017c56707fa007690d8a548037039c01b801b1256007478a401b81ce002c0178091103a030c00d80ed0f6612cc07f87f90a5a20fcae68afd160e2bfc7a08c2513da3acc8dc91b3024b2b2c19a40ff81ce00dc00e80ff0cd604ac20b95eb03523edc88440ff812200bc076801b0f66039c07cc00b103a054c0438fc681db03e401b86e701d903e6073801d006e19ac07c80b1083a06a40d39137024a018c0308af5219503e60178091103a030c0a980ff2ab103b607c809101da038c01740ed803600bc09787a50f3202440738411054a054c00e8037267e002c06181350e5603b40758b0b030e00fc04f897f1306261c62c8c29185e3acc5828f310e9225244cf89550302154c2a68d9710c212ac0d781979152221c7fc418181220a940a9802f006e0074073933f103a006c1eb82e305de0c1c1ad835711122ea42c1884b123103b607392c51fe203b209ac03709c904be04880e708220a940a9802f103a36e483a8b0701d6259435e829901db007401b866b1bf6191c2da86110d924f3a073c091005e006c40e80c30a8e03b409780e70e2205848bf8a4519e2316461491d923764aec17189591c3e2c043e88485121e233a073c037025e1bcc07680e701220074335802f054a109c0958dfb05322c3439c8c4303f504be0178091003603b43d98547095e030c29285791496312cb0281198a0e2922076c0910a8e00bc00d881d018600dc07686f3023204bc2908579148a292c62c8c291896060409a871102c2152c70f8b010b0a285a09ac091005e006c2a3803701da1bcc08c80c3025e14842bc8a4b189629246178a451852291c7a08ba101ce207415284b9026a03ac0c68299032e06c4afe870b2a71065e10681b304d104d607380ed006e1bcc00e80b10cd645ca097c0e701f1046600e80e7016200dc335801b092612c4355822f0e72075437e80f9023202440618e8719e645b207cc01d016200dc335812b289503b600e80910a8e00bc00d881d018600dc292893701da15e45238a45184a33c462c8c2901f21b3c9a6933f0e2205847248e8716020f5c444804f060e06f44ed87f1153103e6048802f0036151c0618525003a039c49b80ed0af229246178a45185231646788a471742207401b866b267e22fc7e881610a8a3924743895923be476470f8b0107ae104c44481d71cf22fa446391fb073e2f6c95b82cf12d503b6073801d006e006c25886e7117d039e048802f0036039c3d984af18bd039e061801b0122054c2a393ad065e007401b866b01ce03ac5858b75013e12c49ae8cda81cf030c00d802f0122054c2a380e7006e1bcc197881d003a19ac3238f8f0c0612c4a5f8b7518be291452580f901da1e643d28c591a9e31ec62583d70cc619946c0884323f61a6c35b40e781220cbc14a8196813b3a9c1344091803a00dc335809d0b66039c061821d026a1c4401788190036152425894a7148a29245258cf11852279c62591d916020604048825d0fd22eec097807501022eca097c01b005e1ecc06191d922c645ac471938a812300bc40c821d0a921c4406180e7294e2914614891d118a027401b812f0de6007433580b1080e02440d19137024a0c34aef8fc311fd0246061821d0e2204d42a480e70036529c5228cf123b2292461784b1013a00740a08be117be0a7c008823703ae001c4b780912165039e04e8037025e1bcc00e866b025610043238dfb1dfe039c1dc4135813a08743888037025e1bcc01788190036030c00e866b001602bc2a496351212101ca5387b3095e09745228a490fea1fa46788c2913ce2c348ec8b01123e2f845dd8889034244dc01f95e909ee2eca04ec21d006e04bc379802f1032006c061801d0cd6054404e830b00163dc41ce8e85049e38fc3cc87a50fd225fc6a789a90c06190432385b5026a02f446b439d880a00dc49586f3003a25ec1f3950b1616290c47e809f1e023f72185c711005e206400d80c30a9238fc4bf8c7b130e30a45258b05123e15fc4508844843b00dc09786f3005e206400d80c3003a) (ReplayFast.packedGroup 6 0x6c637882d088e47fa279c01b011212c424294bf1b0a29240d58c3489730c4c3d8801f09ca151c25c44e58036040483a44b986160c4c3d8801f1b722c1c6378c07059d0fb63c98a188627007c2a3801f09720fb418984e52282006c0808f1d18f6292c2908577092e3c7463d8a4b23ca02244c18d9f12fe316425f44e58036007c25c81011e3a25fc62c815307da0c4c20a8fa11016473225fc01b02a620ac74f83d507ae284c6cb836113b629ac4a483070b3219ea25ec6f7124e4f7a1f6c01b003e0fb408184b90a424de225cc313061512160448e1487db006c1898927003e10541f68101090912465bc83b9077a1d443ef847a890b3c744bf8c5902a6151c9ac43ed8dee2de49fc8d2a87cf006c2a385230206054c4159377070201cc03f83e7140e291c1ea85790da6117411043e780361fe47a08bc3074e184c1af8ec08703151c92f838118f6292c369431386260b3c2929379003d0f8e5038a0b184a2d441ce43bfa922006a08cc1190af10e0600d815310564ddc92f898112fe260c63d8c2518b2353c6148d9f14960f5c2bc845d07020e741cf85c52346186c331439f80360c1c4aa9130873b006c73e86dd26ae246444f88ec8703006c41593770b8e0c043318381213239f49aa861b0bd10e0600d86dd0c3233dc3d585e886ff006c31086231cf90c4e00d8101059d06f612181952961007e00d81bd0206007c00580ff0ff655340ba40ff862603fc202923685130a2400d43138036162c49782898d0243ca07fc01b0ff2002c044810301fe1b5c8448e09156e2b0455d8bc3105a345ca6981830b36053400d8e1b20e10876356911f043a159c18941fb9b0637e41bf82e681d3006c25881030a464d9a00fc0e9081207ec0de801f07020a241ce8334870f21342b343358de23542144c01b0ff6040ca0487b1066a2c1c1449199105a1bf40c3814121ae48521c0c01f01d210240de830b069a0cd600d85210ff6040ca048afd160e3d044168c6f030e15f42c083a717b213cc23384a50f0d087688f86ad0392087495a401f803606f407484090206007a189d2b502de09ee120827a859f1bac6a8427f80361fec08189e9027907ee00d81bd01d2102414c8987160a31ec55d8a4b13023d04909808905be14840fd830a81d306f4074827f059e0c4c19a8381070e0e7600d85210ff6040c3ad8e59202a38b44c3891526390e1e85086f121b10e0600d90a1037a1ec43b7828921b10cd613f82cf06264284074834d066a06f21bec6ad124630721a6c01b12461ba4802433580361fec08194090f622c1c09e89e90dd2148486c4313803606f40a784db0aca50245838c6f1ea6148416ec24306250b3e00d80e90bb609fc0de810305ba0b3c340870521e62484a97872106ae2b04674882d18de10f4305956d09d2365c170c51b070d0b3e85085db0ace249c4298c0316c24d6c0b782e1059e1c946cd42e1887a0b8474d42dd84fe03a40de8493029e13a416e8705196a1c842a18ac1105a31bc30593991ea50c4e9f7827c85bb006c24985db0ace040c4938c03054a14842c08a4b18f6061c0a082cf0d9e1c942ac9186859f23f4365827a84ff006c0de8299130e2c1413f940918f62aec52589811e82022407482dd05be1484167430b848a0a52167c01b03f6248c16786f71ac62404170cce907150b7e00d87fb020638b4248858085bb0a6463d8abb130630bc044849317324acc12182950e4643a410942cf8dee4eba13fc01b05ba03a42ed8567037a0a6463d8abb149609fc5b0882f059e12c449090f31eaa2f9c3408729113253642478e4085bb03a40de8493059f0a6463d8abb01124acc70982a5924e1bdc74a42958dee0a0a13fc01b10a6249c0fdc7230e423df436885b681d307ec07440b780361fe40818523053226047a083a7178602249b38e2d08ba119c2798435016e27c43a28ae104bb2af41b741fb803606f429187f902060974405884315fa2c1c7a0882d18de0eac15e8f5303f5097600d81bd2426148c3fc810304ba09fc14a8359057a0eac7a08a47069a006c15e85230282410214ac06d014e05bc19a427f803606f4291810309260c4c9b3856509b6360ca0481411d05097600d81bd0a461fe4081835b074e28047a08987148e2bf414c940909b6428413f825d19d22df41a282a5087a0b74185858684bb097400d427f8036136c0fdc1fb06b103a600d81bd0a461fe40818295059e33a4186827f057a0d0c1d58a011e82261c5428a4705320b845b083ef07da0b7c9ad843d049a03a430186330d821b8c94842e185c20b7477c834d9a4a360a170c56723ea360a13fc01b037a040c2918295059e0c34674827f16c20fbc1f6875305c20d64036834d087a10fc1be80a7017a006c5b087530a461fe40818c77202a38b423389810a7a365c7a08bc313e6274c1d383ab06de0b4c302859b0c610df600d806d0a46040c05b853d1c590d3627480b7014e093407486c70a1902de00d806d0a461fe408180b705324d9c7168011130211742338f41195e475c1d542e1837a006c081852309264d9c26d831309d21fe42c08c77148e292c03f8f41184a31ec1d383ab24e21e4c4ea89f505a60dbc4308c8e84ff006c0de81030a460a541678ce910a6215413f843906260d6403682e1066b360c29b8e2c85c3006c036816f0d020b82189c49326ce)))) (q (q (ReplayFast.packedGroup 6 0x531c63843e78f3e20942e28da886cf006c3718e7d0fd644c45dd8d6b11924f144774223882a4bcc6c184cf06e62b8a10cc713056e035457140e7803614943718089096215ec5238a4914962e845e18d9f18f602d470d8183029a051cabf905080af006c07386f7124e007c07583670a8e1214389873b048a015c82f822304320acc9ed865900c20e7e20a835686cf039c49384090bb6159c1cf8089003e039c49384090bb6159c1cf84b101d60d9c24285f7053213ac2a1851b130628646178d9f022208441098535204e19ec739439f8dee1c4c2e5873a86cf1bdc4938faf120223f43c08d6881cf006c2d380e70a8e007c075882b07ce10541b3839f0a26147c32287fd0fd6237c22a89191e762d52322c01b0a8e20ac0a9937700e6184c79d8a868c73217c5e888eb1152231c22a439f8036007c07580730a8e20ac0a9937706ce0f8c84c848507ce3ebc0f8806d073e124c122871315f20aca1cfc01b0fd6151c415815326ee01cc2bc8a45149231646a78eb307ae18e442f936d11521e7c444839e8c73006c3ff864487c718e424c864c86cf006c2a3882b02a64ddc03f80730dba1a2c3ff83b307c60d9c289851f01d22d345a88bc31b5619ba1f1c01b0dba1ff43f588dd1b7a46c448c93750cc50d9e00d854710564ddc33985790da611741f18d6b06ce0f52339c01b148e29145e18d4f0cdf18c42ef86628b4f039c1f38381803e3ebc01f801b0a8e007c07581531056497c1c08647130225fc289851f178630a40748e190c261fac46f8455123103a600d86dd11c21a2caa1891881cf039c07485a70ace19ae0e48056858b006c36e868b0ff2148c5238a4b1e822f0c63d83ab030a49cc0a688af076618c41668605058919a600d818512fe260c6a78d9f0caf3f14330464d8036184c31c8a870a8638ba322d1b10cc503ce00d86dd103e2094abe83bf153a18c45dd8a8115061eac42e8eb3168603ca2d3c4090b4e1912323c5c30e1633b2322c01f24923be468e92748c87209440f8c71077d169e07380e9029e090c9f785a68c830504a474639803639f471186128b4f090c82e42c5858a33da073c409003e04b47d78ef9061a039c2b38edb00b2442a073c30d0812486c1f88b61274a030c78480e689ef3fc40e6c8752c1d007e00d823b0016022400f85a709ee111c4d38abb0e461c8436786d70da21b6477381ab050616d41058241092611ac34f8dd1007e01449c2800f130607346cf8ff10bd61ec41fc44f7803608ec00585a7011213dc08086d90a161c8a27bc01b29724224560882d1c9a405427b800a8c23314429745a7803608ec005801f0c22040431c8ea9130e2c146dc87b11262169c87b463984760b3a308c01b0476002c044801f059e184449890f70ff640544c38b051a35184600d801f04760b3c22389a7001602243d8813d09ef1a1492a42cf883e24cc4b0423b8036007c167823b088e2aec7a484f68b77054c17145b58112084a27bc01f059e08ec2238abb0b69111e00d8c7b1896152c2238cb90fe6450cae488448477006c167823b0db2007c27b8ccf17a913de00d82cf04761b6400f84f70a4a16ec3918ac1105a31bc7ea8da489ef006c167823b0db2007c27b85bb00361b641948ee089ef13dc79a45f38426084429a902703de01442f345358426084481386a30bcd08ee00f8547003614d411d82cf003e184408185230c72119432084970be519062bf8d7d149a022461d958b265118e600d850f0a363b8c6578a19130631ec4c58c2f1b3e292c55d857f192a022439187210da22a7434d869f0bce409c1054611803612e42dd8329197916ee00d841512423c3229ac01f0a8e0b3c11d801f0b76121429a861100e601fc31284651faa4ca452686cf198d189600d850f0a363b8c5098d97044225fc4ed919718b22eda308c2cf090a35f485584930d9e48fc86c45358036007c16785bb090a08ec25c90ab0e4601b4560882d18de111c2bf8a3b09260ca4252853509d21ac42d145bb80360b3c11d801f020612e43918ac1105a25946378447270a15fc7ea89e114760ca4252853509da16ec0bf8bb68b77006c08182cf003e12e464d423b803e151c2dd40d3803614e429f84f714e22b0439187210da212e408186110c4a187c78e898118f6292c8ff8cf90f2608ec0a280d28c4b006c03f8073020613dc59690430f260ecc8ff8a190d16291c252869d1e8222a430bc4510755184600d8103031631dc4c084a51e8228646cb8a9d13a61a6c2f585e70f56166c31295fe8bef12c49b345f38de24ca22ddc2cf0afa293461d85b58e461b3c6a84583803638b42be8103149a105461d88cb0e4512e620a88ca859f007c2a382ce8627054c2c142cf859e12e4189801f0ab216ce292834c8ae7006c0448d7d092e3ca42b98d970fe61f9c40b911d1edd156600d81010ab1168635694448b0f125c2518f291b2e1d244f985c50b42198a2c1c01b12fe353c4c08bc30e92181441186310c66198c34d940a8ab3006c2dc85591c5a15f40a2814b0fe61f9c03f879314960ecc40b95c92b0915ce2b995948a97152c00d4573803628fc4c38b05108e32e488e4559803615f4525854b98f6312c2238847197257222a2c01b0fee1a0c40e815311263de43568afd160e2bec612896518de30a41eb857908ba11a464a88c923be23c436786e489ef) (ReplayFast.packedGroup 6 0x290c71f8987160a25fc6148d4f19e2152412788191d16498cab2868d0cde25642e74a7f87ca4f5a53dcf2b14f30b5c1a983e187fa0f841da49a587fa2df453b8de7134929de67483fd087a418c53ac3fd087a32ac1b880d5076a0b6409b4a43820224ac52182a721ee29b632c8a67903a3a2478e4a618fa60dba52ac2491f7d290e0718aac82673f0416b8405076a0f841f4813289130ed416c83431f4604da182c1510202060c4bf89831a9e30bc4d48607216502de02b892d003e02dc09d831f082a07fc0be946316c23b649eb41ff925a136c3568c65153e07fc24485671e5e22620ffc305252a088a0bec1ff02f902de02b892d003e03ac18f8409147e148c3fc8a4305324d9c4c084931e820eac15e835106b20c3405b4a438dd61d2a51fc409025a3ebc77c830d28c62d8416d835109a23f6c5cc401ba882006a51acc15003505de0bb801a88bb117400d4a239cb2006a508cf8d00350ca6194801a940b348400d4a0196d2006a4fdcd7f0035230e461801a8b93172400d49ef994a006a4eccf63003515c62b8801a9383355c00d49bfa256006a4decd0d003526eea69801a912b225400d49439286006a4d6d0e5003525064a0801a92f72ee400d44d589aa006a4bcd4a1003525be7cb801a92db3dec00d496ba06a006a4b4d04b003504f609e801a921f32cc00d490994ce006a168c2d1003522be457801a87230e4400d43838706006a0c9c1930035241670b801a920732e400d48e3a1de006a46eca230035235eabe801a86370c6c00d48d39cc6006a468d53b0035017602e801a827704ec00d48b7ac72006a449d4810035086e10d801a90ff3de400d487da59a006a35ac6b500350dde1bb801a90b351cc00d484b9a1e006a401c803003520ce96c801a90632b8400d48239046006a414cf5700352056ac9801a9013374c00d48019e72006a3ffd04500351ff67e5801a87ef0fdc00d41b98372006a3fdcee700351fde555801a8feb509c00d47f3a8de006a3f8cfad00351fbe844801a8fd7480400d47e99b0a006a3f3ce1900351f9694d801a8fbf45bc00d47c7a4a6006a3ded4cf00351e5e737801a8f23448400d478da262006a0e1c1c300351e1ea21801a8f03363c00d477b97e2006a3b8d40900351dbe4fd801a8ebf284400d475da02a006a309c61300351d6e838801a8eab3f3400d47158f22006a386ce0d00351bfe828801a8deb407c00d46f3a132006a377ca8f00351bb6881801a826f04dc00d46e79ebe006a371ca7f003505f60be801a8d071a0c00d467f8cfe006a340c68100351b866ef801a827304e400d46df9c16006a36eccf700351b6e6da801a8db32ac400d46d7952a006a36acdd700351b46718801a8d932a2400d461d8c3a006a314c62900350406080801a8207040c00d46198c32006a315c62b00351886310801a8c4f189c00d46c78dbe006a360c6dd0035165e2cb801a8d7b1b4400d461f8c3e006a30dc61b0035188e311801a81ef03dc00d40f581ea006a303c607003503c6078801a8b33166400d46098c12006a302c60500350426084801a820f041c00d40fd81fa006a2cdc59b003516962d2801a8217042c00d46bb8dae006a35bc6d900351a7e400801a8d1b1fcc00d46758fd6006a339c7ef003519be3f3801a8cb31fec00d462d8c5a006a317c62f003518c6318801a8c6f18dc00d46578dc6006a319c633003519365f2801a8c6b2dcc00d45bf8b7e006a1f3c7fd003504ae3fb801a80af007c02b812b124e0f9c2a385f687cf006c00f8057027604ac493841501d618d40a98f1d16ea20ac2dc898112fe126425293770a222f0c62c8c291432365c1ea89f306b60ed416c847b026e231405e89190f260db444283e70f8e377a31ac01f00ae04ac49385f7803604ec20a885307db006c09d841516c24f5c1b983e502fa4e921f3c01b0dbe060c4bf89831a9e30a46cf8219153a35c44448f0b12310c1667481f3073e34749fd42198036170c38586568257015c095801f01d6151c18241eb85ae133c1ac412b8036015c292801f01d60c1429e8543025607ac4de8ba118f6291c0c38581028e11741f641eb803601fc00f80eb060a150c29e85250bee1b8c13781eb030e260463d8a4b0b02117489541eb8a8614f40a381eb07d904ae00d801f01d6015c18285370a4a17dc371813b0256062c2498981174209bc1198218860b006c29285f70dc6533c60385b900e601fc5238a451496051c5d08c2918f64c441d9831b04de26c48988825110a2464464823e8257006c2a1853d0a4a007c07586e3213204ec095814d028e18d450c8d6b142610d44ed89f1060a0da432689bd13820f9ca37464d803633e437190968c6b006c29286e310c207ac4dd89bf1d662d1431a41eb8036007c0a3814d0a7a149437180eb1f1a38e4137412b8036150c29e8525003e03ac3719099030626044bf8983105a2e846128eb31f1a04ac32c864d1432284c4ce89db03d60c1463883e706cd193600d85250dc64264326465980361b8c2928ba104de3094000912b0c9b006c37181bf0376114c3f58dbd115104ae00d89831b3e30bc37191ab1c36389c09540e7803601fc03980e70a4a1b8c84c857b148e29145248ba1178630946148eb31f1a19349bb86130fd64adc9dd89048c9b006c3718825103e1d241d986070c5e178c8e545a79852)) (q (ReplayFast.packedGroup 6 0x27be3208cfd01f219042a394be929f038c320c6410f6603e425781730dee09244a7881922aa16a4ab98b070a7a150c4168c6f0fe2160465f80eb0316061c0388147065a32840f88d970a363eba4a7c17301f219043d984af0dee021c40c91551ede2c1c4a787e884931ecc25785490492396c6e5957301fa292c346866f102631ec5dd89d9099653e247ac6592aba146c31e88428c8305cc37b864101d635440b980fd01e203ac37b80f90a92278c64888f5050608cc0a8871119ea0a747b689c9008e36aca7049e38a9252fc5258c7b189620442fc8a3c90235594408464182e627bc4ff86ab1922278c52a8b07105a19040c34a558dee25b48a68de893ff27bc0b989ff0316061c0a088191d7629545258c4b2aca29b637a884294ab03e4ab694bf1efa14dc29e83fd143210fc655837903ee4382521c1ab2ba927fe4c38b0512da0ff46f4830d013e29524f7c0f90a923cac4388ea111eb1aac2a4897f18f633c4525857f092608bc0ea8e8a90e3152425894bf1afa292c03d8c7b1896061cab284cb10231bd442388430f4a549a37ac68d0cde2eea1fac7ad26fd03e60b983f501f2204437a800b010e21c408184191ac121c60b980f907ea2044005900f0de920464948677065e40c2380c0870f6604f42598f71031621e440889830d1a30bc4f3819081f31bd43d980f907e91bd60b983f510e21bd4071800b0abe03ac08184110d0a16245d484c9048609f460081d08abf206c005855f0d7a23d4037807b13de27fc0c38e47028a1c041d991392b0e1e643d2866f0e9127be40d8c7b130e2aec58287211206559442185b70d1a2eea47ac81b1ede062c3cc87a518f6261c55d8b050e42240cafc487187ea05cc495915f005243dc0818a6c87eb180c1fa81130fc72e3c494837482270a9c00584b30f66021c47a88ab17621c2473b8885111224445609199101a558c4f6868d02250fd60058603010e0fd41538cf5130e2c148aa4603955a180c37acb8f2971180e55682a70c062ec455d8dab1352188c6184603955a49ec15341919f26084a0b9c1730202064430186b71ae6002c2a38cba8c0705cc0c88603020212bc5ba460383220cbc0b98101001624ac78e8987160a455433b90f1090e1b3c817448782023c744bf8c591d3e021c259898313ce3c6c0a9882b132a26045e18ba111a6121ca3c87dd04e61eb40d7908c890f021c25981011e3a260c4f38f1b02a620ac4bf8c59132a26045e188d31d3e149ca3c87dd0f5a42320c8c1730202064435b8487095e180c382871f144632dc560807d00e2150c4168d711d3a061a301c4af0d6e3b822b5c7092875121e0b981910d6e04046b9800a8323064433b8c0303220fd40b985491cb6292c63d8e3e87eb249c86e4375881a41220c8c17302021ecc0c884af22aa206458395731ede20b4637853d0a8601f4038818707ca4d9213fc5210c6a09fc5834249895e1ecc2a48dcb1cb635f4ab9868d0cde292c03e881318f62e8c5dd41918f660404005892b054e12cc0438f71027a062c43c8813101a0ffc4c1868d1532294461789e713b6273c1a082bd076a0ef41b981371d36004442d89ef25fe439a0b9c10102e6064435b92c8832305cc0c88677065e300a0b9c191151e1adc2048a430bb60404382871f156e2e840b9856710e209cc24386f482e72a3c35b87050e3e2b0463788c1105a2adc5e18ba1081204040a885491d16060c9d691d9008601b4957851d1b663db400880190c5e180c1248b6102e509265bc93d706e604da0b9c4090bb605cc848856b0a02141483187e3026e1d4406a8b7d07e905ce2048cab14ee3e94124837506e22b540b946f595521bd2438c4090bb6148437a887116c11bd62b392f314ee3be416c874e890f1c7c560882d0dea309c24347c582a215247458f7f0306199c8f1895900861f146ac4aa996c229fc16d874e952b1c7c56089e90de92a3e33b8a89924e43ca521c191081224a44d2c4dd12c121c61f68b788d231adc5d080b5020209cc38284f50306199c332806f040e423c58c961289eb040435b8ba104de05340a38bb3158a2eec4d788851b3213d484f45cf8d6e02d4080826f0c0e053432a9613158a221c4d7924b1b31080638286b702021c8c55b8bc30c66181c560882d156a42ac0c38d81040242b4328869089cb1d5c438430589da16ea0c8c191060a040435b84e50abf002c855872300f601bc5608abb105a312c0c38903028a0ecc5d9881708b71e643d28bba860b064435b8101060a157c2e78a4307fa269422d8a7b86f229560fb83529487040454245cf80da42aa2afc55f03210c160c886b70202002c15384050e462b0455d8ab5105a36ac61482ad0e125544099858909262ea4274881924c626a4182860700f60ecc59d8a651b3a55520c8ca430322139608084e502a63c7453387990f4a31ec337894914963f541f28d970a2214e42dc43e5894a14742c041918b9e290c0808a8907fa269422d837903ee06441a9437987fa33a41868b7d07ca29fc3a883b50fae36dc16c843d001e09341bc49a587fa14dc53d856688b70ff490d845b03ee295222dc3fd14ee116c16b90a91299116e5be83fd14ee26946db82d719ba116c1da83731d592a260808a43150b14841314a8180da44ec64842638cb225b440c826294ff0ff453f4817908a211c34688168b9f) (q (ReplayFast.packedGroup 6 0x6dc25780190cee061c4c0897f130631ec5e18c29185e3acc525956d21a6396c6578537131613d41b386c111ce238434588870e16229c3a7c9170f421eb440f874886cf18dc2ca9027147a0d9a27ac3e70cea23943c684730f42229a1b3c6ab295a18040b7811b170106de2a3882b02a6396c5228a4b18b231ec9d380f98fca365a00cc093003203e4500875c8033024c49c86bb139a100c3f78ab715822aec55a8c2518de30a400c85250f8a0d9c29e85431e161d3c0db8feb0fed06de0a380930d761fbc55b8c250daa04045d0826f04e62ad46148c53036e13d23a7c1010126426c3f743678d76149436a87051272478c2bd845d09320d9c78588871b31006600c874f0f8b024c49c89cd0e0a1fbc55a8c290a92478c55d8dab158231bc460882d156e309420186bb0daa15ec24c8f0b0f8e3dfc31187c48e9f024c49c89cd0e0a1fbc00c854902a22b0446082271d16100c289851f0e9e03c407e8cac8e9f024c3f78ab518522aec6d58ac1105a2adc5e181830086225200cc093139a2aac3f78ac118de2ac43a7801915b605344ec8e0695b7024c2588939139a2aac3f78ab91d662aec6d587050806214c56ac80b16c21d4c569474f9272100c35d8e430a6e214c5b082db0e9e0c346f44ad38cca199c302908f2395006604989cd00312ac66488ab0912b3c2c38286bb1b322474333888711be2252558c4031bd20c340b893450efe2d8497940198a3e144c3f78ab518522b04637882d156e2f0c55d87050d7655b40c3818b1b2e051c0a689f306d232843fb80190c6e18bc1f388df0caa115448b4aab8fde2b04637882d095e396c3f885812ada14f428f8aab1b2d273604986bb065257024b3c1af1c9503e663d80f88f2b1f9428f89668c830b5419b40a9815202cc77c8b808b73105442a444d8c0217fc0b9c7950b7d03e655d87ee812703e4226809302e60cbc2a386410b72054c4158705156212bc72d943316ea291431089cc956312e46a2909c8b7305cc049844d065e190407c81030a8e054c78e8b750b7231ec24c93c114af2aec082495d8afe29146148cb712ba2472471c6bd0e45190637b89270cee40ba226c44d0c8203e447184af14ad2aae3f281471af1238e0b988e30126100c226864101f237a47a5849314af3cf42bf48e3889a190407c87052932190438288e30206113404980f902e63cac20485db1cc20dda501c14f0b450dde2b3857f297e124c850835719d210f412183770de2436435a82809223213490a48e3820649ec320444d8126238c0b991010c8203e43828e13158211346378a02889b05cc07c86410a6e2aac4718093220214f42a18e1315723acc55d8dab158227b441687050aea33342268449087e0d2c3f88a5700e22ac407889d912212ac63f88705030e051c5d989118766299445488ad110e221448887ad0ba62eec53dc6050cbd295e3f8818b03120d0419b80f1029a1e846bb4a3d810e084a1a5c403129a37a4186817124360d2c01b4a038b02309c24984af15c5238e3208f3d0c82005407c40418d2e3b0a00bc40910a5005617081030a7a150c6cb8d6b143227cc0828ab715823d04416875d030e49c40208bb3002a006400b88e30aea280c1d0867306dd238e0828ab91d662ad46148ab705c216045e18b3b0e0a139435e869911a6238c4318455119e195448b44e596261a2c44388ab09ca22a24b8c4af0a36143c6cb930713be0d0419b87a1061119060498a8f02e619dc37b89272686021c07c902f0c822f74a5f4641812605cc33b86f7124e03e42a4902e860b3bf434686f5228654da049c641101205cc04980f90a8e3f542bf8e5b0afa12944b88b07105a259451e8305199928f60818f1c92e3206c481956510862114346865911421d24666895509da13c448c8b5512ca0f541e8814b060d23d640494be812719048e08092901f0ff453d92f2812703e40b98a3d0c82024c40791551bd205c40f886f11e41203e25888092ada52fc2c0853d0f9920265258a4d189630ec08288108f9b3334225844d032e204457f8b051d6630ec45489130e41065e4ce810515822ae47268eb3032d16de42388430f321e94230c80f0e91041639087230d7a16da049c0931496312c32c88430206190463d8187149a30ec08240938cb2040c07c8461297e372c2bf857d093212942878d9712e22024583882d030e062c02087cd0125202628788f488c3040c07c846115a6061c0c580410cb255b429e8ab115fa2c1c7a08bc31406146c6cb8a1912e2295c3e6809317660324065885910111f3600187cc95a7261c5828ab0958f552c40480d106dd2ac6ab6853d19860fac28d8d6a88c328f4230864094ab1c8c5e28632947b05445558a55020603f40788a3d0c8203e40b98ac703122b545268c3b15a62ac46e54ad5955605cc52a810301fa03c451e80f91cb62b4e7b68acf807e37a2563d0a30c812ac631587229557152407c4aa9949a30eca0f8a4b18961c244088a7392f22a72530d24d0afe15f42528ccc8f9b006400b865913e61f3457e8f4117860e9453086308f9b1964aae863510861e644a487cb0f9a50743184a55a4f6190251ec64101f227be2588eee929f146c11046418c8205cc37b80f9129e27bc3558a730a8e054c5ba907514ce16e42498499094a34d432c85a309d233324f7c173129e27bc4ffc0eb0615) (ReplayFast.packedGroup 6 0x2aec6d58ac1105a2adc38280070016006406a8a231b02061c03d8147076608041f386750f1a2094442869111ca22a2100c0070016024c3f78ac1105a36040c381470e0a288c03d8ca113622ad46148ab717421aec00c80d514aa08042f785ce813f158c0768faf013e0d2a192c0930fde2ae47598ab518522aec6d58ac11c9a2adc61287050d76001c005801901aa1724415815323be2b4c42e86d51152221c44489fb0aa10356197939e80330064003800b012601a4499867721ba024c19790310cae121a034c10300161aec6b94019800e106400c802f9266416a00cc0070016021c25980930d761fbc38293c9156e2b0455c8bc3105a39347598a3d00320404b0381ad0306051c0a683b314b616bc03486368033001c5c7800b010e024c35d8c9b09661fbc5608e4d042228f40d5801901d6531200cc007171e158c0ea80930fde2b04416818302820ac2003c093000e148c08180190cee00bc19284091696035424984b104533244048924081ab024c3fc8523020616045238a4914963d045e18c2f18f60eac15e80d50d561c4c0c38a8102820d4c2cf85fb0b2a08a432b863681ab024c3fc852302062a042ff8f4107560af406a43258a46040c9bc427b8a4614f42a1804283d7040c4f2818524e6053498340438ff2309402183df016900be00380930a460064081933b0d5619dc01740b58ff23d0402183ab0ebe243c3b393608157198448a866280871fe47a08bc30ebe0e9c3188435157a181427f402f895e024c3fc85230206160463b8a47149631bc036807d00e23d045e18c7b0bfe18041d583a724e2061c2e0859505860c941998bb3072218c436086050caa2eec6de8788800f024c00385250cae040400c8677036e105401785490e22054402184b1128e15ea021c54902024de46489241008615ec24980918b3e0d5a021c1010e2205442a489b7046a291c5228a4b174233c463d82731d16060c0218fce805f001c08080930a4a4de400c81b70cae00bc25880ab0af6291c5228a4b17422f0c6128c2918f609cc05a86d503620244036894d030602f40a683b314b616bc31786370ca6478c3c64091882a024453c8566815700bc20a8537012202ac4a6809f1df20dcc38983f11b0633a41db80d71ce9024633b90f5082a16e45b081eb05b60244395835311a233a41f78f6683d719dc2ff8415174a3fa406ac59f06a500be20a8c91005e07ac2b3402f8cee1aac648860104f600bc11180d5006a04da13dc677248210545b0882f268a17620dbc0930a4a195c08084af267637fc3688a471492292c03e80711d6631ec0c3814706360ecc034cecf0f19001e03480190126001c19785490e2205440db827b096215ec5238a45149630946788d4f185231ec74591e303ae076c0ec84f500da25340c180bd01fa0dfc1d993230cc113d619781510e2219dc049873108064a642ff41b782a21c442a484af1bfe2d2c5ff8a4501e203f4043807119e230a45628e8b053a26bc9894007803219dc00381b7089a0d9c055894d013e3be4120871329790d9e3938567069506de003841500d2006433b80930a8e20ac0a990a706ce12c4a5f8b7519c2291c52280f101fa01b40378c2518b2353c61483d705de0d5c76d835309c20b64232882923f617048f186630e160dfa003c0690032024c25784f5036e021c99d8dff18f203c407e8a491496053449f8007185e262c4cb8895086610c410982110c92071244ac00713b624fc4e78ac513e2279c6178ca106d21fdc47388951b2d239e4f38c2f085e218410990e7089e1e843d695e9066d13d62578069003206dc0438ce0845309141598a4320b901a6049851f0a260064034832f045213d413d47318e4e09ec33b90f508061c44398900d04660a744e489c71b563acc56a88548f8b18bc47486308e9f0544388854919e2353c745829d0cc207643038c5489eb12c40a88549297e2ffc5228a4b00de33c463d8e8b030e07644ec8a1884f7100c33b86ab192218046f48c01268a16fa114c1510a9212bc72d8bff148a292c036808716d633c463d8e8b0fca07546cb822f0452119479b41b78d5619dc27a4069803206dc20a806904f6159c16b8727129a0dcc08d8bf88e4f105476d94fb061a3eba13dc34b0156253477c827a869710546f48fa9061a3b6c1a5444d8d5613d2034c1b7082a024c28f8513003219dc2a3882b02a601a407890a706ce52fc5228a4b18b231ec1eb818905de01b42fc83571db6286423284e086cf1aac648844c80d3151c00c8b751e56124c258835706b21aac03441b7803219dc81880930a3e144c25781b70f8a05040a3814d06ce396c5248a4b185e279c63d87f119422ecc6cb89d50e9e062c0758727112b084423a89cc8e4f1aac44a8cbf032a159c39382b30392400a3a7cb6b09eb1c4ca5743678f8a05340a380930a26147c0db84af003219dc29b85431ce2365c6578a1913be32844c589d900fa1fc44c0897f13062f0c6148c2f1d6613d41b386c111ce238434590e7110e1c2c3a747c58126144c28f81b7003219dc81887c501d603c407e8a011cb6292c63d818900da021c5b58195112a08bc11484590acd280625780930a3e144c29b85431b2e274c3f28ca1130601c461789e7112a084402789cd867e0cdc3d682d4912b1aac65f819501521c9c15c918b1df11f1604985130a3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fbc560882d156e2f0c003816f09ba1aec31b86330c0e061c0c580cb0aa11726377845a89bb24bc20f89a488b7001c0b780650cee24b481884dd064b05bc03280070cee24b4818832f1696148c1e9416f82de14bc192816f0a5e116a2cac79114ca2ecc38585d30c0e198a284c5a3046215943898509252114be095881910862c1c22fc82d18de027c0c387f1028e32845d9866c88b704ac0b78a6700ca116c00386a909ea136c64893bf089a1cb4151445b82a2061c4c38b05103221fa1aac52307550c9635d812b000e1c8c1928a55156e2aec5e18c4b0c6e210c3ac87cb0eea452a065c6bb0e462954560882d18de061c0c58e07019617e20b7c00b02de021c1aa926115650d560b7800b010e07ec0038343a41225b422d8b0683f71aec855416f800e135c40c84ff0d5224c46f08b5d02a60cbc43f8b07105a25940c2806d0b1a14dc7f883d708be0d52038cabf13e10196003816f03f6149499d86af00ca2d2c0388677125a0cce389873e80e314945a5865705161fbc382853d0a863d3455b8ac1144611745d0882d00fa01c450c826f27ce061a0fdc16f000e0194005892f010e062c4c0897f18f6316455d81fb02a63d040b7800b010e0194003892f0cae03544158c9b132a19dc68184190a5a1d7c89f41fb881a340c3f7867682df001c03283330016136c648852503f61fe420a856f06ae2d2c9bc8b7d02dd07ee003865700ca0ccc00585251922136c5a59379081215bc1ab82bd16fa05bc96187ff0cee1654814416f88122b8c16d82d702de07ea199c3430a4a001c032937908120ccc243c67723350cce292828b0fde1c142a18ab715823d345d0882d06650f4e33b81808687001c0328657125e107c6818677259222e20fdcb610ea2159c0fd424f8f960d0c8b840658256195c003824f0a5e002c29285b71086211c409880d07a601945238ba1184a0a121e9c3d3229618dc3ab84868b6f1494095865715fa2c1c5d08bc3184a31bc508826f0c6623c46088c07037e033c27e846718a514be127812b000e206427a8a6710fe0e14583858b08b720b4841424f8256093a1edc82d218d0f4e3ac914a86872d0c541863282d322046f0409396fa226203dc87101e203f44f1406f87fa5422023c049042100be38888850b9a05a448b4007808e024c003812b005e05441ed88190e2201ec037887f160e2bec57f882d1a9e30a47598201030e498c4d480f10c0a0ecc22d8a6529e6555444285cd02d3232473f8555123d00be2db80930686195c36086cf000e206443f8aff1d662c1c4168047005e04ac6c0820107a6116c29780eb01e203f408185ad02d241547fe452f9b02299c0c388790ac6051c03d952d0766124c58c868a87a7206443f8b07105a2bec09587bf026a0d6c1e980eb020634221e9ca67030e10142b18141228d0d0e04980070b6e206443f8afb15fa2f0c6128047160e20b41008a3b0a5e360401785c901d603c407e810302d23ff45d4849d068607da0b4c5b7005e1044003845b13ea024c40c887f15fe3acc5838965008e054c3428589175213a41b685bb07a6154c0b48dc08b93001c0238093103221fc583882d040216dc57d8afd1786309451d852f08b62bfc759802f0256299c2b1952d0926472a297c8190256231c302934d026a23ac31984ed10c2040c080852e8b6f011c003809309eb206443f8b0707bf20b463782ff8402381a15dc8db115108066c089d91d75011e1008007001600bc049815109ea0bfc0c3818901e203f47b6804729c10806003800b0126080436786bb0d560f7a100c007005e024c09582bb108e2bf45e18201020221f443c8637028e15460a68d668403001c00580930aa2080215dc2bb0aa21aac003800b005e3244049812b0926228c87f822f0b6e21fc57e8c2511e6149429185b99f5e065215dc5510d56001c005802f1922024c2db887f160e31bc2bf85810a6e149429187131406090c0de82bb1c8116de40c80068aa3001c04984ff825630c217fc12b1526353c6378afb05fd13d60958c7b130e292c58282ff85fe16da243ce2311e50f7e49b93de841f03c407e810302020b544e789d5127e044402781c5041d0c960958018805f001c049812b0f66211c58389ed005e002c259808706820af419280eb02060f7c9e943ef91ae0bec36e43df864a040c07e8007012604ac3d98847160e27b4017800b0966021c1a08aff1d662b2c4ec89d5233e414c16a4325805e024c003812b0f66002c0438878805f024c003812b0f66211c5838c6f13da20b4192802f02561ecc4238b0718de20b40a88dcb0f2a37fa192c4af010e3604a6094bf03160cfc0dbc9d90a26147c2378a18805f024c003802f036e080649b86ab11f1027e03888b0805f04ac3d980198d76318a003c0070032107c017800701aa0c942b18019083e2bac04f809302061fbc55b8bc313762ae475987f90d76295430291cb0eb208021c8c211069707541584201800e035404987ef158220b455b8bc31e82027c3fc810300161aec52a86070c0a0c942b180191b022a6c75d952d076627544fa8ba914b613a4563409f8032001c06a809f126643da04fc0070032035400580930fde1c1455b8ac1174220b419280ed01d6027c100849f06671aec5118ebb040e2e741394201800e035400c8325013e03b407580930fde2ae47598ab51852) (ReplayFast.packedGroup 6 0x222450d40a99786427c303862e80fb002c378938680d709ccad3863680cb14ac5ce908d0c122eca004c5fd0b5d001e003800900fa2484032810300d604040758087065e20ac059815313461c142a391ed12ba1abca628493038e07247aa8c6505d6220c1dd878b06b63cb2043c1030806518c36c8b610eda3a6a03ec06b00ca040c07880eb0152206c0598087001610b42a383b906b603e4583864913b201f40a58d0481f30194081806b015202cc04380eb001610b41dc835b0a8e25942dd4087903603f404380f9105a06240a5919713b219245828c3b0e461c8435e92be81670194080800901d602ca054c0650202040c0758007039a1abc19481bd298a071c0e48ef90ace02a4117962903e24362194c329001601ac0048065066a12542508101020603f4078821d01f231cc0bf88c1199a13bc113433580163bbc194c0070d5e0194080800901d6248c37b91db0e750736035800900ca040408180fd01e2021c0e6821d05bb0a9c25680f91c9a31bc51e8cdf225a5304225853d199903e65608b0701f21c8c39089b9140a203435e95f8843b1c245d88c7f157605242658c4b076626e450284610c91073603281010206002400389230d521bdc904806927bd01ae035806502020024075832f066903e65608b070e4618ac421406b800e0194081800901d60ff45bc806b12422d84a31406b839a019408183fd01d603e466e86d920c601ac21e41cd80ca040c1fe800709b632445718be306ad03e6003800900ca040c1fe8069039902ce197830a80d320640348a93160e26a4311884280d3152441688c118de33d474582050afd002603281010206001c00480b3065e031c35d832901f2570403440f9816600240328103000e040419780c706521aecae084dc818f24b42a840b380120194080810301d6001c1b383d30806031c3f78ac1105a31bc17f86af01f206f410e80b3015209042b394cd202d087683185a2837b134c263856705b903e63f78ac118de20b438286bb02a24dc43f289d90cd9031e00480650206100c00380eb018e136c6488ae306ae2df41bd40c7800e0024032810307a61fbc5608c6f105a0bfc1b34009800e04ac00480c7065e206c2a38843160e20b463780f902d344b42bf8ba708ba12544e040f982560024063881b10862c1461d832f00ca040407580070fde1aa427a84db1922065411740c7801203e40b487ef1032031a0b4c00901f224ec0328103000e0ff427a86af09b605a42b740f98012019408080eb000e1aa410e84f501f206540de85650ace131c80b41bd8d5202a40de84c70a1103e640c887f160e31bc41688c302a21504289851f01f100e601c85be8547152409582a3160e210c423880d154e140c2658c851fc10a8e4168c6f0312132ca02866c843b001c0048065020203f407880eb0546136c10e88190c1e21fc38885491eda558c58342a389ea00220e7c103020237a2004c12b0546206c4218b0518761fbc003806501d6040c08082a3065e206c0e7812b10862bec6148d4f160e259407e86a9126240b40a98995001214dc7f882e307ae4aec21f91d505ea27643c88b1514321c2c34340099262040400580eb0b1a13345af82430b5a09f4392800903a10a8e032800702060ffc27f90fa82df147428880d59ad6365c3a48e290bdd019615185f100c901f603e93cc8197051c303866080cb032c06a82a300ca05bc00389210316061c036808702821abc38286531e3a054422f8489149a30ec38f86cf0d6e4df40f9932909ce37842d1823110ea159412186b52429139e26990cf098d122696592f72781117e49083499996518a06ac2a30be2032c005808702de03540038065124241a2151c0cb00ca05bc00389210cee0a8c601832f218a0f4a151c677000e035487c40cb819631ec55d8e1305450c3e0828f7c855f3d547f342a380ca05bc0038a8f065e0d22065c06502de001c49080cb0d5e136c7aa8f1d1fcd032e78e806502de062c03682a3030e050406580070812176c93d82010e0a3ec439084e7158231bc7be42a39e3a2a3a065c007083e3c744908d0309ae120c0658ecb0bea0d5a0b7c45f0be2206422f816f0ca64704324416f88be17c422f8489000e0c3c0b780651e3a061c0c5814100da173c41386af09b60a8c5018335046208bc36282af0d69173635e868a89cf159c1fe92f306f2139a244c00708be0c3c0b786b70e0a2a1438f8a23158201b44168f1d030e0ff40a085c909121732329c1870fe2027c74e43438c922c1c63792cb068617e2324c9b914d917e62bf85810a8635c22f7c66f108512261fe84d11732159c1b8848920c5173e1fe85c909a217366f38e028b93159c407430f82de0194153830f08bd13de26b84f70b19117e0b78065000e0d263549134864b12b4777416f864a05bc003834900ca002c5d88ac1105a2d6484181cd962207347e0416f864a05ba1a1c4951ae10c960a88819030e25fc4c38cf11a9e2c1474592631352211442180510d461de4302868d1ab105be00386a90692019400583430197135c98a4065819605bc032845f065e01a4192923d0fdd01a6003892f134601a42a8c6772061117e065816f06ce0c943f7845f1581116e496903086cf001c49780d506e9032e22d87ef158220b478e845b0fde2b04416816f00ca172406587f9031601b41b340cb88b6)) (q (ReplayFast.packedGroup 6 0x152406e80070f262ce43f08d70855b044c00580e7052f001c00c89390511039e089800b2706039a13bc08b031631ec525827882ff31a42f540e78032039c0a881130016249c2a493ad0032044c00584090bb605fc261840910a62b8c1f683b682ff0064204843d06e2418c1da83ed08f6141453a40e78226002c2a480070cae149437981510e2226dc11b80e702ee12640bf8183130225fc5e18c2923c60132073c525000e039c6f8417f801612642a486570a4a001c039807f282a5122089c019022603ac081810104ee2e3c0bf8325033905fe00c817f171d09de00c81130206100c08080eb04ee249c37b890111fa1b643658fba84ef09dc08980190206100c0bf80192a6a1b642c9858f08ae11f427142778226040408180eb003203e40bf819c8493165c50f419d8806176c94b417f8a9212c407e80f1000e0224097817f185e367c109821102a2386c388825503ae0a744ec83b313922eec6d587f30fa6207c7bf417f8a922924a5f4113822612cc00387b7011205fc0c593dd130630bc4f38d9f20d6084c108834110f629ac0eb844f0612409c4c689da82ff044c2598007011205440c1897f130633c46178007238a02248d581510e2205fc2a7938a8227044c00c89ef171d044e089819d155905fe003815101121c4466891ab1432581c6e241718a76144c2bd4113800e022400c80f9096204bc2a481510e22060c4c0897f130631ec5e18cf1185230bc525829d23c638cc668857b09de39c428f8749009a207c07440f9aa6a2d7203dd53521e501366cb8d6b12921e3430286328033006402680eb02060404089807b02e203e437b829502fe438c65f82410486071c0e4842d07720e243a682eb077903e603d804d000e1ec407c8c0d18c62bfc3138d9f10f5087e37b8cbe82ff044c003807b095e022c0268101020600643d886f709e61fa40f181ab2ba60fec67f41718226092403d40f9800e01ec026862b0c521c8c6d0887a80f7044c02680eb000e08ec197804d01d6001c089823b00f6040407c817080f701ec08941718032013408086f701d6001c089823b0f620a0c1198a37022601ec2a4804d01fa03c4003807302fe1e4c650881113362c1c4608c6f052e0a749268d3e8227013407580070016022408981710966087c64484471e4a1fea10fc04d020200644ff800b02e212cc08980070112013408080fd01e21ec48f08c6d1306328461789e71b3e264410983412292113c8134171822601340758007065e007a089c04d0202006408180eb07fe05c408981cd92561bdc2c990c90b1d05c600c82a7000e002c044804d0f622ab45d88abb1896345c8a48629108d05162578971171a4c1a026c04d028a12bc003808b0f624a0443c818b1afa1a343378983130e13ac4f38b051a9a0cfc1a0874908de11246b54149911237da0a2c1450856001a0a2c145000e1ec40a44145839a001c0a2801f00321ec40368089043e18d442283fd1f5e202c18681710efe4bca10fc00701122c1c582882d1876061c0a0820f0e421bf4488420f8e2619ac90a41fd87ca55b4ab28e290e92365c28883ea839b001c02687b11a4e09dc583851d0a2220b463781872ada2e1a07cceef055a03e20a4c8191edd051641d800681f3124c0fe404d8032002c07c82a70e0203e400c82a70abe006407c892b21ee196400c80f9054e001c00580890f62206c4238afd160e2bec57f8f41178620b46148d9f030a0f048ab89690bd605142cc859717660ecc02689d52a960d841e28b011775050e35b90aa826324ac4b040f9800e002c044818b1306367c8ab87b112fe353c43c861b1351014e16b83e106a1013634d8c75281618ca00cc019126e002c02980070292001c00c8937001602243d8813d003224dc0058053000e038c2028089009a04ac3d893171f820b5c36c881902a23a0200cc0070f6203e40058019028604c40e2c6832061050e00387b10256211c5838c6f105a15240a5924d0afa05dc2898d971432050c07880fd0f26501469c4143800e061c0a1931081f3014c00380f90293007c075812b2a99014e259805281f3001c2d880e316b9013609580070f62124c07c8149126e24d4005808900a6007c0758b2f160e2bfc4168d9f1d6606148ab85eb163201344574149829203e400381c50032083c1e3866b0399006609580070f620062107c0f9000e007c07581c5029e13a426784930f6204ac005884715fe3acc58c8afb18522c1c6378149039a151c2bc85230a3e0e0440d80e90c89073600385670d0640b410f832c838b03e4249812b000e014c00f80eb2a99014e0038089025e04ac3d88c0d160e2bfc4168e4d13da367c759915716324db48cf8007011217ac19f834100a6083c4578184829303e409580070f620404098954d001504c6080812b0b6e211a07cc4930256001c3d880f90296002c0988935108e1bac0038089160e2bfc4168e4d1b3e3acc109896926da22b40d588611a5607140758991280a060a098c0070f6204ac249814b0016022409780f901c604c440688131776001c044812b0f62553469c814913b104c6003800b011204ac3d8883d160e2bfc7268d9f1d660844109896926da22b40ec886116ba071409889908297152464b40f98926001c3d880f9000e04ac59340f98cae040457e8aff17423acc8f88b1926da22b445588610167) (q (ReplayFast.packedGroup 6 0x31644f383f51ffd079e04f805703ca040c00387b70116002c25981e702a620ac0c2898112fe260c7a08c5913ce265474f8f1b0fba19cc72e41e78016015c259809f03ca040c00387b70116054c415818512fe260c62c89e7132a3a7c1a087ed07ea3c6c6b5839b062505163518dd0813f015c0f28103000e1edc04582f3095e05140f389fd1492260c2bc809f24e6150c29e81eb260e19cc34f834107420dbcaa089eb13e217144b18ac5043f166c2f441e7828a079402b82f3095e001c04592b3014e040c3db89e71b3e0d048b1833f0582079c003808b04ee0dd43038c6883cf015c003808b0f6e0bcc25789e7067e3acc3814145828a079402b82f3095e001c04592b30dee029c00c89270206146c19a93df070e172a0a2c05703ca040c00387b701161fe417984af0a4627940a28a49130615e404f92730a8614f4983414580ae0794003808b05e612bc08187f90f6e148c4f282bf058240e44f38d9f1d66087c19f81e726da0fbc0a28185045a25fc2e3804f1a9e17a43218662828b015c6cf81e705e607942918103043e279c003808b095e1fe43db89e5029a051c1f182c502890dd6003808b04ee522c634814704590bce053801912660dd213bc0070bd6367c13b42a58e5e35420f3c0070f6e022c6fe41e583ce015c0f284af000e1edc045854702a620ac1bd80eb054a15e45228a4918b2279c1ea944706810a9602b81e7000e1edc0f281530116151c257882b224e0bcc1bd89d901d60bc41bf80191c0a0a921bdc0070f6e054c0458547095e20ac89382f126ee0dfc92f897f130631ec62c89e71d66292c1ea83410af213b41bd437f820235f21b3c1f10b7109de52489830af2061429b9264845b001c0c2897f18f6353c52585790a7a02ac6cb85c509bd087e00387b7095e3acc9b68b190116279c19f88890a860be4453857910ba29145258a6f185231ec48d89190cba06120f3c21f00ae079425780070f6e022c9408c790b0203f40a68a4913b2079a10fc36704ee015c0f280070f6e022c053837f01d6087c28f8513045a28644ec8d950b8e05344bf89831312353c6cf80ab0c3a17a2116c0fd095e001c3db808b1112150cab68989149205344f38eb313b20d0445389d504590dfe25780070f6e022c0c58d7d1306150c29e89e71d660d0458c837b889233343b08a1886cf0d9c0f28057000e12bc3db808b2676530463c80f101fa29240a68bb313ce3acc4f0833f044a22aa1b3c1e5000e09dc00c8057095e1edc1fd8329066a03ac15280fd01e2001c289826b143229c43c789d8866b001c25787b701164f740c58485130614f46178d9f1a610ca666f88890c76292213bc01900ae07942578007011604040c58c7b14964f549408007011604040c58c7b149655b472d80191c0212bc3db898313ce0d0415e8d9f08060ef41da8373026e004474d914f10b62fcc4ef85991606439a0f2c057014e006400589330832164c0f282770b1e3fc42ae8457077a0ed408d83890fb6214a13bc4b3000e1edc04580a702023aa49ee898305e20bcc61789e71b3e46ac10891c50682064c2f582d50d464f2a0f2c0190832029c499904880af029c00c800700ae029c00c82ce814f0cbc0534113800a013c1e740a78032044c00581e5095e001c3db808b014e040c2018cf51306279c1a082bd0db1079e4f389e113aa0d04873845104590796089800b0a920064053810301d604040ce82770afa044c00580a701e203f408081510e22079c2a48a47148a30946788d4f18523a2c14e81e519424a744d88c2283cb1c440a880070b8e07941bf866083cf152421984990af6291467881e684ef006408980a70202040c075800b033a0ca424c82768653044c0058019014e040c0758101033a147c28980fd01e2365c5678ca084ef1c440a8811300161524053810101fa03c44448277138e272c7598b53057509de00585130e2215240f3c29d193e335a09cc10308062d8416d86d8814f044c005800704ee029a06ec59b05a9029e05381131696002a053c15128d6044c005854903ce037400c8007124e1bdc0a88711014e2f340c38a7116aa25fc63d8cf114963a2c14e956d0afe08cc9e08283050223f44ce81c7118a04e448d80bd1142221c3c985eb0b8e07b2053c6f7124e10240059101033a37a448088fd014e0c348ce93a527ae2352175d07f11dd0aee15d891a83cf044c00581e716950ab605e8ae28433177c31841e78226002c0a8851f0a26001c2a48711055a060c4c0897f13062f0c6788d4f1852367c74591e303ce39c410c85990f561f9c2f487c51bfa193c0744219800e1d24026881f043203a20f3c7110a92222464f81e71236237c4708612855b006408980dd0016148c388854902a2147c2898409000e01b4039807f1bd20c341ab849305d6365c5098ca1132e181c19482ad03da3a2c4e289c9178636aca1487c4855b1c441568b188653181c00385e10bc6032c53e87c485d7222419a871102a2001c17588ab11521e7c2f0832911b6079c3538b5312350cd638882ac8653001c3d585e10bc61b7493487c485d7217c45482ad800e01fc039815116462cb45948bc3118236ac14e8cd70c0e032c2ef87c481cf10249a28b6081bb001c07386b7100e039c089800b0d6e1c8c55a8c29158231bc460882d156e2e8415681510e0e060c2a492af0a22) (ReplayFast.packedGroup 6 0x1c24789875c813f005400e80a7013e01f6492807c813f005400e8925014e301400c8103000e002c044809f081a054c0c2882d083e26047a088011306279c05f84a7145a0afc29381af0ce60e8419b89431e2102fe04f8015003a24940538c05081a054c003800b01120064081882b0c8e107c0c2897f18b2265474f882d13023d044008c7b1ad62c4c345886d11b9029e00a809f065e029a04fc015003a249400c809f180a545c27b409f800e006400580890eba261c5828659181a038c301801d8032040c003800b011207ec00a801d125e00643fc8103000e002c044809f014e054c41581850c8e26044bf8983105a3d0462c8d9f10021d7c8128995143235ac54e83130b2e17142f340a7881a43ea04fc015125e2d7419782ce803b0064003800b0112007402bc7b50279007600e80190206001c005808903f600544988b5d065e071200ec015003a24bc00e8657003214b400587f90206001c04480570316572c4c08983105a2e847a08bc313ce2004137875f074e18cc06784f90fa606e4629823f135e251456287a31c1d015e00e80190276001c00f832f00ad007632b80190a5a002c3fc8103000e022400a875d1302261c5d08c25160a2bb200cc00b002a007400c809f124a268c87b903d103a2904003409f8032005404f892f1345027e003801d0fde2aec625812b181a04ac00c8007003a1fbc55d80150a9605d200cc019003a2e3c00580070112005407183ff013e03ac07880fd043a135c5888b791c063f0204fc01d001601ce003850b17610066039801d171e001c35d812b0e462aec625809f01fa00642658a3510862034507401981fa03c405381770e122e3c003800b0112242435d8723156a30a400a895f19ce252c2a78018813f029c0bb86bb0016001c5c78723158239344168ab7178604ac04486370306027c2cd8597280a499c10540a78016001c04486bb0e462b04726821103b6075c2da8ab518520054384809f01e203f44ec8ca1014e254c4a540a7836a391a04fc00b03b6075c35d8007171e1c8c560882d156e2f0c09580890c6e060c2cd859726f501ce00e801500e624944d5407382020074005809f000d00760038015126201cc6028419038a040400e801500e6482400580071d52261c582898313ce30bc4988089103a1ed4420812b014e124c2c686e9112d029e337868d0f6a0642039c32f00e5015e003800b011204040a8818313022f0c5d08c7b0cae015c2cb81b111ba18dc472827280e700549044057800e0404005808902a2060c4c08bc30cae1f9c364880b1825007600a84110c2900666578a2b096d005605f8145095e02fc02b80730206007400a818b18f62aec5258fd50032029c2c181052781029e0a280bf0286005402b80a70032001c2ba80d2828b015c00380730206007400a80bf031631ec55d88e30e42292c1708fd50fde260c7598d9f18ee143c9e08d6b153a2c4c34d869d03c617aa05fc007003a005403981030316260c6cf89e7014e002c05f87b7096621ec41a900707ee2b2c2cb8144817f015c00e80730206062c63d8abb0fde029c00c94b880e7007400a800700e607943db84af017e08b4313887b14e220b44f68c6f03120cfc1e48e5a845b01cc0f284af000e1edc00a8057003a1c8c6408cbb15820f2461540bf80e6079405f84af000e1edc0a18015003a062c6be9281130614e429f822c83cb005402b801d014e0064003801f097203ac855414380ae007407fc101028501ce00a80570032002c20c88cb00e612cc00387b7003a015c39190ab15821b644f68e3a80e7029c003801f01d6006400a80570832232c855801d802a015c0538019000e0224045800b003e007409d827718f6292c03980d30af901ce0038089001603fc24c801d00fe01cc04580150aea189207fc0ff003a005400380890016015c13b898318f63acc5258abb05c23f542c0872111c6143c9e08d6b153a2c4c0f24277814e001c045801f01d63c7400a41e58d3a22ac0f1cea3115103fe00e8057000e0224005921f0029007605380070116007c075801500ae006425c92c8802b001c02b80ff003a040c00a808b0f6e062c2578fef130635f475989131155005600e810300ae18fc00c80ff0812078c2ed801d014e001c00f813b00ae01b43828721158231bc00a837683c703fc00e810300ae1aec3f787f90a4642ac4f48ac0803b015c07f8007014e006420181e501d6007404587b7095e1b6415e834113d6258c61d887b0c4e1c8a05fc4af000e1edc04580570d761fbc65d8ac1017e078c6378e051bfd079602b80ff000e079404587b7250212bc0c590ab1afa260c35d86b709d6078c116c9e7199a11241a041e580ae07943828721158220b40c580a7003203fc20185db0ace001c00f806d045a37a420183ed14ee4e941f9422d8032029c1868007003e100c03680890efe4e942b38fa483cb015c14b80ff800e029c00c800b0112079408180ff21061edc4c183f7106a4f746cf86a3009e29ac23a8c3c83cb001c00580890032103402b80a703ca03ac07880fd0202444491283bd0fc63ff43db82bd08ae1fbc2718ac1157611944f68d1702fe0cf20f2c01900ae07943f141eb9d8622b20f3c99f0f190796005800700ae027e04481fa80af015c0f28103000e1edc045809f03ce12bc2a381531056497c93b897f1306)))) (q (q (ReplayFast.packedGroup 6 0x62c63d8a4b174e147c05c40cb8032001c00e823b01d6022403f818b130630bc4bf8c59002a149428e817d0a22032c20a81531f42202c32385471a0a0f5c1ad82ef1b860ed41ab82d9092604dcb038209017a1a2c5f482fd1ad5032e00c85110a3a001c00e823b01d601fc05cc019000e02240c58987160a240c2b9853f1b2e35ac88e881680ff001c00e801500fe024c1a68019000e007411d80eb0112062c4c38b0518f6292c28f851300f9024e00c8007003a08ec00a892d147d01fe00c8007003a08ec00a85250a3a144449185f70032001c00e823b01d602240c58987160a31ec525807d817e015e00c800719be365c7148843108a19bc88e402788860d7464a401d865e015c00e8103000e022c0c58c7b15762ec40134057804e007408186ef002a015c013800712420a2202bc01d000e01f4045805680fb01f40038027003a040c758807f0032039428d850f0e12196400a8bb12332561c61d87a7101a293a03ec093004f0cbc00a811f1246009c35680cb00fa04a43888151003a040c003808b031631ec52589831b3e25fc67889811e8200642a481b91d1615dc14e84330472075424984f9045e3fec1d080b905820cc401f8ca11bfa51d2094c07d0196005408f8923003a006428781b880fb0074065810300f9032e00a80270d5a047c00c801d09b604a40678521003a032c00c40cf802a248c00386f7019d04a649182ae804f006400e8007053231ec5258027095a04a42a485768253009c00a811f1246007400c850f027206e2013c007003a006414c8c7b149625fc67889811e82047c0818129004e04f420485db0a921c440a88577053a124c0a184e909f210f41d08ce9028b0af41a8414380321524003801d053225fc67881510e220a7474581db03b231ec52591e51306367c4c08bc30112040c00a8f290e9e10d457385c5135e08f434586070b2e20c43dc85ec804f04a4003801d00320a6463d8a4b1306367c4bf8cf113022e840448103002a04f42a48e8b0e2205442bb91e503b2075c0ed8203053a4e2c92784d90dbe19a44b48027059a2b342e287b8827b04a4003801d00320a644c38b0518f6292c4c08f4101120b7a094c007003a006414c897f185233c408f80150a42143c28d8129092e15d47948b3b163e3a2c388874f03b6171444887c90ef904e600c801d0a36143c09484971b2e001c14c8987160a02240818659017e3882094c00701122ffc00c411f80320074081937282270e9c31988d304b9032e07280068187195c8f8806a814f284c21a899713e2044c0f6401d814e001c04589c3065e005400e80a72016032c06186ad010e0064003808b19ea25fc6788e8b03aa31ec525854917fe15042be84931c0a08bc7fd89d9007e02e2065c0a70186032c00e80a7000e022c67a898117861c440a8832f002a402ca31880b16c20ba43238d3d0ea621cc302894512020efc57986cf100a18da065c0150d5a0064003808b19ea25fc6788e8b03aa15243888151053a31ec5258d4f0f7a2d2c5ff85410a26124c702822f1ff633e44ce80b9007e07b411e85c30195030e00c90b1014f007400a800702a2030c26d80a70d020cbc87a89210fde2b0441680e300da060c07581b281c710541ac82db1d8d029e00e8015125a030c26d86ad18ca220c5d5815100321524197871115c60dcc15780e301d6220405340e3802a24b420a8853082a202c5b0891f05b62d541ed835881870544003808901861c1c39080e31d5d030e00a801d125a105419780c30272214a061c32f000e007400a8415023e518c5b08a7f05b6361c0618352823f05440038089030625fc00e8015082a04fc78580190a921c440a88cf1053e30a46a78015000e2474333891f119204162e2949281c7040407e80eb003a00641978bb1033a2b0463780e30996381a071c019000e2ec455a8c291582230472687090a9203f40788089002a089c4af8255129605dc2da40d39242518a049d21d000d01ce45b800680d31444794401d800e007403980f101fa01a4045821c80d301cc080832f002a0aac0348073803a001c758808b003a01cc197800700fe027c0498151103225ba049c007177e2adc5608abb0dc62f0c4168c4b120a2bbc0c3401d80320054003801d011601f407e810105461bdc4918093019f1ab40674093800e1ed400c8549225a12b4525814b18f6312c346866f15de45e203ec11f000d0076197801507fa0074491807d01d6040437b8b791f661d4403486ad09b62b8c1238b9a80fb005400e8923000e01f435680930dee033e3418740812701f400c8549002a024c0c593ff1afa25fc220851119e232542358e8a8127005403e801d065e01b426d86ad12460ff41be8fb106ae319421d8092813f005426d82ad013d02fe003868d0f4e21e200ec32f003a01a400a84db07fa42840e740a787fa2fe204fc3fd000e01b43c9835906ae572416d8b7d261d01a60348018803b0074197801500fa1ab426d809f046208bc0e381d52c4a029c36784db07fa42847d78282814f0064307807d02560cbc00c80a7108e2c1c4608e8a814f005426d80070bc62b8c00d80bd101a0f7204fc12b00da44bc0c5407d8032005456e8006803b04a400cc015003a029c00c807c803f24949c3800a8033029c005809f0032040c003813b0d6e35cc00f40a78016027c00c80070112) (ReplayFast.packedGroup 6 0x2bf457f8c251d662c642de89071cf223aa00cc5551b2e195c00c8b8f0e1204ac4018c630f4a38a200cc00712a614dc32b841716ba162449984930256206443f8afd15fe309475980150f6218e458c8a9c802b001c05886791dae06a2003c01d010e006402b808902064de41318705000e4e5c00a892100ae0a240034087803a015c38280890206006435d87f91529007604f80190112040c04380570a4602dc2328095039210f400e8f1d16ea25fc2368c290f15007600e8243010e02540e481c701123be42b392150de21ad414140b78032022428d850f00ae001c9e08d970c1631ec52b409f8112007400c80070276027c11d4095803a52ea045c59b01510226044808b00ae48c4003408b80ae001c3408089002a0254045892121e9022e02b87050032001c04586bb0fde3624560814d028e20b4637818b0fe22764650866c812b001c04a8056813f015c00386b701160404855408980320224003801d047603ac7c480568113005404384db0032001c00e823b00ae022457186810e0a046c071806d1445022600a808709b60064003801d047602246c68fae8113015c38280870d6e288c04f8db0810f015c00c80b7010e47b404440b780ae209c00c4087817e005404480b70196248404340cb817e022405b80570196007416e40b7a01e015a044c057000e02242f880b68197015c003808901fd02fe02b80190fde0f7c56040b7803a006400392a70475024e21c904e80e71fe41aa4057802a02dc00e892d00ae1ab49ef86eb00ae024c03980190a42032c37480b700ae007400a874a816f0064039800701261ed413f86eb000e1a0c00a80570d5a00749a3409380e60064003801d047604ec00a80570d5a024c05b84bc812700640498547003a015c00a8073000e08ec09d80cf0a46151205cc177123a247c464846d1929024e00c8073003a015c00a86ad000e08ec26d8a9f0276083a03fc5372491015e03f8057000e01cc05c829880ff007400c8073000e0a6463d8a4b00ae151c8f2897f18b201fc049882b0112054c1eb82450dee260c6cf8c2f050206aca7784be812701cc00c8007242602da02bc01d00fe005400c8073000e0a6463d8a4b00ae01f437b8923130630bc05f93de80fb148ca604057803a01fc0398103003201f402b8409016e1bdc04940db892e150c2bb40b7803a006405b800680fb007403f80730032148c37b807d0812024e2ed80e480fb006428d850f000e0a644c38b0518f6292c044810300f901fe00c80730a42001c14c8c7b1496007409d94c1047501ce00a80dd0d5a01cc496801d11f2037400e8015228201fc0498019000e022c08080da81bb01fc049815322f202e663d8a4b0032151c8964093802a007404986ad01720d9c09487130ace48547208ef904864ec205cc015012600748a080b900fe024c065c019000e022c080818b13022e84508865718f6292c00e8c071822119c29e8177259633e4055c0a90b36165c985409380e6100c00a892d012601cc06e80ab002a24b403f813701fa03c400c84ad000e022c00a826b298204fc63c8b471492292c0a689e713b20ecc65089d51322032c08f812d0ce20b5436b8424825b1e8c3d7812d1fd61d2209bc0ab00324cec03f40dd8156006403f84ad000e022c36840ab80e6100c00a892d0156024e78f8092815701fc06e80fd01e20064003826b152604dc63d8a4b1c0e44b44ec814d0b8e02ac30e867a826f001c00c826b14e2144c28f84ad0116360417f82010766292452589f5185e279c1b4860d025b1e8c3d787f281bb02e403f8019000e022c0c58c7b1496260c6cf89e713022f0c289851f095a381c0888cdf1ce2365c4e980cb023e1f9c02687a30b8a19c406e85e8823f1b0434540cb9b3e30bc29a8006817f007400c84ad002a464c5c540b980e6005449680190a4a00541a440938dd23da47de875080e701fc05c8073003228c400340738172024c03f80bf019e01cc5838c6f105a006400e80150a8e05a205cc01501261ab400e807f019602e41b381290ace047c77c8ffb025a06f2094c4d3202d047e00e92488173001c045801d002a04040c58981130e2e846128b0501720d32065c0150126007403f8007017e1a0c87c80cb01d61bac15a40cb8a5e006205fc015003a001c2d98018812701fc00e8015000e024c1a680191de201ca049c01d000e00541a68019095a001c3da808b025601cc69c8879160e27b4637833f225a012c0db407f803a006400a8007012601fc05f831f228102fe00e8093002a01fc00c800703fe08ea03fc019000e007411d8093002a447c7d784db0d5a2a7c03f80bf069a0064003801d047603ac00a812b0cae16dc421824f108e202c88e809f25e628bc3de8c77087e119c25d4093803a006400a8007019604a408f80928253005406584150032001c044807f003a08ec075817d0252054c18f925f12fe3e8462c880b0a8e33847fb83d682530054496841528c63fd45b040cb8032001c03f801d047603ac02b40bf8a8e156202bc019000e02240c58987160a31ec5258e2d26ce02fc29e84a300ad02e600c80150256195c142407f8032001c00e823b002a01fc88f8faf0a4a450203fc01d00320054003807f019602e408fc31f0dee3f5c072c245201902e600e80cb0032001c11d80eb00fe005405c892327ed02e600c80070112)) (q (ReplayFast.packedGroup 6 0x2e843cf87051056477c05b86750f1a25244cf89b5019e039444485531b3103966cb845d035e3fe2067c82b1852477c2d38c710182154c0ef81ad035e1e4205bce450f8e07846384089800e005400586bb00ca021c62d872315723acc55d8d171582393455b8c250032022405b84b3011a2c6445585eb04222224442805103de079c3e340b7800e158c0b6907b21ee21245744089800e158c0b684170f6e3b34076408780ca005400586bb003204ac49a8b91136643dc55c88c709661ecc28340658112005202ed14b0eee4c6200ac007082e002c00a812700ba021c02b80dd0166019449984b31036029202ec007002a105c02e8933291a4ae404a405d800e005420b800b025600a4904801d0f621c4440c883d15f62bfc6148eb300ba1b0405b85a7123a36fc54e88c9142a2f4205bc007002a00a420b8819241200743d8812b107a2bfc75985370a9e155498b84931632436a02ec007082e2064904801d0f6204ac41e8aff1d662bec6148afd184a006436a88f3269a217c6df8d43239500560038015082e0a3a00ac0070032105c005801500ae0374026c7b10256195c40c883d15fa2bec57f8c251b3e3acc36a88f311e24d348d988c923963a648d8849f1cfe17ac1028c70802b04ac32b80190016005490480bf1036155c02687b5011a56d46f78afd160e2e8461289ed11e623c480388c900ba03d40838bb3143205dc2288f4480bb006c13782730b36259a026c007002a105c30a40158256195c00c80150f66013440d883f15fa30944798861016d0136003800b0032105c026801d800e19e404f81170baa41da00ac0070016006420b804d0cf20054058801c809b206409586570f6220f457e8afb15fe2f0c6128d4f1b3e3acc36a88f1269a1e3c4b488c91126320c8e54019800e105c005801900ba1aec0268127019e2e3ca4683bd18b602cc1ad82bd125e1c14415871915822aec55a8ab913da1fdc6148eb323be038c259808d0f6e0cf48cf93c92119038e0038417024e0ef4a6192c51f69033e02e86bb003204ac69b40b3800e049c20b85930b1e3fc422b83bc809b001c005805d082e033c5c78c5b009a47a43f78ab91d66146429587b709662c649b680b311550136003800b00ba033c5c78c5b0fde2ae47598ab518522aec68b8dab156e2f0c28c852b0d76006420b8961125e1c140729077007e01344b480cb0f210136075882b0f3e1eac071804d11be40aa072c007082e4b147498ff105b234ca071c00701d641dc01f86fe819f017400c881b0256532a02ec007082e017409380cf0cfa523473283bc819f001c00c805d00ca049c20b800b103600a402b80dd096602969508f4480cb001c0938417014a43dc83d8733055101760038417051e001c03280dd082e015c28c852b0032002c40d812b00ba0234ada8c2d15fe0bc46cf8caf139e033a06ec007082e24c460240cf8f6a0234259812f12d20b547a2405d800e105c03280570256006440d800b0c2a1ec441e8afd15fe2f0c6128d9f1d661e3c4b4805d0197127c857405d8a322e7402e80f517650196003841700ca54d4b0e4065800e00642ab85190a56195c20b800b103604ac05b86151262164c95c8493017e02343da95b51e8a37bc57e8b07057a2f0c4f68bf9200e0cfc07587e70c6e18cc2cd8064817f001c49886a90cf2513205bc557001602dc095881b0aae002c05f87b1107a2c1c57f88c11b3e25a40b08711271502fe0038417016219e400ed06d0352329c83b806300c2001c058835305b620a200cc007082e002c00c8127003a05b42b18ffd0d2a0694260819f0b1e021c49a8f65109202ec1dc83bd1bf20dc418b847f0639021e0038417024e05b40cf806d034a3ff424985630b1e1a54005805704a61cb439988b70572438c58381d5035603ba00ec019012a54d4043801d241102560038127082e164c2c78fc12192116482b401d800e00640938417003a19f491383bc803b001c20b8019024e1c440058095013e023425987b3025e206445b8afb15fe30a4759801d287d027e0038679236d02560038019024e105c5ae86fb2a6a025437c867f0c290256003801916ba54d40958417001624d400a871110321ec441e8afb15fe30a4759801d123a247c46388c91112472c2558610803b006429b854f0aaa4c5c30884931c21006600384170032158c2c7801d241224bc0958384803b001c00c84170ac6162400e84930b1e146429586570016025449a8c5b0e4602343db8ac115723a5c7268eb304222c64455847914350256003856302da105c499812b0f66206441e8afb15fe3acc02b8bd1115611543df813506b6451a02bc0070cf241f200ec00702da2ea438d830d068e41dc68540198cae006400e8057012a482202bc00b0966015c04f8b8e80af001c20b80bf2a6a19f402b88570b263f041f48457076902fe00580b78966027e3d9812b0e22206441e8afb15fe30a4759891d118e472a04acb8f02562f5a00ec01d01132e3c043c7091032200a00ec0070032002c20b920916ba0054499871110321ec4095883d160e2bec57f88c11852367c8ec891f0f1e25a444486be8033001c28c852b0cae105c29b80570256006400e8bd72411006600384170a6e015c2aa8d970cae006437c86150e12200c51a8e2880af54d42c7401d801612cc2aa85190cae04ac3d98819107a) (q (ReplayFast.packedGroup 6 0x49c1de405f802a004c022805f025624dc04480070f62151c0938c5f1b96124c258907b06ce2f4c152822e8113001c33c903080bf001c0228127002610040b6809f04a6067c03687b10256206441e8afb18522c1c6378afd184a005402f80890b4e15ec24c84a50739022600387b10256206441e8aff1d66367c5838e4d15f6049c00980150a6e3ad425880e50f1e08443b58e7280bf001c3d8812b103220f457f8eb31b3e2bec5838c6f1c9a049c00980150a3e017c2d380891cb6354a044c4b10f1e0844065936d1ba1017e00381270a6e15d475a8b190f1e3d1a022c007002a01142a3852500be195c00980590cfa106c83c907b02f201b425787b70af637741948a47149230944f386d51e363e4c33a87c680b31ec445a4045800e0114009816d0802195c00a8525011219f483c907b034a12bc07590770e2615ec02c8e370565022602280150a4a017c32b812b0f62206441e8afd160e2bec6128c6f0b4e15ec24c8e7c808b00540098045000e05b4200867d20f2069483b871300b22ff2022c0150a7a150c292805f0cae04ac3d88089103220f457e8afb15fe2e845e18c251a9e367c8d986d5269a23cc47887c71b7a46c4430890d1c36179455280450b36070a044c12b002a1494646805f800e004c00a8c5b0cf20074095907b0a8e206c25787b32bca15e2009c0150a92004c35d87090e462adc5608ab5184a31bc614805f012a022436a857b094a0bac46484550f15022600a854900261c2435d80890e462ad4614805f012a2ae47598ac112ca230428f8513019e12c424c878b02c23a1c44380a6819f2f4422a82ba812b2084551405f800e004c35d801500be1c8c5608c6f024e152404a857b095e2cfa04ac09500be004c35d801501121c8c55c8eb3156a30a456088c10e12152428f8513019e12bc3db93c905764db422a881f1b7d033e003812725562e0c0b58bdf04660eba04ac0130d760054044872315723acc55a8c29158231bc55b8c250e1215242588e4302e22f4428f82bb08aa221c44486751c0a18e454e4089927202240038dea81131c2435d854902562efc55b8abb156a30946258c290f82478c217851f0f8d017e00a91af002500662588c408027001c00c867d0836004c093825300be3ee48c64061800e523202fc00700be004c00c81270ee6094c20d80612066329c05d80de80c3001c0098019024e19f417b8007024e1bac695405f800e004c00c81270ee601b41298141002a1524057801d0162442438884b1105645fc05e94f1148a29246788c59185230bca1093a71586387a009c0070032106c33e80150a92149404482a110561c4404a80cf00260f9c07184af17a641b43b98ca720ee018402f877f03a62fda071c57b1b162924759936c802715240b0882b26ee1c4432b852501c62d1c5a18b3d118231bc5418dab1a2e30a48ec8e87284215ec33391e305a211ac02884a50dc2004c72540e38cae149436a91b31cfa12646c540cf800e006404480950cfa106c15081610e2200542b6882b0cae14942a487ab0f6e2f4c836877301d641dc4db806104660d4c1ab83b10926053c2bd8d8b0a1a291c42f88c5184a23ba04ac007083619f405786ab0ee6069c83b80630bfd022600380150a4a006433e8549096215ec5238a45149230946178eb30112021c3cf809481671e7c32b86d511e61f1c722889d03b21c3c8e84095800e471432b86d5185233c405b871123b21e34a4283b3119212d2043cc250cae2c6406580871cf9022600380150032106c33e80658a4a195c2a484b10af6291c61286d514923acc5228c290e22478c0328b191c8a021e33a91ca80cb001c2a48525096215ec5228c290e22478c67891d90cae291c61286d5149230bc5d08c6f290a231c5288adf0f76019442a880b256e36fc31481b1072d019632b86d511e61f1c7228e9903b241ac51980812a21006600a8549025624dc00c8065010e1ec4044881b107a2c1c57d89651a9e30a4388816103ea546c8f1882329c2344417188892bde0c4418389dd13e1022600a89370032019404387b1025615243888819107a2bec57f8c290b4e367c759891d123e232444480890ed64d5a044c007024e4db426a8b3e810f001c37588be80cb0054095854910323f94a5f401d800e100400e4019802a00643d886570a4a04ac2a48711103220f457e8afb184a30a42d386d5236623c48f18a6e8033001c00a89370cf2006445f86ab1ab9006600a85250a9212c42bd8a47148a309461480190256005429286570a9212c42bd8a491d662c6490340198cae04ac36a87991c8a20644ac4015802a1aec043801900ca02cc497812b1a6e001c20b816d098100660038087024e002c00a86bb082e0064059893501c6316ca4683bd096602343db835b057a04bc382871915822aec55a8ab913da36ac68b87f718523acc19e89690f1e386c8cf80cb0f2257a200cc087002a1aec00c8b8f177e1c240958935156e2ad404a8c251852155c40d86d511e6217c6df4087800e005420b8065010e3014497812b000e105c6028c31125d021e0038065002a002c35d808718b61c8c55d8ab5157236ac68b8c291d6602240678969019603b4382878f0f2103b622e8e1081cb31c46fe82051631033e0038089002a1aec00c800b00ca021c62d8723156e309436a8ab518522aec6d58ac11c9a) (ReplayFast.packedGroup 6 0x171c3c188d703560efc34c42ad802605ec0228015064a0ab2157c5c524510ab602286bb002a1c2438e8ac118de15242be80450d76004c0bd80150e121c7455a8c29157636ac56088c10256147c289820f02c23a1c41590010cce1e0ca49420f8a4a0594107837306e206243938fb0841f0594107412b89fe011207ac2ad000d029648f83d70f0a524a022c0450346004c496805f82ca340a022c015008a151c009817b103621fc5838afb15fe27b46378c291b3e0ad42568579014a1ed404690071bfa40dc738819300bd029600a8045103621fc5838c6f0a8e004c0bd82b5095a15e405288c115f6353c07a8127034a04ac0c182af044504ae28f8547103621fc583896525762bec6148d4f025605040e18d11274e004417a8e710b2a381215ac015008a151c40d887f15f6029458388c118de353c07a8965024e06040c482af848223da0c0c1b9024605040e182e305b23c0a07ac01302f600543888bcf1c0e50845d386070ac1029e0d280b101fd029602280a700290116009804503460602022c1b7008a053400e80f5024e048c1568015002605ec256881901490ab60a68189015a159c16b80fc800f001c68542ab800e3302154c0070d290a9600387348547001c837408f800e023a04dc00701350a8600390608533001c7cd4297800e2612148c0070a650a3e0038d148517001c17b4289800e3b32006c00700190a1e0038a5e850b001c7c24283800e2e0a140c007217909fe003896a84ef001c9b4426b800e41da0bdc00702f5099e00383ac84c7001c459425d800e3e7a129c0072555093e003884a848f001caef423b800e0b9211cc007296508b600394d0844f001ca384223800e442210ec0071dd1083e003915a8413001c1484203800e48b2100c007271107fe003942283f7001c6c941f7800e4b920fac00713f107be003943683cf001ca1241e5800e50d20f1c0070df5077e00391ce83a7001c56441cf800e43f20bcc00702f10726003906c838b001c83d4099800e02620b5c00702d5070e0038c428243001c09041bd800e1c5a093c007024d06e60038412836f001c20041b5800e10720d9c007188d025e0038096815f001c05740b1800e02c20d4c0071c69069e0038c0a834b001c33c41a3800e19f20d0c007109d06660038198833f001c5fa4191800e0a1a0c7c0071aa506360038ed08317001c5e94189800e21420c3c007080d061600384208307001c0d0417d800e06920bac007082d05c60038be082db001c68c4169800e2fb20b3c007081d0596003841a82c7001c2114153800e3b520a8c00715a1053e003840a829b001c0b6414b800e33ba0a3c00719c9050e0038bf6827b001c0b3413b800e059209cc007031d045e0038116826f001c0c64115800e0452094c00702c5028600380a08147001c0514123800e067a08dc007034d040e00381228203001c0d140ff800e06a207ec007170903d6003801d002605ec00a8839000e01140b680f110a202b42b382d7170902b6003885106e6100405683f081e3001c6859077061a07dc56840bd89a2159a022c007002a0114009817b003a02f4256826700dd03be46388c91fb102f640c80150a9202f43da9572817b001c40c8711002605ec00a8549025601bc42880bd01de15ec5228a4b19e230a4625891f08c6247441e95c9223a23243cd8cf9163608f414d81d916dd03be003885106e610048ad406f800e049c200819f17c20b6403795de81cf165c2f640838106033e03b8bb2815b0d145c240958b2e21ba02fcb1f0e92224451c4045802a04ac40c8e3c8027001c00a8013008a1aec02f812701ce106c62d80ef0a8e03c4382882b0e322adc55a8ab9184a30a42d38eb30f16025470f91df23c622241df80ad0daa36fc22a84a526da3dd43db81ab17a637cc0a78734815b1c148f183bf178624e435d851f11be033c9ab86e1015a3dd2078c5470d762b5a077c007008a004c02f80e718b6005420d81270d7605b40cf87050e322ad461480ef08c6520c35d871915723acc55a8c290962390c28f80f081df001c022801501ce106c35d801300be049c0b687050e322b04726819f00da14dc75a84b10721039e022812b01ce206c4218b0518761fba073c0070026017c0938045002a10040b6819f01ce1aec077812b049503c628980ce81df001c56b80ae81cf001c200805f024e004c0b6819f00da011409586bb002a14dc2a1853d1d6a12c43f78ab715822aec6128e4d1a2e084410981d5037e39546578a130482262c4cb85f32211017e00a80450d761c8c5608c6f2bda001c02280150d76004c292805f0e462b0463780e71c8615ec24984af17a6354c83b830d073d039e003801302da011400a86bb0a4a017c06f872315723acc55b8c25083614dc2a1853d01e203d407784af0446354c073907681df03b436a8b1901de22aa07ac00702da1edc7668d5281e3011400a87050a4a309a077c4730cea39f206fc00718b5017e02280150a4a1aec09580a700be1c8c3d889b3156e2aec55c88c7119230946258eb323961b5441e876b093218f2053c12b0a8e206c81f405f808a00541458007002605b42008045002a14dc02f80af19de50d408b8d930561017e29e85430256149435d84b1172226cc55c88c7120e3acc8e58799261901160038013008a049c02f841b04a61dcc621802d000e))))) (q (q (q (ReplayFast.packedGroup 6 0x167425987b30249027e04f81a5013202fc35489310665034607b835f074d02fe40c804d002621fc57f8eb300161ecc2598b1915fa30943fc88f111e64b8c157409f805e2064026801310fe2bec6148711005205848ef810b0cae086c05f4099805e2064026801310fe2bfc6cf8b0713da2bf45e1800b0a5202643da808d1bfa401ca4580f8813300bc009852d005214a428b8819009a21fc57f8eb315f630a458389ed15fa30945e18f410016069409584b30f662c6404c80e9023e154c6b54099801601342598acb002614a404c839902120ce417887808133002c02684b30026234c8e54043844e04ec0e18223024203fa017c14f03ba00bc87d800b009a023440c801310fe2bfc6cf87b51bfa3acc3fc80cb12b6386c616878f2512047a017c02f0ac605340ee814f10320134009887f15fa30945e1800b0ff2069404f82b5023603ac32b87fd0446026431b88f31192035c3498dbb08ca02d2017c04d1032004c43f8afd1e821fe40ee890f029e2bec6a78711189200bc87d800b009a02343da8819002621fc57f8eb31b3e1fe4065817f185900be0ee814f10320134009887f15fe3acc57d8c2915fa30945e18f4117421fe404f82b501d6195c05f91f12366234c6b780d100861ecc6de802f05f22a920eec14f10320134009887f15fe3acc6cf8afd17862bec005852d0a520ad487d87b50f1e039406580f8809b004c3fc81b5009a1aec3828719156e2aec55a8bc3184a36ac614824d171e0b3c0ee82d511e6216c15484d7090624bc2c88c9311750aa600987f90d7623c446388f310561c14971886105a2217c08491b11b7e0aa433342d583ba06d402687050d761c6455d8dab049a2e3c1678ab518522adc5e180130ff214a44b0892f05a20e6416a885d0f5626b216ac82b00261fe438286bb0e322ad455b8bc3157636ac614852905a20e4c09a91df15723acc22a89171b32236c2a988a50f3e4942168c82b0e0a1aec00987f913761f9c2cd85971b7e1c34154c55302be1e420eec1b5009a1c1435d800b0e322aec6d5824d171e0b3c68b8ab7184a2f0c5d08ab9156a004c3fc814d0ac60b4447888f3118e232411f8b5d125e4b8c42f8e992362077407582a883bb3acc00987f903ba1e7c3c780e50c2507763e386e10dfe0774514423f821647cc139826f0c66114c119860718a608fc23289af19aa36ea168c563029a06d42968961055204540d481892436212408d42cf834202c40c8811b028205340e1882b006a422c33342c582164024139424d89fe01360da804d0346430a026c24d105601340da800b002621fc57e8f41184a0b140768614858b06d43fc80b1014e030c07581c300220484019852d0cae2ccc1d592e3003623cc8d9845105770b4c83285ae849b01340da800b029a162c2b180c301da068c499947b023616445d48097031209346dd40ed80261fe440c87b1107a2bf457d8aff1e822f0c6128d9f1d661e3c0728969019603b407c8e7d0d82047c9ab89d7076635ac1b580f706c60b4c1d440f98ff2145c15d40c3834a02c408d404d836a002c00987f90e220b14026802901f243ec15a88190f6220f457e8afb15fe30946a78d9f1d661e3c0728969019639f4360811f11ae0ecc03dc1570cc90136162804d00f6068c4d0407b82c2155c415801302161c443fc887f1a22546c57e847717423d045e180c30755013602681a300f50136162800b036a0b3c0268614859f2064009810b058a1fe40058657036a0694058809f017e046c0a08171002200d41678ba1178630941398637236623cc97184530b5e294c52c8c6112a653c2167ca8b21165382162c1b50016004c3fc852d0a2e14a430a802901f2206415a87b1107a2bf457d8aff1786367c759878f01ca032c15dc64b1ad615c408f8612856b069404f8227024205c2157c8c710be4bc48e542ad8a46291c6b2420f80da01e43f583a70c6e0d7c326412b926240c2068c3a70c660344aa040b38ae218cc00d898f0127166c5d9408785a627444f840459d6612c45e88c2f0a92004c3fc88f111e6231c42f8dbd02323a940ed870f1c66178451440158a92004c3fc84b10af6291c5248c6f184a30bc75980b3010d004e00a801302f6011435d812b055a024c25687050fde50cc560814d1c9a31bc107857b0a6e037c046839084fb30945d086bb234209cc0d681af1ad6286452d8cf901521b9c2d7420f808a004c0bd80150fde2b047268093095a0ab40958525024e037c046821303565312077c12702f9024e156812b002605ec0228015041e1c143f78ac115762ad46378d171852024c2a3882b1c3e40042bd91df1e522c7c13e806d016203bc3bb82ae81df125c07788910b321a842f3427d84fa005400980450fde2b04637820f02560ab404985470af6124c152427d802605ec00a80450fde2b04637820f02560ab404985470af6128c24b8ab518522aec6d58ab717421c1435d80eb024e09ac139803f035a1e42049c0930ace054616b815129f5024e0a681650512024c0c48373028e360a049c14d02ca024c01b92f2841f04ac00982ad02ca05ec02280150d76149410781270a8e037c3f7870510562adc5608abb156a39346d58c2908c6387c80088db11060ad403681890146090413e81ab16ce084c359934a856b049c1528123173205040e182430cce1994008827d0b86) (ReplayFast.packedGroup 6 0x286405a802101ee04242b8815d19b1008635d89bb0fce025200ac6bb1c8612c42a191cb0f3e1f1a008c0150346059c01081d3006206a432b8011125a1ab46ae8280806305ac0ef4011801200443db802f095e00540d181670042074c07580130a461fe405d8031029a077c08d81a900da06f44f280d701b20b0401a85370af2291c5248bc3184a279c759863323660cfc58c83ee806b05346c183f11caa122c7b94031802600bc29187f90a921c442bc8a47148a29245e18c291d6618cc8f1936d16321b72010c015034600bc00980110012148c256804d011a00c422d85490e2230cc8968a45149230a461789e71b3e118c01a86cf0d8207d454e8b8b0326008497d8bba806b004c01785230ff215248968a471e82243c5228cf1184a2f0c5258c330e2223c4464803501d603dc64c8cd8806b184c370815d05f60152018c011009a0024046802f095a00540b381a30026148c3fc87b7006205340be822d01d600fc4f290c1057e00d41f1811f01e60ecc01e8579023229141b28134807b150c1e140359bfa352c58c4031811a00bc256812f0f6e004c29185490e22038c40f8118802b00440048015006a00c4009802f1032156c0a6807e806b002400987f9005e303457e8c2517863d043da88190a46042c32b8a2d0f0e1ff4482801b074e234c47986071192165c1b7807110dd00c600987f9005e303457d8c291a9e2c1c6378afd1e82206429185490e2215e448e8c490942125446487f50b8e0574333401580261fe4017803d18190046009802f0a461fe40c38035034601140858657002a062c0e9811b028205340f3817102d61c440088031006626dca068237046a124c26d857b148e29145d08c25063633c413991b3193e06fc9854015806a068c00a892d21e5005601780350346011432b80130216061c00485230ff212c400a86f3029a064408d806d012e062406b80d9012214dc2bd8a47148a29246128d9f1c3602da048c14d030e36ec67483f0806b004c0178523103221fc5838afb18de30a401a807d0d82195c04385490e2215e448e891f02ee02e424c83cc810f062c0c781a903e23bcc2b3832c80fb2064009802f10fe2bec6148b0718de2bf461280090a461fe447888f3119201f40758253031e079c3888579123e227c05c40359032004c017887f15fa3d040048087006a03b43678657008a00ec0cc9303031100ee0a681870a461fe400386ed035201cc1d3830d057a0d6c1a780bd07e100d60048087029a2064009802f10fe2bf461285230ff223c447988c910b600d401d804500fa03ac00380970312090404885370ab502466dd8e55056e1314247872d0e5222f2043c013005e20642a4855a80fb1fe4291887f15fa30944798bc31e82241400d80730226166c2288086808b061c0f18115035206240b5811a8077004c3fc802f0a46206443f8afd184a23c44648b0718de3d045d0810b003609cc03980db2b4d00d640c8013005e21fc57e8c2515fe148c02280ec8013004c017852300121aec01d8f511ab602bc0a6803502ce068408d403b830e02c401a81a1007601f426d80911eed01f60178009006a068449c90f28077004c3fc802f0a46002435d8705030e00d40d08797156e309447888c9158231bc5e18ba1016201f4721857b09263ca41ac83571e962c4c05a81a9020205c401d859f0bf502d63fc86bb11e6042c16286e7137501f601781e7023500d627f8009834a00d40048167056a013405786ab03a6046c0a6817102d600c460c404d8cae004c085802f0a461fe403e95cb03f2291c6378ba11e823094137827300e60e9c47984f9019a1a5c1618feb06de27c42e88435143e515438581e1146500260178013006a0694291881910fe2bf45838afb18de30a402686a901d202bc07c80090d9e1b0437281210af2247424a88c90169048629185430a7a02d2004c819005e004c43f8afd184a2f0c7a085230ff223c447988c9001103e6009802f0a46042c3f581e702e215e40e38b308013243c6b7801b02261a4c00440e9806a004c017852310323bc443f406592fa04a2026c819005e004c01a887f160e31bc57e81a50a4612bc49b87b30af2008c13d810b206100d60d2802f030e02fc02680e5056a00d40328486806b02c40c381a50d56074c0618601006a05c2072c187029a030a05fc0b1030e124c05f84b10122026a05fc187034a08a2026c819002600bc43f8b0718de148c2c0402f805e03a45c78163009a03948f4404d817e00bc38286bb00161c6455a8c291056477c026801301d2058c5c78ab717422ae43fc81a10086042c29691a104fa26f424d82f10aa607844478972817f03a405f80e5125e073a072c02f0e0a1aec005871915723acc55d8d17156e30945e18ab5009a004c3fc87b701ca032c8cf878f01f239f2074c4ff005d02fe0a7802f0e0a1aec0058719156e30945e18ba100261fe45c781a1029a158c021852d0ffa23cc464823e8177166416187fe813f002c014827f017640cc3b7817c805f00bc04cc9330346058c681402f809a002c00987f9103221fc57e8b0715fe3d0461289ed12ca367c0178099121e034404f87b5011a37f480387ed017e23c408f83b31ad6153495d40bf8ff22324a4587f4813f004c3fc804d103221fc57e8f41005e0264068890f15fe3acc58389ed0016069404f86cf0d82)) (q (ReplayFast.packedGroup 6 0x1943324021822618dc12489f0802700240c38537204215240f3800d0a424922006c537030e408429b818703ce15240568289000d0026009802f0a4600242a3800d0d76344a00ac5c702be449495d401182821bb2006c011001a195c3608013005e00242a3882b0a461fe400a8033148e29145258f4118b2353c625890f01a24aec68d8ca10346391c38585c30b4e199c0b0845a802b004400686c10d9e004c01780090a8e20ac29187f900423d0448780d1002a29145258c591852312c95d8d1b1942391c385891f110e1aa40fa4015834a00440068657002600bc00485470a4615e40128493095a537c21380af044e2a7c07f4011801a1b04009802f0012151c41585230ff200440198a47148a29245258f41184a353c6148eb31896346c0d182770b4e391c00a803110c223b4463803500e603ac3108bcf047100d61658ad90f3e2522018c11f18521b0401780090a8e20ac00985230ff24d5c6b588ed12320d7409a8e98802b00bc004854710561264444891911b222a2008c1a5001a195c3608013005e00242a3882b0a461fe40108f41006629145258d4f1852312c68d818504ee029c02180eb03521c445e78959075600fc6d382cd11ad0036009802f0012151c41585230ff20044006801500423d04612890f01a223c447988c7119200cc5228a49149631644f392bb0fea0ecc983817710d604b47488338802b00340088013005e00242a3882b0a461fe421784952b3e0bc47838a47148a292452581a31e822f0c6128c5913ce243c06888f111e64aec4ca88c719422ecc1d98141161e04b49e18339041e0b0c34485a710dd003601780090a8e004c29187f9004230940188033148a292c6148c4b002a0032019c013005e148c6b280088063004c3fc802f0a46008461288f317863d0400880090a8e20ac217803101d6042c0198a45149630a46258d1b034609dc11c92e310be5452019c013005e00242a3882b0a461fe42bc86d30926125c234827703161ab4688822f02c20652018c0130ff200bc291800901a2151c41583ab0fce18dc2cd859705a6273c4e98c61127e2c3c0af937710dd00960d28013005e00242a385230af2124c25784ad29be24b40578201045e1c5403385d8802b39f43e3870b23c500460d28013005e00242a3882b0a461fe400880211e822f0c61280d111e223cc4648025002a03ac08580310af2124c25694df094202bc11782310fea10d40ea81c702be4aec4d78203141a08f4238403180261fe40178523001200847a080d1121e151c4158a451496316462592bb1a361fd4430886b289e031a00ac7f9121e1d7c8b38014804b004c3fc802f0a4600440108c2511e600247a080d1121e2f0c0d2854710561254acf82f1148a292462c89e7257626541e8893f0282294c00a80eb071e060c0368336802b18dc5da8a9680230694009802f0012151c41585230ff202c400880211e822f0c61288f111e6231c464801501d604240c180a7028206146888843160e2bec4b28c6f1a9e0b8c2bc838f02ee1dec6b595ef06021d2433388690e164d5a00ac61700290086009802f055a0022008c0b1034a004c01780090a8e20ac29187f9085e00447a08bc3184a23cc00a80eb014e060c0c281411086344458384691c5d00561d586370eca1a4c01282ba8023004c01780090a461fe45238afd0da6003668d82768013004c017852300221aec68980110d76002401780130a4600346ad814d1ea214dc2a18015004203ac018814b0fd619fc0b34031837a02841208263056e085435c8f26804300bc29e85430026003400886bb0a46008455b87ee80431fe47a08bc30ebe4b5c089401580221aec01780130a4600346ad87050ff2042c0fc8797227e2ada006c0110e0a1aec0048013005e148c3fc8187001a062c00a802109b600c40a6818f0dda42841ac81a9057a2504133879703aa2adc5608ab517423d045e18c2518de09cc13783a911a626ec3f3857b037e1a5c8838d55236211b45134031802a008400680110e0a1aec0048013005e148c3fc8797156e2b0455a8bc3184a23046378c2911e215ec464817701723254412846b053e05040ae86ff01d6094a010c0110e0a1aec0048013005e148c3fc8719156e2ad45e18c25185223c447992e308c6478c42f87c7177629bc63881e90ae21bfa00ac00d0316061c00886bb005e004c29b81e70a92150c151807d0236005426d90a106ae0d646748b7d0066003c7e180d91132360c42488ba802b004438286bb0012004c01785230ff21c6455b8ab5184a39f41a58c70801b004438286bb0012004c01785230ff21e5c4d98ab715822aec55c88c711922f0c6128c6f1a2e3acc4798015001a15ec0bb8f29092e2864589802101ee15c404185c70f1e179c3ac8094801b00c400987f9005e148c00480110d7626cc46387050f2e2adc6128ab91d66005455d8dab158239345e18f41174223240c385370a86242c01a8047092605dc624803b1b2e06244f98241001a0dbc67481450745011e0a68187008e1bb403681890422090492e40478d761fe44dd8a550fce166c2cb86070e1a019403b8046806b1aec3fc810b234209cc13787e70e1a06bc943403180261fe401785230012004435d89b3118e1c143cb8ab7184a2ae4759801511e62b0463788c117862e8446485490af605dc79484971626) (q (ReplayFast.packedGroup 6 0x41c3174013830e004c0938b791f661d445be802517524c5c7e48152804b1274010871a8027004c0048819000e0a9c384800b0e422ad46148abb1b562b044608ab717421adc0128959006201ec89e806680f708dc14d907304d9019e0038009054e1c2440c800b0e422adc5d08013156a30a4012891f123a231435b8c310d1a19bc0998455050e06bc5d4826d06e2307a012c0070d6e004c00482a70e12002c3908abb18962b047268ab71742153c2aa80251862559434680d4804b12ac0d7820d051a09b2009c819000e004c00482a70e121c8455a8c29123e247444284f118621a343378a16802720640038009054e15542a7870900161c8455d8c4b1b562b047268c312aca204489e868d01aa298c255844b041a076c14981d70ba65382003c009004a004c0048aad000e25b45838c6f0afa01ec00480671246004c55685210dee24040a688750ace492203dc00900262ab44b68b0718de001c2be8819000e004c0048aad12da2bec6148711123a231403389230a42549203bc009123e247427d807680cf0024556801312da2c1c637800700ce15f203bcd97006a274c3a287d1074e0e8c08482d280cf004c0048aad12da2bfc7598d9f15f630a46a78afd1786206432c8007030e148415a87b10b4e011c388808709622e5c06588ab0f1e4f0444285710dfe1a3c54e40478a1e146c004891f123a22249e080350c0a197c54e85c70b2e15c4318403591123e02018c60700f5004e0048013004b068c5444013807600d401280091032004c0bd8aad000e1c442be8b17148a30a40a8891f123a011c01884970946019a009c0e50e220544009406f9ad6286458f80831bfa2242033c79b0f4e019c4488b151426233454c40678f361e9c40c871100aa061c2e181db00ce13a411b88cd1f620a6cae4806d139236ac68b84a90bce0574049406783b6170c02a8d971432252404186050cbe2a2c5498ba11c9a2304105829f053606b412c825500670574a2440318e2220642bd8a47148a29245258ba11a9e30a46178d9f1896247c48e871110320154018883d0066019c2e2865f0cce188c30f815d17d209ca033c8190e22015437a80832c0e2a72019cdfd1116020c37a40318e2220643d3879b0066581c0e5815d238a08440ed8bac802700245568007030e069405880bf013640a42bd85c11f6229141b88d4f27ae199c0098141020100960a88031003a00240128711103200d4556800700aa019c037857b09260aac08b8ae280e7286421a8a9d166a165c3638d9d0c5901be388881900aa019c3d88009148e29145258ba119e230a42d38c4b1602247c48e883d11121a34337894512922cd44678e47086208dc36387df1abe09b2033c7b1103212c42bd802b1492292c4428c2f1b3e312c8e2878f107a2ecc37a4035806a00ee01280f105ae03f40c4403580de019c0048aad000e061c01a8127008e2de42688e02806b05ec38888190012144428e8055006a125c7948d7116762c4c58f80830076211457d8aff1852367c48f891d1bfa22443a388ce8077365c40c80090f4e1e6c88e80d510da181457d8c4b11ba353c614865f123e170c89940358a221c4440c80092ae600ec01a866f08522472037c06710320024556800701ca02fc04d87110b8255cc2bf8a451496353c6148c4b0cbe247c42186050eee1a348a5406780122ab400380670f62349c5838c6f00de049c37b8d2b297e071c141406f80ce206400387b11a4e2bec2d38c29160e31bc4608afd1786002455685110a3a55b4a5f8d71086a01bc4ce8b350e22476448e8071028205741298bb303da03ac2cd829b2bba097c328862e80e31c4457d8d4f1b3a1992037cd6904d6063a033c81900122ab4003818701ca0ad405f87110a2214742bf9573148a292c3cc87a51852312c18c80d480ab181c8ec81570b55013604190b3134e345c3c789691765011e0bd81270dee01bc69580a303a100ee3888819007620f45838afb15fe39344608c291b3e476448f87110f1e47145d98d7103b2223c023403b8a3a1444388881900121e6c01a891f123a524c01d8047808e27144e38bc3185e0844106807704ca09843094047853e0a6c0ae825f04ae096c309820d1c9a2a1a01dc51d0a221c442e1888f1ae210d459a8d9d0cbe2a4c72688c1238a08448ec80ce806b2d545a88e4d118236ac8ec90b300671784041865f0c0a5722018c187024e30046f48171012e048a015cb25115500960a68567015a1722010c2d902e1004e08185be800f061c004853720421524003800d8346300a003c5370012061c81085490026039429e854303ce003432c896d15fa2c1c57f8ba11e822f0c6378d9f000e0084924810b0d8e0eac1d3858106b6110c8a3803d192a365c88387bf0d1609a488e82071bf9008632c924902160eac08986370c6627d4ad3860719f2066a003c009001a061c29b90210a9225b457e8bc31e822e8432c80130a7a150c00384a50962365c50c818f010e27cc08880eb02260eac1d386c7220e0272003c009030e14dc810854901ca1ec4006896d15fe3acc6cf8afb1a9e2bf45e18f4110321964009853d03ce2c6401283ab074e00841ad86cf1b060fc48a387d7061a1efc01880870352438c47f800700562d9a018c6c715b200be01e868a804b061c07580f702121bb4129806d0bda22ac3c7861d1226) (ReplayFast.packedGroup 6 0x1c0268711000a05ec00380031036155c004806700c601643d880450a221474422849915fa2bec5e18c2912b24c6448e80350cde01ca033c6b7177e15ac8918ab511422d22031c1b9034a029c061826b00c64902002c0031036001c002804d8cb209d2002c711000a001c001881b0aae0134249806b00ce1e6c3d380692b0e2054337807a80cf000c0038005009a124c03584970946206c2ab8845116a2c1c57f85111182367c6cb803300ce25a46504069801200144918003000e0134249806b1036155c3cd87a700d2220c45d885b00fa01c448e407d96aa2d446378c4b0afa240c03dc5111fb101c624b807102b600cc833800080e3125c03889030e92255479483070a223502038cb07189639344608c6f11ba019c2be91331ae2076c041925b176501a640d8557123e546c5aa866f18de1d24034857c80d706e4058829106ae0d6417782d92c2e06942df9028809b001c001881b0aae15fc5228cf1185200cc98c891d118a019c62f800700063bbc2ab857f1496312c5248c2f000a00243bb804d1a3633ac37a406782aa474a026c0b103720694491819f205247ac0b94005800e000c002881b0aae52fc5258c4b00a629146148959148e3d045d080090cb2042c290883f074e1e641b08bbb12922cdc0a4924f0d8e2a72022c7b118bd0016388804480030f5402687d109f600040028c66808b000c003881b0aae52fc5258c4b148a30a462c8cf109622c040199319123a222402240538d1a0c0a026c3d707aa0c1c3e895e6808b000c40d80070aae317c48187a50e9225544fb830707ae0f440aa84fb06d9001e00481b5000e014c49480378346340a003c0030052000c40d80070e1225ec00387090006206c0058721156a30a498c8abb1b562b044b288c1001205845e794e10f0635d2019c15b2a45004e4418ff2800f06d430a8003000e1964005881b0aae002438881611086546c6228d11160e2bec442888911822594614829f0b0a24740eb88cf060e277459a4007801224ac0058003103606d42ab92b90c2a164c388816109262ea402a84e9000e1ec4026802b1672221437a883d15f601c462e4007a7ae069405880a7018609ac08180631051000e0048187000e004c02985db006605342b380450006005e12e82b08007004c0c38033029a01140c5811b0342002400380530bb600dc37685670e0a1adc290871f156e2b045d08c6f04de08cc15b8e5503aa07cc35c843d0d8613a400b80030a8612642bd40179242348c5b0801680071adc382871f156e2e8413981ab1786234c1378ab91d662ad463886b12b3608c40018607092626fc41881bb1d4901160048013030e001c02985db0066159c0a687050e422ad46148067008a01ec0358df91016212448e88c5281d01ae0c380530bb6159c0a6807b07e2011401b818d174a2d844248b6d056e1bc436188fb1a4601ac1c5407b8ace0534674843d04863792035c567029a061c2708ce9090206341f88e55174a2db2033c0070012061c00980530e0a1c8455a8c29158231bc2ed8033006e1adc29080210af6390c249892100d6005a010c7050e422adc5e186b70216234c2908ba104de008455d8dab0012150c29e803d143233e40548067052e16643a488250b8a197c3038c5280cf1c143908ab717421adc010803d021614848d08ab91d66002425884e4806f159c0a6818725e601ec1bc818907e24e9401b4033800e004c01980670012061c0298eef092601f203fc8c51dd501f60c3821d214206a4141406b90162d8448f888317cd019e009800900ce001c5d88ab51852061c02985490026002449080070e0a061c7d0880b16c224744398b9280cf001c5d88ac118de00240c38013018a014a019c0670012061c003801300a6152438286b70216148438f8ab715822ad45d08f41178623046378c29106e09cc67d857b088a00cc0358c9508da36644058fa080d714840858273088a234c8f184991ad6365c3a489f30d3e0dbc03583a8806714840858273088a47cc24b80332715019e0048187000e004c0298067024e067203dc187022e04f41b983b720c60b9c6f140678012004c03d8007030e014c2a486b700ce15ac2498ae3022e0a3a03dc1871f42051c5b081891fe9019e35b8ad680a72e3c91b4049960e2c146378c3b061d009600489491b7a2cdc80d4013800e0094009403b801235ac27240258cb230c2010c10b2c19004e0038025024e061c5bc8fb30ea22df4009867f0042025c6f44021830e0d4c01081008027004c0128127030e05440589018804b00ec00380130012009435b8723158231bc0c3854900a619fc058804902a23ec42bd837109264f5c1ab8f4b16fa09ac6ec40538392078c0b5826a8093004c0048025030e02c40a88fb106e20124091802117f501260098009004a001c0c3826b1e96124c7774025830e135c58880531f81004e012812701ea00940c381271f662de43a88b7d0026049c0c5828305b2091a009c0130a9223d400340258026001c012803b0d6e1c1438f8ab518522aec6258ac118de230440c85491c8636648f189590af6222445084a5107a1a3433786f508aa267411b8d1f053a01240f640258076004c28e8511000e1adc00487090a922efc55b8abb156a2f0c6d58c29103200c46cc91e312b224744448d711ad6298c59d8d9d0cbe51fc2e38bb30b36)))) (q (q (ReplayFast.packedGroup 6 0x1d2459b895500c210cc27d80350001018670f8009119d015e0bd881b0a22147402b8b5516a231bc6258cdf0066365a02bc17b0a8e206c0048e1f123e015c5228a4b18b2353c6258d1b12062114019868d0f362cdc6cb89451b3a11dc4f88e250cc9015e40d8547123e387c004857f19be3ca46cb8b3b163e36740198afb1a9e327432f403392065782012c1b5058d001e001881b000e19644218afd160e2bec57f8b051e822f0c4b28c6f1a9e30a46cf8c3b0066151c01287050092400458089791112221c02b87b1008e03442bc84a5011e287403b899313b600d202bd001110e222438289790a8e2c040308579094a1c6450e868b14ba35aca3f835d0c420e9a012c005004a002402b80638dee091438981fe80af002401286f7000600cc2a380051036001c32c884315f630a46a78b0718de12c42bc805700a6018437e8245052a403409b8439086e58aa030c50f0a36151c0048b011c3e247c444888700bb4f046b58a6316763674a3f4057903619644218b0718de151c25885790a1e146c57f8eb31b3e259457e8bc300121ec45cb80cb0f1e4f046b580b30d1e1392029c1a5008500ce01280031036001c32c8843160a30ec57d8c29160e25940028009036a04c438289790e321b3c01985371fe2366421f8889110a221c54e89e11432013e1ae8993006b0f440af8306806706d40058589175213245ad40258006206c003865910862c1c637800500124e340da8961070624aa003c0050372001c0198127004a0a8a019c003000e002c2a380330e0a1adc65b871f1a2636c42528499157614443d2879918960352019c003000e002c2a38005037205e40c580570f62349c5838965030209ac081813903e21c4c00582b9241e42442b440078006001c2a381b9000a016447a8056800f06e40028009038a04c433f80b1000e049c09180259802070a003c1b9000a002409887050006206c7098abb156a312c61480070a6e154c2a6858912060c140299565092603540d7819710ce0092003c1b9000a00240988e13156a30a455d8dab156e2e8438281c50cfe000c40d891d1b32221444380070d1a19bc37a894514c62cd4a3f8d9d0456188c27891a0800f06e4002800902621c147098ab51852000c40d891d156e2e8435b81c50cfe02c400384e909e213f45d4826f01d60a92003ce131576312c001881b107a1e9455a8c291b3222144448dab1582259400281c50cfe02c438281b9000e048c0a086651046199c3668748800f384c55a8c291576312c55b8bc301d609ac52a803f0c0a1c1441e86370f4a1e643ad85a5004900160018557000a0614027882b0e220584003818b09b60d5c13b82ef26c60f5a003c0030012001402781610e2220ac00380330aae00d4777872109462b0455a88c112ca30a47438fa7014900d64908034809f001c0018033000a06142ab800900c6062c027882b0e2205849bb805d00c21c8455b8ac115762ad45e1896518de36ac61483d51aca0e540234061831606140d189270dee03fc08d87410e7a06a4362905f28b9017600491c7034609fa027c0630316001c0018033000a061400481a104fe013c11380ff035251742498ef4806b068c01a404f834206147694035830a340a019c005030a001c0018557001200cc02e817b009a1c243908ac115762ad446089651b5630a401a806106b620ac0b0937728423a1c01890011c3e0f6427e823d08f2013c4cc40358012001402e804d0e1205ec0038003105600d202ec03300120014003800300ba1c243908ac115762ad44608dab1852018c490813f10560584a108e872002387c33384fd0209018e003805d0006155c384810c80bb0024002804d830a068c7694033801200140c2800700060a6405881a11a062154493880b0e0e00cc01a812701fd00d60b0855700121adc38f8ac115762ad44608dab18523a1c8dd8bcf0cce256498c891d08f201440f691bd1b3900ce0048005000e06cc0c281a11a06249c42a8707101602c414c80030aae1c845608abb156a23046378dab185200cc2bd895926322c044448035024e30040308b7910521f6c5e540359ae2298c0b085d30ccd00163888007006a000c40d8659009a01740028843160e31bc6b2850f1962110457d8c291a9e2bf45e185572a3611b464a8959008d017632c9114800b00d432c8005009a000c40d855700121bdc35581a502d21ce437e816112da546c6888afd160e2bec4428889110e25946a7858500625384af793491b9a47ec3d282cd10c616943b44035800a01340c580031036155c0dc812702f6048c0a080350f622114583896507aa0d6c030403583720014026818b024e05ec0048003000e155c01a893d1552521c53083bd0922124c2748b7f06ad0136001881b000e155c026865925ba017402c8cb11086128c5838afb15fe1c440b088c112ca30a46cf9319053e3e9c1eb9493040a29aa02ec04d0cb2001c0028003001205a42588cb0809b001c00280031036155c026805d0e1239dc77787212b0e1e6c3d38ac1156a19bc3a48c6f18523ca42468efa80bb206c2ab80090dee0824119871102c250844e48cf1139636ac6258a0b148a2d4c4118d1b05c615fc48e868d09f6161a02cc4b10089013600380050006206c2ab80350e1239dc390958711ea2ad4346866f1852017201ac1270372029a002c0031036) (q (ReplayFast.packedGroup 6 0x19644238b0715fe27b46cf8eb3163222b4009808d03261fb400391488027002c001800500021ecc2598659108e2bfc75988ab16322c1461d8afb1a9e2c1c4f68009103225d438282a712f229cc5658dcd0cbe181446b80812785001604c80091256000c000800b09661ecc32c8005054e206c41f8b0715fe27b46cf8eb31632004c044808d03261fb401291488027000400186590f66002400282a7103620fc001810b00021ecc00584b315fe3acc58c8afd1786196445688ab0026221431b86330d261d8c36e40058006196400087b30012002c2598005003202346068b0715fe27b46cf8eb30fda0fd48a48b19004b001c45640198052053c15a400580021ecc00584b3000619644238aff1d662c640858afd1e8228b45d088ad0196004c40c8004802700043d9800b15fe3acc06584b3115a2c64001865902162bf47a08a2d00121b1c761803b0a2a35ba002c10b0cb220dc00d8a190d262a72001c00902ea000c4948005171e164c2c785630cb63fc2001c001001612cc00487b300260a9c40d884515fe367c7598b19115a000c04681931e8a452422880078b2e3b0a001c0010f66002c25980090006001c00982a71036211457f8eb311562c1c4f68acb160a30ec57d8d4f02ea1c144bc87190d9e0a146e681410ccd004e00580090006001c00087b30966429438487211d6e2b0455d8ab9110a221c7268dab1896345c75988ad002602340c9821308a60102009c00b024e05d40008819107a1a3437a8fa914c6088ca3f81230dba050434b8667042601d42e94007824e05d40e6400380021ecc00480050d6e1c8c55d8c4b000636e4153400380021ecc00584b3000a1adc3918ab91d6622b458c8abb1a2e2b047268009000602340c991a92c0e3b0a001c0050e1200043d9800b09661adc3918ab91d6622ac44280cb115a2c6455d8c4b1b562adc5d08009103220f434686f514c651fc31186dd2342219c4198237000500160048175204224ac2c9800b000211f477284e2800731442984001801200140008019004a001c49081850006062c26d825d17de0d640e38fc328d1000e0048001030a001491b80030032009c003892100221c142a38cb50e42124c55a8c2900261e2a00cc0090002001c00280110e0a061491b80030d6e3d640048001030a001491b8003000e004449087050d6e1c7c55a8c290f16220c70f8ac118de393455b8bc30a8e05ec14c813f1a0600642bd84931fe500ce6ce91a7112100660bd88c511061adc28888fd0d66319435c8493098a2e6412881a70a020ee4075826b027200fc15981d5041a06c402b87470f861bfa008c1a321f1001e00180090002061400292370a8e001c00c802510561c1477b818b04ba009c01980350af2291c5228a4d1e8231646a78c290b4e30ec3c591e31c3e25e4539888913c22ce402688cf0e8a208c0088da6809b20ac0274035800e0014000818500321c140048025246e146c28780351112221c50c8a73156a30a40048005000200640128185246e146c28780350086221c01380070e0a000c4158547156e2aec5e18dab008d010e339869f08a900d60028001030a002491b80070032000c77b825d004e00cc382882b0a8e1e2c0158b4f16a22d4c3cf87ab1d6636ac61d88a90e3225e45c48b091d8629442e18a7a8067062c24991e6804f06840214025830a48dc2ed81271802070c15181230312090485a4019800e000c0048001030a001491b85470d6e43540048001030a001491b80070d6e176c001854700321c1406f882b0e462adc5608abb156a2e845e18c6f1b5630a43c58e1f111200942bd84a5004e13a427e843d04da07cc0d58142804f35ac50c8d97167633e46ce8665028205640af82a3194203ac04540258a2214746b58d9716763674332814102b2057c1518ca101d6166c3174019801200040c28005246e001c35b80030a8e12c438280190e3a2b0455a8e4d18521e2c44488871ae226747fc81b11539001e004804d0003001400180091036001c0128547000200cc01a818b02f6136c12e865912da08bc5f78afd160e2bec35781c71e8231bc614867f038640043f580610af20e9c1d5846d004d01860018009000a001c0128001006600d40c5817b09b6097411786af0cfe2fbc0e381c30fd625b45828c3b0e0a1c6435e8afb1852387c40d900115fe367c6a78b0712ca2bf45e186590a8e146c287805706c216143e783d102b2197c31884770bba023a02bc8cf202256da01ac7050a8e002477a8e131862128c24b8ac1156a19646378c290afa387c2788ccc80671c142a3881b00121adc38f8d13196e25ec55d8ab50a2205ec6258c291e52240c7b08e1e80030014004800100c6002400086f7000e1cda000c0030012001c012800112da2c1c637938c800300240028001024e0c2a000c00702f6001400490f9034a000c01285471036000438580350afa22d45238a4b18de1e6c3d38ba11896240c01983bf13622c3c72386c703622884060843110d900d640d80090a3a00d45258c6f1896346c481884500661a343cd8b0f1c8e21b41df86c70362288201ac51d0a22151c40d80090afe337c7948d9716762c4c58f868b00661b1c0d8859715f62c145128c2910da1d0c3a288911fa500060018009000e00942a3881b00ae15f445a8a4514961e6c3d38c591852312c70f89030066) (ReplayFast.packedGroup 6 0x3d146f7897720b22c1c57d82f51c9a353cb038823059100760ba8925006d00660d286e91135003e492814f20764082006c7211b42064a003c3610ce60e9a002c5112391000e0008003095e001400785470e0a20ac00387b7005622244428887001a007445680190af2291c5228a49149a3d0462c8d4f13ce30ec95d8979005a391c8b18865010a44a436d4019801a00140038003001e151c382882b000212bc3db802b110e222428d850f2782010c5398ab715762ad45e18dab1852011a006c001000e1edc002800f10561c1401380190006151c2578009024e05941dc83bd06b60af40068ac1165a2d5438c88ad1c3e1b3c03f400d93da25941a083d500da05040914007800e006406f800f1056001438280030a8e000425780090076003400e8041115a00ac01e8579148e29145268f4118b2353c6148c3b2576387c4bc8a73167200b46e684311b3a197a01ec003001e151c002870510560004257804100562214003801901be00ec006801d115a002428d850f007a35ac43184e48083001c00c80df001a00ec007882b000a1c140018547000212bc3d087ad007a15e45228a4d18b2353c6148c3b25761e2c70f89790456373432f403d8a36143c9e08d6b14c629cc3a48abb0c0a36aca3f400d8076000c0078547000200142578689110e1e2c5aa8b4f18de3acc00685788077003c41580050e0a000c2a38001095e002421782f111121e2c0158b55169e2d4c3d087ad12ca3acc61d83d1115225e41b08950805b000c000800f095e002401d8ec306ba1a7cae74027801e00140008003095e1adcae04019800600042578019001d00765968b2b18de30ec2bc8a732781003e00e8007001e0024012c25d070e008e0a682b0803b000401187b7000a000c25786b70e462b0455d8ab913da31bc68b8eb3115a22ac58c8889110a17e42c080e113b62a74a45830910c60102007c00100461edc0028007000612bc04680250652003c3828c270e42146c9e08ac1157626740888e4d1a2e17ca007c023004a001c0028003003a059c0a68001095e002409380ef2202048c1de802d06423a6c382800f109232d402d818c804b00140018001011a1edc25780090d6e1c8c75c8ac115762ae44438e4d1a2e3accb0391ab032607aa00ec00100461edc0028007029a000c257801d004a093c6068b0715fe2c146378eb3187622ac58c8889004e00f42bc93c10e0a29ca01ec005000e008c00e8025004e00043db8003095e05341278c0d15fe3acc455888916322c1461d8b0713da14f44898a7313c2286415f9163067201e41124027829a06dc33f80ee804b000400187b7000a1adc1258723146a19bc5608abb18de312c0fe8844803b00740124023800e053401181670342009c057811a804f0014001802302ce001c01386b70e462ae47598ac118de393400084af15ae17e41f28cdf0a7a267401e8ff9036200ea01ec001000612bc344803a8047001c0a680010f66008c01280af049e211c5838afb15fe2c146378d4f1d6630ec02280050e0a25e440c80010f66000c2578b95115622244428887143a003452e857928fe00f443286dc808b049c0f74025800a00043d98003000e12bc004880911ea0ca4a60853d0f9a012431a4023800a00043d986b71b61007600180050d6e00043d9880911ea3ae463183e50a7a1a343378454801b000400184af0a36143c01d4007800a000c2a49489000100160048005001a000400184af003a011400e80050012001c0a6802304ba442a011c001004a000a00ec0050012001c37b80030002014c00e8427048a082200ec1a5000a001c226800100061ecc0038009000a349c57f8eb3160e31bc57e8bc3003a196425780230af2146c28780cb172a00ec122868f0d260a5407586368047001c00486f7000a05340d2902f0a6e008c9a3403d805e000a011c72b2521001600480070dee00f4011881b0009008e00480070dee008c01ec1a3124e3872011c003004600042a486591b95008e00080230f6e000c2a48009000e1bdc25781271a560a2cab881a28047000c2a48007000212bc00482b5003a059c3d988190e22349c0118afb0a36143c6a78c2912b2478c48f891d1112017201ac69f05862ed42cc8aa0800f0024003800d0012001c0d189270026000c000854904f2291c5228f4118b230a402f810b0a4220ac38881611602311448e83d5210e1f44467869f10ed004e0b38d02800f000400184af0f66004c01a80070216148432c877115fa2c1c57f8f41178631bc7598a2d0af22c6401e85430a7a365c4f981130d8e1a2a01ac0130002000c2578044800f000400187b3000e349c5838c6f13da2bf45e18819006a004c25785a906861604ab6804d05de0cfc020806d00f20214346859903de2ecc07586070c6101360db814d07e20dcc9fd81bd03f60792020c33f067202145f940358026000c02c8001004b1ecc2578d2716f63d6a00cc7b318bd004e00087b3000612bc00985210bae1602009c00300021ecc2578c5f0039001e00180010f66175c13c40058002000c2a487b3095e55ca001c009000a000c0b18929171e001c2c9858f1fe21164a5d4007800a000c5c7800b000212cc35b80070f6e02343918ac115762ae47268d171d660844b0385eb1632032c0288dd0800f000c0b18009125205b2001c00b0006000425980090f66))) (q (ReplayFast.packedGroup 6 0x1c1403c80850e32003c38280090d7a391c8088ca102b2208a00ec337071a0f4200dc7a30f5e0bc403c80850bc200645498965274e0f440ac91848033199c32f81590c0a35b200bc0030012004449080010016003c382800d231e068405786af03ee005c2498f55007208c200bc00b001e1c140068cb48023000c000800b001e1c14006918f02f625b45828c3b1c26003a006c00f0e0a002c0018001001214dc2a381e70a8614f4006880b103e2064412829702ce37e46c182ef06b6034c00880170d6e1484085871f156e2b047a08c6f10b24b443a44011895a0234a3c931f0e410036005853d0a86003c3828005000200340088019002e1adc290810b0e3e2adc5608ba118de09cc244858119f212840554017800a002c0f385370012005a00cc011001a002c29e85430a8e003c3828005000212b400e808d0e4200845608abb1c9a31bc68b821329823df4225899d022217ca008c00d0016079c2a38537001e1c14002800300120a5c4b68049015e1abc4bd825d1caa1f64117400d801614f42a18547001e1c140018001001205ec256872115822aec72689ed18de345ca60801107960234490800d027e33346cb8d31238a274c32040118002002c007800302f61c143908ac118de530455d8c4b0a8e06dc2a181e700120a5c4dc8a0502de3ea409382230245003e002800b0006000400489230022206487c81a50f6a211457e8b0717423d0463780190dfa1c2c007801f02f647f432c86cf0dee14840858579074e28b400d8495220e3554138401f801e00040058009000a000c008881921f206943da8845160e31bc896400f80321bf400180090b42003c00c870b0002002c00480050006004440c90f9034a1ed44228aff1b3e12b47a2808d01ce0afc01740198002002c00480050006004440c90f9034a1ed44228aff1b3e2bec6148d4f160e31bc4f68afd1786248c00f891f123a220c0148659225a1ab4015802716722c7401680191b3900b632f85c51122125423b857906720cfc1cc82188057002400280030022206400090f9034a1ed44228afb1852007c48f8aff1b3e353c2e1888b0cbe522caee86070c0a166c2cc8d6c80530024002800300222064000800b21f206943da8845003e2c1c637912d02f5007e000800b001200140018011103243e40d287b5108a2bfc6cf8afb1a9e2c1c6378afd1786151c2a1853d001e007400f8489004f004487c81a50f6a522c008865921f2069449185710c261b3c08e401f9b3e170c333865f0c0e007c0328085043d007e6cf948a803b1ed44228aff1b3e2bec6a78b0713da12b47a2808d01ce0cfc16082c3057e37f41f78d970cca197c4ef804b0b8a0c22007c00b0002002400280030022206487c81a50f6a21145838c6f02f65304005800100120014001801121f206940bd808d10321ed442284ad15fe367c6fe80e71e8a11240174005800a5144000800b0a921c440028003001e05ec00e881f104a08ec004882b052e15f42a0857f0a36143c0878d6b001a1d2200ec00528a20014a7f80010016000c007817b000a15042a4857d0a1e146c6b58b1f1676007c00e87110012353c6148d990066247200fc01d001e00140018001001605ec11d87110a92002414b81a102c208042e08667152623044b28c6f1d0e4e9c95d929f09110076007800500060004005817b04761c442a480090d12007465185c315822aec55a8cb518de36ac61484a10afa197c6cc891d0a1e181402b401d852e06840b082010b820bb2009c6b721a9003e002800b064a0002002c0030012001400786e90501003e000800b000600140bd80090e22152440c865912da2bf45838afb15fe2f0c4f68c6f1a9e30a46cf891f123a529c0b487b5001e004a00cc4e9098e3192009c7110062000400585492916004c28785790c9a043c2f640138002522c388803100161524004864d0bda02140878ac5176615e459a93c11b3a11dcad58630801f00043da88190e22170c254888b0cbe57740ae86190c3a1bfa002c0090006248c388800b0a92000400281a3002605848968a4519e23164614942110563a1c1ea83d7123e247427e81db0fa250c44678aaf162900160058001095a002400189230e22152440c912d2ae6291c5228a4b0f6a1e743d48ba11a9e30a462581690d52069448f891d1086220c33794f7128a1d5459a85c10cbe187c31180051b39002e00580190e0a00240018925001e0a8400e896d160a30ec38c86cf15f630a440c85371fe2247443a88c511f5002e00580190e0a00240018925001e0a8400e896d160a30ec38c86cf10320e0c1fc84cd173d00760ba8c04803300240018925001e0a8400082a70016037487c865912da069457e8b0715fe02343da8f4113da367c6fe90070fda039c00c86f7003d006608590231435003e005800f171e007400c8028803b00240018925039d006635b88190e221c8455d8dab00622ad46148c4b15822304726800300022f5c89c89b9140a19bc2818a99162a1a940408c3e801f0024001800f02c2155c41580290e22002c000801d188a006402a802702c6068c04f4027821600040b0855710561c4400186590f6a56d4a8d8d1115fa2bfc17882f51e82367c516806e803300240018018803b0024001800f02c2155c41580290e222494005800102ea164c2498019011a015400e87b52b6a) (q (ReplayFast.packedGroup 5 0x367c548833b0bd2197c160859711ad004600080030016003c382800d0012005c0098005231e2134010800702f600746cc8019021e007c0088da11bf9006e3c285c507a2563411089eb0b36258c2f4401180220004001800b001e1c140068009002e004c002918f109a0084003817b003a366400c810f092a007c6fe8cc50035007e008800d001e1c14000800b0006463c0bd801700260024002884d0042001c00e891d1b3212542508891162a2c745098571119a2a6454e869f0d7a02ea00dc5c31bfa197c38c8a690c42187c07d4011801a003c38280010016000c8c7817b002e004c0048005109a0084003801d123a366424a84a10a1e4f040088d6b00462aec59d8b1f1b5600ca00cc4950942463c0bd87af0f46006c5038a0d1e822a4461d87190022006435e815f0db50076087849509422d345aa8b531e8227b44b28c3b2576004400d958d0646007c17a801c803f0d741b0835f211a1a7c3fa401d87460e84339869f0ae22eea00dc7af0f460cac8b483d08023143c6b58ca30b9a1c7a003c0130012000c00280010016003c382800d231e2134010801702f600a45238a45149229346378f4118b2353c61489e71b3e30ec6cc92bb0022006c00c801d000e1e141e883d706720d740649306800f224458a8b1d0ae2001c01a8a98803b170c32f85e50c321c6200cc7af0f461c6435e91330b86197c00c861f121d006e00680010052291462c80130012000c002800b001e1c148c7884d00424aec6148d991492279c00b817b274e11dc446815907a20d8400d82170671006e3d7801b17764c1419b4011801a00040148a4518b2004c0048003000a002c0078705231e213401092bb1852366452489e702f6146c287801d278235ac0138023163e0044160943106710076006800f0e0a00a45228c29123a36645268c3b1492279c6a78c590026002400180050002002c8c7884d004205ec23b888f003e0072009c0030002002c0078705001a463c009817a8053002c006857e804f4f044a78bb302b20f52011c00900060014000800b001e1c14006918f109a00846b58b3b0222365c00b817b0d12170c37881c11aa203ac0d4803f0046197c5458a93151a2f0c4b289431062305c0ac8bb28047005c00180010016003c382800d231e05ec00486071b3a2ecc9838e1f010a166c4ab40118012000c00280010016003c382800d231e21340108b1f002e0044490817b0f5e1e8c3a483610ce6181401188911b322d345a987d51876231418a402382f6170c378865f1aa22a2c54980eb1e8225941d2832707a10086000800b001e1c14006918f0012001412e85670045007e00b8001001e) (ReplayFast.packedGroup 2 0x48001001600140078705001a000c415918f00260092001c00d001e1c14002800b000200248c780170026213401080150002000c005800f0e0a00340048017002600148c7884d0042001c0bd801d1b3200640878495094200443c285c51116006c5048a0d13ce))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  intro h16 h24 h39 h40 h44 h63 h64 h80 h94 h109 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u103 := (R u39 Z1977 39)
  have u41 := Z2083
  have u105 := Z2084
  have u106 := (R u109 (R u105 Z2102 105) 109)
  have u107 := (R u109 (R u105 Z2106 105) 109)
  have u45 := (R u109 Z2276 109)
  have u49 := Z2488
  have u113 := Z2489
  have u127 := (R u63 Z3211 63)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s650785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2753,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z567,Z3533,Z567,Z567⟩,Z1230,(R Z1870 u116 116)⟩,⟨⟨Z155,(R (R Z2997 u106 106) u121 121),Z155,Z155⟩,⟨(R (R Z720 u80 80) u94 94),Z3674,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,(R u89 Z1370 89),(R Z2078 u103 103)⟩,⟨⟨Z262,(R (R Z3210 u94 94) u118 118),Z262,Z262⟩,⟨Z955,Z3829,Z955,Z955⟩,(R u89 Z1484 89),(R u63 Z2388 63)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3393,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1084,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u49 Z2588 49)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u63 Z2802 63),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z605,Z3569,Z605,Z605⟩,Z1246,Z1933⟩,⟨⟨Z178,Z3061,Z178,Z178⟩,⟨Z750,Z3708,Z750,Z750⟩,Z1405,(R u41 Z2184 41)⟩,⟨⟨Z284,Z3301,Z284,Z284⟩,⟨Z989,Z3858,Z989,Z989⟩,Z1514,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨(R Z401 u80 80),Z3432,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1116 u24 24),Z1728,Z2637⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z2863 u24 24) u40 40),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z646,Z3609,Z646,Z646⟩,(R u25 Z1289 25),(R Z1971 u118 118)⟩,⟨⟨(R u1 Z199 1),(R Z3103 u116 116),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z895,Z3764,Z895,Z895⟩,Z1427,(R u109 (R u105 Z2313 105) 109)⟩,⟨⟨Z300,Z3318,Z300,Z300⟩,⟨(R Z1015 u24 24),Z3875,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1559,(R Z2487 u80 80)⟩,⟨⟨(R Z482 u9 9),Z3458,(R Z482 u9 9),(R Z482 u9 9)⟩,Z1159,Z1765,(R u49 Z2682 49)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2959,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z688,Z3647,Z688,Z688⟩,(R u89 Z1324 89),(R (R u39 Z1999 39) u40 40)⟩,⟨⟨(R u65 Z233 65),Z3168,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z925,Z3794,Z925,Z925⟩,Z1443,Z2348⟩,⟨⟨(R u39 Z320 39),Z3335,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1046,Z3902,Z1046,Z1046⟩,Z1585,(R u49 Z2529 49)⟩,⟨⟨Z522,Z3505,Z522,Z522⟩,Z1185,Z1828,(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z586 u16 16),Z3539,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1234,Z1881⟩,⟨⟨Z159,(R u63 Z3006 63),Z159,Z159⟩,⟨Z724,Z3680,Z724,Z724⟩,(R u89 Z1380 89),(R u41 Z2085 41)⟩,⟨⟨Z266,(R u63 Z3225 63),Z266,Z266⟩,⟨(R Z962 u17 17),Z3842,(R Z962 u17 17),(R Z962 u17 17)⟩,(R u89 Z1491 89),(R u63 Z2392 63)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3399,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,(R Z1094 u81 81),(R (R Z1653 u80 80) u94 94),Z2600⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u39 Z2806 39),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z613 u80 80),Z3579,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1250,Z1943⟩,⟨⟨Z182,(R (R Z3075 u44 44) u64 64),Z182,Z182⟩,⟨Z764,Z3716,Z764,Z764⟩,Z1409,Z2266⟩,⟨⟨Z288,Z3305,Z288,Z288⟩,⟨Z997,Z3862,Z997,Z997⟩,Z1518,Z2466⟩,⟨⟨(R Z405 u80 80),Z3437,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1120,Z1732,Z2641⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2874,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u109 Z653 109),Z3616,(R u109 Z653 109),(R u109 Z653 109)⟩,(R u25 Z1293 25),(R Z1975 u118 118)⟩,⟨⟨(R u1 Z206 1),(R u63 Z3109 63),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z899,Z3771,Z899,Z899⟩,Z1431,(R u109 (R u105 Z2320 105) 109)⟩,⟨⟨Z305,Z3322,Z305,Z305⟩,⟨Z1026,Z3880,Z1026,Z1026⟩,(R u63 Z1563 63),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z497,Z3464,Z497,Z497⟩,Z1165,Z1773,(R u49 Z2692 49)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2963,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z692 u16 16),Z3653,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u25 Z1343 25),(R u39 Z2003 39)⟩,⟨⟨Z244,Z3178,Z244,Z244⟩,⟨(R Z932 u81 81),Z3801,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1447,(R u109 Z2358 109)⟩,⟨⟨Z331,Z3341,Z331,Z331⟩,⟨(R Z1063 u17 17),Z3908,(R Z1063 u17 17),(R Z1063 u17 17)⟩,(R Z1601 u127 127),Z2548⟩,⟨⟨Z532,Z3512,Z532,Z532⟩,Z1189,(R Z1841 u40 40),Z2738⟩⟩⟩,⟨⟨⟨⟨Z35,Z2791,Z35,Z35⟩,⟨(R (R Z590 u16 16) u44 44),Z3553,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,Z1238,(R u109 Z1906 109)⟩,⟨⟨Z164,(R Z3023 u57 57),Z164,Z164⟩,⟨Z740,Z3686,Z740,Z740⟩,Z1392,(R u41 Z2124 41)⟩,⟨⟨Z270,(R u63 Z3229 63),Z270,Z270⟩,⟨Z970,Z3848,Z970,Z970⟩,Z1503,(R u63 (R u39 Z2402 39) 63)⟩,⟨⟨Z385,Z3417,Z385,Z385⟩,Z1102,(R Z1657 u80 80),(R u113 Z2615 113)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z2834 u103 103) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z617 u80 80),Z3587,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u25 Z1257 25),(R Z1947 u40 40)⟩,⟨⟨Z186,Z3090,Z186,Z186⟩,⟨(R Z771 u80 80),Z3745,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1413,(R (R Z2270 u106 106) u107 107)⟩,⟨⟨Z292,Z3309,Z292,Z292⟩,⟨Z1004,Z3867,Z1004,Z1004⟩,Z1522,Z2473⟩,⟨⟨Z472,Z3446,Z472,Z472⟩,Z1127,(R Z1737 u33 33),Z2645⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z2887 u116 116) u118 118),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u109 Z660 109),Z3620,(R u109 Z660 109),(R u109 Z660 109)⟩,(R u25 Z1297 25),(R u39 Z1990 39)⟩,⟨⟨(R u1 Z213 1),(R u109 Z3139 109),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z906 u17 17),Z3778,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1435,Z2340⟩,⟨⟨(R u39 Z309 39),Z3326,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R Z1037 u116 116),Z3884,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1570,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨(R (R Z509 u73 73) u106 106),Z3491,(R (R Z509 u73 73) u106 106),(R (R Z509 u73 73) u106 106)⟩,(R Z1170 u24 24),(R u39 Z1784 39),(R u49 Z2699 49)⟩⟩,⟨⟨⟨Z147,(R Z2971 u57 57),Z147,Z147⟩,⟨Z696,Z3660,Z696,Z696⟩,(R u25 Z1353 25),Z2070⟩,⟨⟨Z251,(R Z3182 u64 64),Z251,Z251⟩,⟨Z941,Z3810,Z941,Z941⟩,(R u25 Z1454 25),(R u109 Z2365 109)⟩,⟨⟨Z343,Z3355,Z343,Z343⟩,⟨Z1070,Z3915,Z1070,Z1070⟩,(R Z1605 u127 127),(R (R Z2574 u116 116) u118 118)⟩,⟨⟨Z543,Z3521,Z543,Z543⟩,Z1195,Z1851,Z2745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u63 (R u39 Z2795 39) 63),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z595,Z3560,Z595,Z595⟩,Z1242,Z1929⟩,⟨⟨Z174,(R (R (R Z3051 u107 107) u121 121) u127 127),Z174,Z174⟩,⟨(R Z746 u16 16),Z3701,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1401,(R Z2143 u44 44)⟩,⟨⟨Z277,(R (R u63 Z3233 63) u64 64),Z277,Z277⟩,⟨Z981,Z3854,Z981,Z981⟩,Z1510,(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨⟨Z392,Z3425,Z392,Z392⟩,Z1112,Z1724,Z2633⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2840,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z632,Z3602,Z632,Z632⟩,(R u89 Z1273 89),Z1951⟩,⟨⟨Z190,(R Z3099 u116 116),Z190,Z190⟩,⟨(R Z775 u80 80),Z3760,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1417,(R u109 (R u105 Z2303 105) 109)⟩,⟨⟨Z296,(R Z3313 u127 127),Z296,Z296⟩,⟨(R Z1011 u24 24),Z3871,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1555,(R Z2483 u80 80)⟩,⟨⟨Z477,Z3452,Z477,Z477⟩,(R (R Z1145 u94 94) u118 118),Z1757,Z2650⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z2892 u116 116) u118 118),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z678,Z3639,Z678,Z678⟩,(R u89 Z1317 89),(R u39 Z1995 39)⟩,⟨⟨(R u65 Z226 65),Z3164,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z921,Z3787,Z921,Z921⟩,Z1439,Z2344⟩,⟨⟨(R u39 Z316 39),Z3330,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R Z1041 u116 116),Z3896,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1574,(R u49 Z2525 49)⟩,⟨⟨Z518,Z3498,Z518,Z518⟩,Z1174,(R (R (R Z1817 u97 97) u103 103) u107 107),(R u113 Z2719 113)⟩⟩,⟨⟨⟨Z151,Z2990,Z151,Z151⟩,⟨Z706,Z3668,Z706,Z706⟩,(R u25 Z1357 25),Z2074⟩,⟨⟨Z258,(R (R Z3206 u94 94) u118 118),Z258,Z258⟩,⟨Z945,Z3823,Z945,Z945⟩,(R u25 Z1464 25),Z2375⟩,⟨⟨(R Z351 u103 103),Z3378,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1077,(R (R Z1628 u24 24) u64 64),(R u49 Z2578 49)⟩,⟨⟨(R (R Z561 u73 73) u107 107),Z3527,(R (R Z561 u73 73) u107 107),(R (R Z561 u73 73) u107 107)⟩,Z1199,Z1866,Z2749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2754,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z568,Z3534,Z568,Z568⟩,Z1231,Z1871⟩,⟨⟨Z156,Z2999,Z156,Z156⟩,⟨(R (R Z721 u80 80) u94 94),Z3675,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,(R u89 Z1371 89),(R Z2079 u103 103)⟩,⟨⟨Z263,(R u63 Z3222 63),Z263,Z263⟩,⟨Z956,Z3830,Z956,Z956⟩,(R u89 Z1485 89),Z2389⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3394,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(R Z1090 u81 81),Z1639,(R u49 Z2589 49)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u39 Z2803 39),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z606,Z3570,Z606,Z606⟩,Z1247,Z1934⟩,⟨⟨Z179,Z3067,Z179,Z179⟩,⟨Z761,Z3712,Z761,Z761⟩,Z1406,(R u41 Z2185 41)⟩,⟨⟨Z285,Z3302,Z285,Z285⟩,⟨Z991,Z3859,Z991,Z991⟩,Z1515,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨Z402,Z3433,Z402,Z402⟩,(R Z1117 u24 24),Z1729,Z2638⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z2864 u24 24) u40 40) u64 64),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z647,Z3613,Z647,Z647⟩,(R u25 Z1290 25),Z1972⟩,⟨⟨(R u1 Z200 1),(R Z3104 u116 116),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z896,Z3765,Z896,Z896⟩,Z1428,(R u109 (R u105 Z2314 105) 109)⟩,⟨⟨Z302,Z3319,Z302,Z302⟩,⟨Z1017,Z3877,Z1017,Z1017⟩,(R u63 Z1560 63),(R u49 Z2490 49)⟩,⟨⟨(R Z483 u9 9),Z3460,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1160,(R u39 Z1770 39),(R u49 Z2686 49)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2960,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z689,Z3649,Z689,Z689⟩,(R Z1340 u94 94),(R (R u39 Z2000 39) u40 40)⟩,⟨⟨(R u65 Z237 65),Z3175,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z926,Z3797,Z926,Z926⟩,Z1444,Z2349⟩,⟨⟨Z321,Z3337,Z321,Z321⟩,⟨Z1050,Z3903,Z1050,Z1050⟩,Z1587,(R u49 Z2530 49)⟩,⟨⟨Z529,Z3506,Z529,Z529⟩,Z1186,Z1834,(R Z2731 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2787,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z587 u16 16) u44 44),Z3540,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1235,(R u39 Z1887 39)⟩,⟨⟨Z160,(R u63 Z3016 63),Z160,Z160⟩,⟨Z735,Z3682,Z735,Z735⟩,(R u89 Z1381 89),(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57)⟩,⟨⟨Z267,(R u63 Z3226 63),Z267,Z267⟩,⟨Z967,Z3843,Z967,Z967⟩,(R u89 Z1492 89),(R u63 (R u39 Z2399 39) 63)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3412,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,Z1095,(R Z1654 u94 94),(R u113 Z2612 113)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 (R u39 Z2807 39) 63),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z614 u80 80),Z3581,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1251,Z1944⟩,⟨⟨Z183,(R (R Z3077 u44 44) u64 64),Z183,Z183⟩,⟨Z767,Z3719,Z767,Z767⟩,Z1410,Z2267⟩,⟨⟨Z289,Z3306,Z289,Z289⟩,⟨Z998,Z3863,Z998,Z998⟩,Z1519,Z2467⟩,⟨⟨Z459,Z3439,Z459,Z459⟩,(R Z1121 u24 24),(R Z1733 u33 33),Z2642⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2875,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u109 Z654 109),Z3617,(R u109 Z654 109),(R u109 Z654 109)⟩,(R u25 Z1294 25),(R Z1976 u118 118)⟩,⟨⟨(R u1 Z207 1),Z3114,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z901,Z3773,Z901,Z901⟩,Z1432,(R u109 (R u105 Z2321 105) 109)⟩,⟨⟨Z306,Z3323,Z306,Z306⟩,⟨Z1027,Z3881,Z1027,Z1027⟩,Z1567,(R u113 Z2506 113)⟩,⟨⟨Z499,Z3465,Z499,Z499⟩,Z1166,Z1774,(R u49 Z2693 49)⟩⟩,⟨⟨⟨Z139,Z2964,Z139,Z139⟩,⟨(R Z693 u16 16),Z3654,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u25 Z1344 25),Z2067⟩,⟨⟨Z247,(R Z3179 u64 64),Z247,Z247⟩,⟨(R Z933 u81 81),Z3803,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u25 Z1448 25),(R u109 Z2359 109)⟩,⟨⟨Z332,Z3345,Z332,Z332⟩,⟨(R Z1065 u17 17),Z3910,(R Z1065 u17 17),(R Z1065 u17 17)⟩,(R Z1602 u127 127),(R u113 Z2556 113)⟩,⟨⟨(R Z533 u9 9),Z3514,(R Z533 u9 9),(R Z533 u9 9)⟩,Z1190,(R (R Z1843 u40 40) u44 44),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u63 Z2792 63),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z591 u16 16) u44 44),Z3555,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,Z1239,Z1907⟩,⟨⟨Z165,Z3034,Z165,Z165⟩,⟨Z741,Z3688,Z741,Z741⟩,Z1394,(R u41 Z2125 41)⟩,⟨⟨Z272,(R u63 Z3230 63),Z272,Z272⟩,⟨Z971,Z3849,Z971,Z971⟩,Z1504,(R u109 Z2412 109)⟩,⟨⟨Z386,Z3418,Z386,Z386⟩,Z1103,(R (R Z1658 u80 80) u94 94),(R u113 Z2616 113)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z2837 u103 103) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z618,Z3595,Z618,Z618⟩,(R u25 Z1261 25),(R Z1948 u40 40)⟩,⟨⟨Z187,Z3091,Z187,Z187⟩,⟨(R Z772 u80 80),Z3756,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1414,(R (R Z2271 u106 106) u107 107)⟩,⟨⟨Z293,Z3310,Z293,Z293⟩,⟨Z1005,Z3868,Z1005,Z1005⟩,Z1523,Z2475⟩,⟨⟨Z474,Z3447,Z474,Z474⟩,(R Z1142 u94 94),Z1750,Z2646⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z2888 u116 116) u118 118),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z671,Z3632,Z671,Z671⟩,(R u25 Z1298 25),(R u39 Z1992 39)⟩,⟨⟨Z218,(R u109 Z3141 109),Z218,Z218⟩,⟨(R Z907 u17 17),Z3780,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1436,Z2341⟩,⟨⟨(R u39 Z310 39),Z3327,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1038 u116 116),Z3885,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u63 Z1571 63),Z2522⟩,⟨⟨(R (R Z510 u73 73) u106 106),Z3493,(R (R Z510 u73 73) u106 106),(R (R Z510 u73 73) u106 106)⟩,(R Z1171 u24 24),(R Z1789 u33 33),(R u49 Z2700 49)⟩⟩,⟨⟨⟨Z148,Z2983,Z148,Z148⟩,⟨(R Z697 u16 16),Z3663,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u25 Z1354 25),Z2071⟩,⟨⟨Z255,(R Z3184 u64 64),Z255,Z255⟩,⟨Z942,Z3813,Z942,Z942⟩,(R u25 Z1458 25),Z2369⟩,⟨⟨(R Z348 u103 103),Z3363,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1071,Z1606,Z2575⟩,⟨⟨Z544,Z3522,Z544,Z544⟩,Z1196,Z1859,Z2746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u63 Z2796 63),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z599,Z3561,Z599,Z599⟩,Z1243,Z1930⟩,⟨⟨Z175,Z3052,Z175,Z175⟩,⟨(R Z747 u16 16),Z3703,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1402,(R u41 Z2181 41)⟩,⟨⟨Z281,(R (R u63 Z3234 63) u64 64),Z281,Z281⟩,⟨(R Z983 u81 81),Z3855,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1511,(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨⟨Z395,Z3427,Z395,Z395⟩,Z1113,Z1725,Z2634⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2841,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z641 u9 9) u45 45),Z3603,(R (R Z641 u9 9) u45 45),(R (R Z641 u9 9) u45 45)⟩,(R u89 Z1277 89),Z1957⟩,⟨⟨Z191,(R Z3100 u116 116),Z191,Z191⟩,⟨Z776,Z3761,Z776,Z776⟩,Z1418,(R u109 (R u105 Z2307 105) 109)⟩,⟨⟨Z297,(R Z3314 u127 127),Z297,Z297⟩,⟨(R Z1012 u24 24),Z3872,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1556,(R Z2484 u80 80)⟩,⟨⟨Z478,Z3454,Z478,Z478⟩,(R (R Z1146 u94 94) u118 118),(R (R Z1760 u97 97) u106 106),Z2651⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2946,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z679,Z3641,Z679,Z679⟩,(R u89 Z1318 89),(R u39 Z1996 39)⟩,⟨⟨(R u65 Z227 65),Z3165,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z922,Z3789,Z922,Z922⟩,Z1440,Z2345⟩,⟨⟨Z317,Z3331,Z317,Z317⟩,⟨Z1042,Z3897,Z1042,Z1042⟩,Z1581,(R u49 Z2526 49)⟩,⟨⟨Z519,Z3500,Z519,Z519⟩,Z1175,Z1818,(R u113 Z2720 113)⟩⟩,⟨⟨⟨Z152,(R (R Z2993 u106 106) u121 121),Z152,Z152⟩,⟨Z715,Z3670,Z715,Z715⟩,Z1366,Z2075⟩,⟨⟨Z259,(R Z3207 u94 94),Z259,Z259⟩,⟨Z946,Z3826,Z946,Z946⟩,(R u25 Z1465 25),(R Z2381 u106 106)⟩,⟨⟨(R Z352 u103 103),Z3380,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1078,(R (R Z1629 u16 16) u64 64),(R u49 Z2579 49)⟩,⟨⟨(R (R Z562 u73 73) u107 107),Z3528,(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,Z1200,(R Z1867 u116 116),Z2750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2756,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z573,Z3536,Z573,Z573⟩,Z1232,(R u39 Z1874 39)⟩,⟨⟨Z157,(R u63 Z3004 63),Z157,Z157⟩,⟨(R Z722 u94 94),Z3677,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u89 Z1378 89),(R Z2080 u103 103)⟩,⟨⟨Z264,(R u63 Z3223 63),Z264,Z264⟩,⟨(R Z957 u17 17),Z3831,(R Z957 u17 17),(R Z957 u17 17)⟩,(R u89 Z1486 89),(R u63 (R u39 Z2390 39) 63)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3395,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R Z1091 u81 81),Z1641,(R u49 Z2590 49)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u63 (R u39 Z2804 39) 63),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z607,Z3575,Z607,Z607⟩,Z1248,Z1941⟩,⟨⟨Z180,(R (R Z3073 u44 44) u64 64),Z180,Z180⟩,⟨Z762,Z3713,Z762,Z762⟩,Z1407,(R u41 Z2186 41)⟩,⟨⟨Z286,Z3303,Z286,Z286⟩,⟨Z992,Z3860,Z992,Z992⟩,Z1516,Z2463⟩,⟨⟨(R Z403 u80 80),Z3434,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1118 u24 24),Z1730,Z2639⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z2865 u24 24) u40 40) u64 64),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u109 Z648 109),Z3614,(R u109 Z648 109),(R u109 Z648 109)⟩,(R u25 Z1291 25),(R Z1973 u118 118)⟩,⟨⟨(R u1 Z201 1),Z3105,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z897,Z3767,Z897,Z897⟩,Z1429,(R u109 (R u105 Z2315 105) 109)⟩,⟨⟨Z303,Z3320,Z303,Z303⟩,⟨Z1018,Z3878,Z1018,Z1018⟩,Z1561,(R u49 Z2491 49)⟩,⟨⟨(R Z484 u9 9),Z3462,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1162,(R u39 Z1771 39),(R u49 Z2687 49)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2961,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z690,Z3651,Z690,Z690⟩,Z1341,(R (R u39 Z2001 39) u40 40)⟩,⟨⟨(R u65 Z238 65),Z3176,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z927,Z3799,Z927,Z927⟩,Z1445,(R Z2354 u45 45)⟩,⟨⟨Z328,Z3339,Z328,Z328⟩,⟨Z1052,Z3904,Z1052,Z1052⟩,Z1593,(R u49 Z2531 49)⟩,⟨⟨Z530,Z3509,Z530,Z530⟩,Z1187,(R (R Z1839 u40 40) u44 44),Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z2789 63),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z588 u16 16) u44 44),Z3542,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z1236,(R (R Z1896 u33 33) u45 45)⟩,⟨⟨Z161,(R u63 Z3017 63),Z161,Z161⟩,⟨Z736,Z3683,Z736,Z736⟩,(R u89 Z1382 89),(R u41 Z2122 41)⟩,⟨⟨Z268,(R u63 Z3227 63),Z268,Z268⟩,⟨Z968,Z3845,Z968,Z968⟩,(R Z1497 u94 94),(R u39 Z2400 39)⟩,⟨⟨Z382,Z3413,Z382,Z382⟩,Z1100,(R (R Z1655 u80 80) u94 94),(R u113 Z2613 113)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2817,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z615,Z3582,Z615,Z615⟩,Z1252,(R Z1945 u40 40)⟩,⟨⟨Z184,(R (R Z3078 u44 44) u64 64),Z184,Z184⟩,⟨Z768,Z3722,Z768,Z768⟩,Z1411,Z2268⟩,⟨⟨Z290,Z3307,Z290,Z290⟩,⟨Z999,Z3864,Z999,Z999⟩,Z1520,Z2469⟩,⟨⟨Z470,Z3443,Z470,Z470⟩,Z1122,(R Z1735 u33 33),Z2643⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2876,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z658,Z3618,Z658,Z658⟩,(R u25 Z1295 25),(R u39 Z1988 39)⟩,⟨⟨(R u1 Z211 1),(R u63 Z3120 63),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z902,Z3774,Z902,Z902⟩,Z1433,(R u109 Z2326 109)⟩,⟨⟨(R u39 Z307 39),Z3324,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1029,Z3882,Z1029,Z1029⟩,(R u63 Z1568 63),(R u113 Z2507 113)⟩,⟨⟨Z502,Z3467,Z502,Z502⟩,Z1167,(R u39 Z1782 39),(R u49 Z2694 49)⟩⟩,⟨⟨⟨Z141,(R Z2968 u57 57),Z141,Z141⟩,⟨(R Z694 u16 16),Z3656,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u25 Z1345 25),Z2068⟩,⟨⟨Z249,(R Z3180 u64 64),Z249,Z249⟩,⟨(R Z934 u81 81),Z3806,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u25 Z1452 25),(R u109 Z2363 109)⟩,⟨⟨Z334,Z3351,Z334,Z334⟩,⟨(R Z1067 u17 17),Z3911,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R Z1603 u127 127),(R u113 Z2557 113)⟩,⟨⟨(R Z536 u9 9),Z3515,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1192,(R (R Z1844 u40 40) u44 44),Z2743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u39 Z2793 39),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z593,Z3557,Z593,Z593⟩,Z1240,(R (R Z1920 u97 97) u103 103)⟩,⟨⟨Z172,(R (R (R Z3046 u107 107) u121 121) u127 127),Z172,Z172⟩,⟨Z742,Z3697,Z742,Z742⟩,Z1399,(R u41 Z2126 41)⟩,⟨⟨Z275,(R u63 Z3231 63),Z275,Z275⟩,⟨Z979,Z3852,Z979,Z979⟩,Z1508,(R (R (R Z2433 u103 103) u107 107) u127 127)⟩,⟨⟨Z389,Z3422,Z389,Z389⟩,Z1104,Z1712,(R u113 Z2617 113)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z2838 u103 103) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z620,Z3598,Z620,Z620⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1949⟩,⟨⟨Z188,Z3094,Z188,Z188⟩,⟨(R Z773 u80 80),Z3758,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1415,(R (R Z2272 u106 106) u107 107)⟩,⟨⟨Z294,(R Z3311 u127 127),Z294,Z294⟩,⟨Z1009,Z3869,Z1009,Z1009⟩,Z1525,Z2478⟩,⟨⟨Z475,Z3449,Z475,Z475⟩,(R (R Z1143 u94 94) u118 118),Z1751,Z2647⟩⟩,⟨⟨⟨Z113,(R (R Z2889 u116 116) u118 118),Z113,Z113⟩,⟨Z676,Z3635,Z676,Z676⟩,Z1314,(R u39 Z1993 39)⟩,⟨⟨(R u65 Z221 65),Z3158,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z908 u17 17),Z3783,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1437,Z2342⟩,⟨⟨Z314,Z3328,Z314,Z314⟩,⟨(R Z1039 u116 116),Z3886,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u63 Z1572 63),(R u49 Z2523 49)⟩,⟨⟨Z512,Z3495,Z512,Z512⟩,(R Z1172 u24 24),Z1801,Z2705⟩⟩,⟨⟨⟨Z149,Z2985,Z149,Z149⟩,⟨Z702,Z3665,Z702,Z702⟩,(R u25 Z1355 25),Z2072⟩,⟨⟨Z256,Z3196,Z256,Z256⟩,⟨Z943,Z3814,Z943,Z943⟩,(R u25 Z1459 25),Z2370⟩,⟨⟨(R Z349 u103 103),Z3372,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1072,Z1607,(R u49 Z2576 49)⟩,⟨⟨Z546,Z3524,Z546,Z546⟩,Z1197,Z1862,Z2747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u39 Z2797 39),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z600,Z3564,Z600,Z600⟩,Z1244,Z1931⟩,⟨⟨Z176,Z3054,Z176,Z176⟩,⟨(R Z748 u16 16),Z3704,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1403,(R u41 Z2182 41)⟩,⟨⟨Z282,(R (R u63 Z3235 63) u64 64),Z282,Z282⟩,⟨(R Z986 u81 81),Z3856,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1512,(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨Z398,Z3428,Z398,Z398⟩,Z1114,Z1726,Z2635⟩⟩,⟨⟨⟨Z87,(R (R Z2861 u40 40) u64 64),Z87,Z87⟩,⟨(R (R Z643 u9 9) u45 45),Z3604,(R (R Z643 u9 9) u45 45),(R (R Z643 u9 9) u45 45)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z1965⟩,⟨⟨Z194,Z3101,Z194,Z194⟩,⟨Z883,Z3762,Z883,Z883⟩,Z1425,(R u109 (R u105 Z2308 105) 109)⟩,⟨⟨Z298,(R Z3315 u127 127),Z298,Z298⟩,⟨Z1013,Z3873,Z1013,Z1013⟩,(R u63 Z1557 63),(R Z2485 u80 80)⟩,⟨⟨Z479,Z3455,Z479,Z479⟩,(R (R Z1147 u94 94) u118 118),(R (R Z1762 u97 97) u106 106),Z2652⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2957,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z680,Z3644,Z680,Z680⟩,(R u89 Z1322 89),(R u39 Z1997 39)⟩,⟨⟨(R u65 Z231 65),Z3166,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z923,Z3792,Z923,Z923⟩,Z1441,Z2346⟩,⟨⟨(R u39 Z318 39),Z3332,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1044,Z3898,Z1044,Z1044⟩,Z1582,(R u49 Z2527 49)⟩,⟨⟨Z520,Z3501,Z520,Z520⟩,Z1177,Z1821,(R u113 Z2724 113)⟩⟩,⟨⟨⟨Z153,(R (R Z2995 u106 106) u121 121),Z153,Z153⟩,⟨(R (R Z718 u80 80) u94 94),Z3671,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,(R u89 Z1368 89),Z2076⟩,⟨⟨Z260,(R (R Z3208 u94 94) u118 118),Z260,Z260⟩,⟨Z953,Z3827,Z953,Z953⟩,(R u25 Z1466 25),Z2382⟩,⟨⟨Z353,Z3385,Z353,Z353⟩,Z1082,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u49 Z2586 49)⟩,⟨⟨(R (R Z564 u73 73) u107 107),Z3530,(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,Z1228,(R Z1868 u116 116),Z2751⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2757,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z579,Z3538,Z579,Z579⟩,Z1233,(R u39 Z1875 39)⟩,⟨⟨Z158,(R u63 Z3005 63),Z158,Z158⟩,⟨(R (R Z723 u80 80) u94 94),Z3679,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,(R u89 Z1379 89),(R Z2081 u103 103)⟩,⟨⟨Z265,(R u63 Z3224 63),Z265,Z265⟩,⟨(R Z960 u17 17),Z3832,(R Z960 u17 17),(R Z960 u17 17)⟩,(R u89 Z1490 89),(R u39 Z2391 39)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3397,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,(R Z1093 u81 81),Z1650,(R u49 Z2591 49)⟩⟩,⟨⟨⟨Z61,(R u63 Z2805 63),Z61,Z61⟩,⟨(R Z612 u80 80),Z3578,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1249,Z1942⟩,⟨⟨Z181,(R Z3074 u64 64),Z181,Z181⟩,⟨Z763,Z3715,Z763,Z763⟩,Z1408,(R Z2195 u44 44)⟩,⟨⟨Z287,Z3304,Z287,Z287⟩,⟨Z993,Z3861,Z993,Z993⟩,Z1517,Z2464⟩,⟨⟨(R Z404 u80 80),Z3436,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1119 u24 24),Z1731,Z2640⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z2866 u24 24) u40 40) u64 64),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z652,Z3615,Z652,Z652⟩,(R u25 Z1292 25),(R Z1974 u118 118)⟩,⟨⟨(R u1 Z205 1),(R u63 Z3107 63),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z898,Z3769,Z898,Z898⟩,Z1430,(R u109 (R u105 Z2319 105) 109)⟩,⟨⟨(R u39 Z304 39),Z3321,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1023,Z3879,Z1023,Z1023⟩,(R u63 Z1562 63),(R u49 Z2495 49)⟩,⟨⟨Z496,Z3463,Z496,Z496⟩,Z1164,(R u39 Z1772 39),(R u49 Z2688 49)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2962,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z691,Z3652,Z691,Z691⟩,(R u25 Z1342 25),(R (R u39 Z2002 39) u40 40)⟩,⟨⟨(R u65 Z239 65),Z3177,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z928,Z3800,Z928,Z928⟩,Z1446,(R u109 Z2357 109)⟩,⟨⟨Z329,Z3340,Z329,Z329⟩,⟨Z1056,Z3907,Z1056,Z1056⟩,Z1596,(R u49 Z2532 49)⟩,⟨⟨Z531,Z3510,Z531,Z531⟩,Z1188,(R (R Z1840 u40 40) u44 44),Z2737⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u39 Z2790 39),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z589 u44 44),Z3543,(R Z589 u44 44),(R Z589 u44 44)⟩,Z1237,(R u109 Z1905 109)⟩,⟨⟨Z162,(R u63 Z3018 63),Z162,Z162⟩,⟨Z738,Z3684,Z738,Z738⟩,(R u89 Z1383 89),(R u41 Z2123 41)⟩,⟨⟨Z269,(R u63 Z3228 63),Z269,Z269⟩,⟨Z969,Z3847,Z969,Z969⟩,Z1502,(R u63 Z2401 63)⟩,⟨⟨Z383,Z3415,Z383,Z383⟩,Z1101,(R (R Z1656 u80 80) u94 94),(R u113 Z2614 113)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2820,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z616 u80 80),Z3585,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u25 Z1256 25),(R Z1946 u40 40)⟩,⟨⟨Z185,Z3084,Z185,Z185⟩,⟨Z769,Z3724,Z769,Z769⟩,Z1412,Z2269⟩,⟨⟨Z291,Z3308,Z291,Z291⟩,⟨Z1003,Z3866,Z1003,Z1003⟩,Z1521,Z2472⟩,⟨⟨Z471,Z3445,Z471,Z471⟩,Z1124,(R Z1736 u33 33),Z2644⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2886,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u109 Z659 109),Z3619,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u25 Z1296 25),(R u39 Z1989 39)⟩,⟨⟨(R u1 Z212 1),(R (R Z3130 u45 45) u57 57),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z903,Z3776,Z903,Z903⟩,Z1434,Z2329⟩,⟨⟨Z308,Z3325,Z308,Z308⟩,⟨Z1036,Z3883,Z1036,Z1036⟩,(R u63 Z1569 63),(R u113 Z2511 113)⟩,⟨⟨(R (R Z507 u73 73) u106 106),Z3488,(R (R Z507 u73 73) u106 106),(R (R Z507 u73 73) u106 106)⟩,(R Z1169 u24 24),(R u39 Z1783 39),(R u49 Z2698 49)⟩⟩,⟨⟨⟨Z146,(R Z2970 u57 57),Z146,Z146⟩,⟨(R Z695 u16 16),Z3658,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u25 Z1352 25),Z2069⟩,⟨⟨Z250,(R Z3181 u64 64),Z250,Z250⟩,⟨Z936,Z3808,Z936,Z936⟩,(R u25 Z1453 25),(R u109 Z2364 109)⟩,⟨⟨Z340,Z3352,Z340,Z340⟩,⟨(R Z1068 u17 17),Z3914,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R Z1604 u127 127),(R u113 Z2558 113)⟩,⟨⟨(R Z538 u9 9),Z3519,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1193,Z1846,Z2744⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2794,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z594,Z3559,Z594,Z594⟩,Z1241,Z1924⟩,⟨⟨Z173,(R (R (R Z3048 u107 107) u121 121) u127 127),Z173,Z173⟩,⟨(R Z745 u16 16),Z3699,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1400,(R u41 Z2127 41)⟩,⟨⟨Z276,(R (R u63 Z3232 63) u64 64),Z276,Z276⟩,⟨Z980,Z3853,Z980,Z980⟩,Z1509,Z2435⟩,⟨⟨Z391,Z3424,Z391,Z391⟩,Z1105,Z1723,(R Z2626 u116 116)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z2839 u103 103) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z621,Z3601,Z621,Z621⟩,(R u89 Z1272 89),(R Z1950 u40 40)⟩,⟨⟨Z189,Z3097,Z189,Z189⟩,⟨(R Z774 u80 80),Z3759,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1416,(R (R Z2273 u106 106) u107 107)⟩,⟨⟨Z295,(R Z3312 u127 127),Z295,Z295⟩,⟨(R Z1010 u24 24),Z3870,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1553,Z2482⟩,⟨⟨Z476,Z3451,Z476,Z476⟩,(R Z1144 u118 118),Z1754,Z2648⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z2890 u118 118),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z677,Z3637,Z677,Z677⟩,(R u89 Z1316 89),(R u39 Z1994 39)⟩,⟨⟨(R u65 Z225 65),Z3163,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z920,Z3784,Z920,Z920⟩,Z1438,Z2343⟩,⟨⟨(R u39 Z315 39),Z3329,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R Z1040 u116 116),Z3893,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u63 Z1573 63),(R u49 Z2524 49)⟩,⟨⟨Z517,Z3496,Z517,Z517⟩,(R Z1173 u24 24),(R (R (R Z1813 u97 97) u103 103) u107 107),(R u113 Z2718 113)⟩⟩,⟨⟨⟨Z150,Z2987,Z150,Z150⟩,⟨Z704,Z3666,Z704,Z704⟩,(R u25 Z1356 25),Z2073⟩,⟨⟨Z257,(R Z3205 u118 118),Z257,Z257⟩,⟨Z944,Z3816,Z944,Z944⟩,(R u25 Z1460 25),Z2371⟩,⟨⟨(R Z350 u103 103),Z3375,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1076,(R (R Z1627 u16 16) u24 24),(R u49 Z2577 49)⟩,⟨⟨Z555,Z3525,Z555,Z555⟩,Z1198,(R Z1865 u116 116),Z2748⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u63 (R u39 Z2801 39) 63),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z601,Z3566,Z601,Z601⟩,Z1245,Z1932⟩,⟨⟨Z177,Z3056,Z177,Z177⟩,⟨(R Z749 u16 16),Z3706,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1404,(R u41 Z2183 41)⟩,⟨⟨Z283,(R (R u63 Z3236 63) u64 64),Z283,Z283⟩,⟨(R Z988 u81 81),Z3857,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1513,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨(R Z400 u80 80),Z3430,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1115,Z1727,Z2636⟩⟩,⟨⟨⟨Z88,(R (R Z2862 u24 24) u64 64),Z88,Z88⟩,⟨(R (R Z644 u9 9) u45 45),Z3608,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,Z1288,Z1968⟩,⟨⟨(R u1 Z195 1),(R Z3102 u116 116),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z894,Z3763,Z894,Z894⟩,Z1426,(R u109 (R u105 Z2309 105) 109)⟩,⟨⟨Z299,Z3317,Z299,Z299⟩,⟨(R Z1014 u24 24),Z3874,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1558,(R Z2486 u80 80)⟩,⟨⟨(R Z480 u9 9),Z3456,(R Z480 u9 9),(R Z480 u9 9)⟩,Z1148,(R (R Z1763 u97 97) u106 106),Z2681⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2958,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z681,Z3645,Z681,Z681⟩,(R u89 Z1323 89),(R (R u39 Z1998 39) u40 40)⟩,⟨⟨(R u65 Z232 65),Z3167,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z924,Z3793,Z924,Z924⟩,Z1442,Z2347⟩,⟨⟨(R u39 Z319 39),Z3333,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1045,Z3901,Z1045,Z1045⟩,Z1584,(R u49 Z2528 49)⟩,⟨⟨Z521,Z3503,Z521,Z521⟩,Z1180,Z1822,(R u113 Z2725 113)⟩⟩,⟨⟨⟨Z154,(R (R Z2996 u106 106) u121 121),Z154,Z154⟩,⟨(R Z719 u80 80),Z3672,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u89 Z1369 89),(R Z2077 u103 103)⟩,⟨⟨Z261,(R (R Z3209 u94 94) u118 118),Z261,Z261⟩,⟨Z954,Z3828,Z954,Z954⟩,Z1471,(R u39 Z2387 39)⟩,⟨⟨Z354,Z3392,Z354,Z354⟩,Z1083,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u49 Z2587 49)⟩,⟨⟨Z565,Z3531,Z565,Z565⟩,Z1229,(R Z1869 u116 116),Z2752⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p650785 ok650785)
