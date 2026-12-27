import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s700452 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6241869851) (lf 90117) (lf 90117)) (node (lf 31337759301653) (lf 138555110105300) (lf 31337759301653) (lf 31337759301653)) (node (lf 7449468943) (lf 3211569) (lf 7449468943) (lf 7449468943)) (lf 42336097181701)) (node (node (lf 110510650499207) (lf 53332689936415) (lf 110510650499207) (lf 110510650499207)) (node (lf 51131384569877) (lf 1135045110511911098) (lf 51131384569877) (lf 51131384569877)) (node (lf 16443154597) (lf 3490127) (lf 16443154597) (lf 16443154597)) (lf 58829174317131)) (node (node (lf 95118293049483) (lf 876647) (lf 95118293049483) (lf 95118293049483)) (node (lf 35736342749213) (lf 70926889525345) (lf 35736342749213) (lf 35736342749213)) (node (lf 1531963) (lf 3252619) (lf 1531963) (lf 1531963)) (lf 8781650092566125265038)) (node (node (lf 114908697059469) (lf 138554573144268) (lf 114908697059469) (lf 114908697059469)) (node (lf 10847144912192706764806) (lf 3293453) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 69823350956087) (lf 16443482325))) (node (node (node (lf 78582687194285503361908741) (lf 16846119067) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 84628054252200188107210760) (lf 140204444672231) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3154485289) (lf 3211577) (lf 3154485289) (lf 3154485289)) (lf 112163609419908)) (node (node (lf 7379454313395251101828) (lf 123710025097375) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103914386137229) (lf 139105067049149) (lf 103914386137229) (lf 103914386137229)) (node (lf 16577405111) (lf 3539287) (lf 16577405111) (lf 16577405111)) (lf 129207314800843)) (node (node (lf 7527046286980775231620) (lf 16577847527) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 53330676293657) (lf 141304224751841) (lf 53330676293657) (lf 53330676293657)) (node (lf 12550758555) (lf 3277179) (lf 12550758555) (lf 12550758555)) (lf 53331750395921)) (node (node (lf 29139004497941) (lf 69826438291535) (lf 29139004497941) (lf 29139004497941)) (node (lf 11342766245) (lf 3162391) (lf 11342766245) (lf 11342766245)) (lf 106115691372719) (lf 14564384967))) (node (node (node (lf 4764852231) (lf 51132995575837) (lf 4764852231) (lf 4764852231)) (node (lf 17044376608779) (lf 113643749955258445950812216) (lf 17044376608779) (lf 17044376608779)) (node (lf 4362412049) (lf 3473729) (lf 4362412049) (lf 4362412049)) (lf 127007486189767)) (node (node (lf 11476770955) (lf 53332690018385) (lf 11476770955) (lf 11476770955)) (node (lf 52228882915343) (lf 69826975227999) (lf 52228882915343) (lf 52228882915343)) (node (lf 35737953542169) (lf 3228003) (lf 35737953542169) (lf 35737953542169)) (lf 14027432139)) (node (node (lf 81605370723237347941498886) (lf 136355549855944) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 106113677893777) (lf 3195139) (lf 106113677893777) (lf 106113677893777)) (node (lf 68723570810925) (lf 3539327) (lf 68723570810925) (lf 68723570810925)) (lf 114912724066449)) (node (node (lf 117110136348821) (lf 140203773485231) (lf 117110136348821) (lf 117110136348821)) (node (lf 102816082665643) (lf 3375389) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588751483038) (lf 53332287332425))) (node (node (node (lf 13745036271623) (lf 121510330736797) (lf 13745036271623) (lf 13745036271623)) (node (lf 102815008776331) (lf 69827377979451) (lf 102815008776331) (lf 102815008776331)) (node (lf 3825639445) (lf 3490121) (lf 3825639445) (lf 3825639445)) (lf 12101424440460528091144)) (node (node (lf 42332338626565) (lf 141302345474265) (lf 42332338626565) (lf 42332338626565)) (node (lf 105014032031887) (lf 9445881518900173848766) (lf 105014032031887) (lf 105014032031887)) (node (lf 136901614297241) (lf 3375473) (lf 136901614297241) (lf 136901614297241)) (lf 61028197523471)) (node (node (lf 113811198697607) (lf 16846282987) (lf 113811198697607) (lf 113811198697607)) (node (lf 10773348923201055662084) (lf 3358983) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 139101174472877) (lf 2080894) (lf 139101174472877) (lf 139101174472877)) (lf 1794263)) (node (node (lf 10256777044239291965446) (lf 17248952529) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 103915460059301) (lf 3309861) (lf 103915460059301) (lf 103915460059301)) (lf 106115691389089) (lf 136904298930389)))) (node (node (node (node (lf 1138821) (lf 6107521051) (lf 1138821) (lf 1138821)) (node (lf 48929945346057) (lf 2023543) (lf 48929945346057) (lf 48929945346057)) (node (lf 96218744414351) (lf 3162419) (lf 96218744414351) (lf 96218744414351)) (lf 55531042086981)) (node (node (lf 84122371432581) (lf 69825364451359) (lf 84122371432581) (lf 84122371432581)) (node (lf 85837127663781805736280084) (lf 68727732084797) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228325431) (lf 3227987) (lf 4228325431) (lf 4228325431)) (lf 58829040082955)) (node (node (lf 95117487743109) (lf 7852564549) (lf 95117487743109) (lf 95117487743109)) (node (lf 53328528793625) (lf 70926621089857) (lf 53328528793625) (lf 53328528793625)) (node (lf 8254890043) (lf 3375481) (lf 8254890043) (lf 8254890043)) (lf 53331750412365)) (node (node (lf 88520417976457) (lf 69826572574827) (lf 88520417976457) (lf 88520417976457)) (node (lf 127005338443943) (lf 3375377) (lf 127005338443943) (lf 127005338443943)) (lf 34638576082975) (lf 9003002018649834291348))) (node (node (node (lf 13221568645) (lf 68725987057755) (lf 13221568645) (lf 13221568645)) (node (lf 119307280507029) (lf 140204310323415) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362461225) (lf 3522875) (lf 4362461225) (lf 4362461225)) (lf 47834058006599)) (node (node (lf 1138699) (lf 140202699612319) (lf 1138699) (lf 1138699)) (node (lf 8117288054694580748428) (lf 17249050813) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12282290327) (lf 3490139) (lf 12282290327) (lf 12282290327)) (lf 1053962173263995018)) (node (node (lf 17043571204103) (lf 16577781927) (lf 17043571204103) (lf 17043571204103)) (node (lf 88521357631633) (lf 141304224555201) (lf 88521357631633) (lf 88521357631633)) (node (lf 1548349) (lf 3391869) (lf 1548349) (lf 1548349)) (lf 62127843385361)) (node (node (lf 10182836931263069331460) (lf 110621361578709332567834670) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416524453) (lf 3326231) (lf 12416524453) (lf 12416524453)) (lf 140200686117039) (lf 16577716439))) (node (node (node (lf 9597689991) (lf 139103322218715) (lf 9597689991) (lf 9597689991)) (node (lf 50031738740763) (lf 136905775554745) (lf 50031738740763) (lf 50031738740763)) (node (lf 11215908652483279650832) (lf 3178821) (lf 11215908652483279650832) (lf 11215908652483279650832)) (lf 118211393151111)) (node (node (lf 13624270987) (lf 106390194929471084095471648) (lf 13624270987) (lf 13624270987)) (node (lf 52231030431767) (lf 115457138711704186634747966) (lf 52231030431767) (lf 52231030431767)) (node (lf 66524279119897) (lf 3391845) (lf 66524279119897) (lf 66524279119897)) (lf 14832771277)) (node (node (lf 113809185431691) (lf 136355549610152) (lf 113809185431691) (lf 113809185431691)) (node (lf 123705863905425) (lf 3260675) (lf 123705863905425) (lf 123705863905425)) (node (lf 95509714830349899919687724) (lf 1294366) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 123709085524113)) (node (node (lf 1237015) (lf 131407143362735) (lf 1237015) (lf 1237015)) (node (lf 129205167038635) (lf 3490077) (lf 129205167038635) (lf 129205167038635)) (lf 4362592317) (lf 66526426865689))) (node (node (node (lf 40134925950983) (lf 8265136760400524181660) (lf 40134925950983) (lf 40134925950983)) (node (lf 981886983818403978) (lf 69827243499579) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 7852236853) (lf 3260747) (lf 7852236853) (lf 7852236853)) (lf 110514274869385)) (node (node (lf 24740957888517) (lf 141302345474209) (lf 24740957888517) (lf 24740957888517)) (node (lf 122606218043535) (lf 70927023841393) (lf 122606218043535) (lf 122606218043535)) (node (lf 101716973658265) (lf 3482023) (lf 101716973658265) (lf 101716973658265)) (lf 100949364644900102929465358)) (node (node (lf 7600842263877932630150) (lf 16846250155) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 95119098552453) (lf 3457287) (lf 95119098552453) (lf 95119098552453)) (lf 139100905971869) (lf 5973385237)) (node (node (lf 100615582834823) (lf 68727597867061) (lf 100615582834823) (lf 100615582834823)) (node (lf 12684992683) (lf 3326247) (lf 12684992683) (lf 12684992683)) (lf 141300197728441) (lf 136903762026649)))) (node (node (node (node (lf 872488965) (lf 14832853195) (lf 872488965) (lf 872488965)) (node (lf 48930482233365) (lf 66528440279127) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015105872015) (lf 3309875) (lf 105015105872015) (lf 105015105872015)) (lf 11953868503918762827780)) (node (node (lf 110511187370117) (lf 69825364353055) (lf 110511187370117) (lf 110511187370117)) (node (lf 88521223397525) (lf 14020102025499227619388) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228309031) (lf 3391829) (lf 4228309031) (lf 4228309031)) (lf 58829979607051)) (node (node (lf 112711552868493) (lf 7986864231) (lf 112711552868493) (lf 112711552868493)) (node (lf 18143888220177) (lf 141304359002337) (lf 18143888220177) (lf 18143888220177)) (node (lf 94905178124558541550600218) (lf 3473785) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 62127843434569)) (node (node (lf 720655664502898824) (lf 62129856897103) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1035927981128999046) (lf 3490065) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 69823216672815) (lf 7986683991))) (node (node (node (lf 11074183301) (lf 68725718605853) (lf 11074183301) (lf 11074183301)) (node (lf 119309428007063) (lf 1144050110474928310) (lf 119309428007063) (lf 119309428007063)) (node (lf 7583834159) (lf 3309885) (lf 7583834159) (lf 7583834159)) (lf 47833655336967)) (node (node (lf 5033271307) (lf 140202699514015) (lf 5033271307) (lf 5033271307)) (node (lf 8117414157133615890572) (lf 16980353213) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1515577) (lf 3408225) (lf 1515577) (lf 1515577)) (lf 42336231399437)) (node (node (lf 43433863553039) (lf 16175128745) (lf 43433863553039) (lf 43433863553039)) (node (lf 106113677910169) (lf 141303419248833) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570860077) (lf 3506557) (lf 68723570860077) (lf 68723570860077)) (lf 114912858316945)) (node (node (lf 86321931657349) (lf 132507192090799) (lf 86321931657349) (lf 86321931657349)) (node (lf 1400875) (lf 3473689) (lf 1400875) (lf 1400875)) (lf 140200551866527) (lf 9076798002144061472918))) (node (node (node (lf 10134610055) (lf 139103053766813) (lf 10134610055) (lf 10134610055)) (node (lf 10404369013426366930954) (lf 141303956283609) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 483383) (lf 3342661) (lf 483383) (lf 483383)) (lf 1035945575462789254)) (node (node (lf 7453250302387237781643) (lf 123710025212113) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 86441664369572614550798350) (lf 141304358887647) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 66524279021593) (lf 3359083) (lf 66524279021593) (lf 66524279021593)) (lf 1695823)) (node (node (lf 96217938927759) (lf 8255266891) (lf 96217938927759) (lf 96217938927759)) (node (lf 8265006124671624773784) (lf 3326211) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139101174472891) (lf 1572928) (lf 139101174472891) (lf 139101174472891)) (lf 8855446076609906933904)) (node (node (lf 30238247673863) (lf 1657395039200723024) (lf 30238247673863) (lf 30238247673863)) (node (lf 129204361715851) (lf 3440927) (lf 129204361715851) (lf 129204361715851)) (lf 4362575929) (lf 66526426767385))) (node (node (node (lf 22541666230281) (lf 9298167940976408625308) (lf 22541666230281) (lf 22541666230281)) (node (lf 33537051025429) (lf 140204713140459) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685090997) (lf 3391821) (lf 12685090997) (lf 12685090997)) (lf 13490512009)) (node (node (lf 80999653353768227677749252) (lf 9445746397716005191888) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8191075032088930599054) (lf 70927023808609) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 136902151184553) (lf 3195253) (lf 136902151184553) (lf 136902151184553)) (lf 122609439694991)) (node (node (lf 18143082831885) (lf 16175161517) (lf 18143082831885) (lf 18143082831885)) (node (lf 98967590576260) (lf 3293449) (lf 98967590576260) (lf 98967590576260)) (lf 9298023808194401632412) (lf 5704818709)) (node (node (lf 118208171532423) (lf 68727329300565) (lf 118208171532423) (lf 118208171532423)) (node (lf 11611185293) (lf 3309867) (lf 11611185293) (lf 11611185293)) (lf 1153027620231151800) (lf 136903761928345)))) (node (node (node (node (lf 1409392645) (lf 16846151899) (lf 1409392645) (lf 1409392645)) (node (lf 84626873552489231146975240) (lf 69826975162423) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1071952929991475342) (lf 3424567) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 117111747322053)) (node (node (lf 110512261177481) (lf 123710025162959) (lf 110512261177481) (lf 110512261177481)) (node (lf 121506572230797) (lf 14020102025498824769596) (lf 121506572230797) (lf 121506572230797)) (node (lf 93696104730989123407757334) (lf 3408215) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 120410416455883)) (node (node (lf 112711552966797) (lf 1958119) (lf 112711552966797) (lf 112711552966797)) (node (lf 53328528777233) (lf 141304358969537) (lf 53328528777233) (lf 53328528777233)) (node (lf 16845873339) (lf 3187075) (lf 16845873339) (lf 16845873339)) (lf 53331750395977)) (node (node (lf 936836693155233928) (lf 62129856700463) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3825541157) (lf 3227925) (lf 3825541157) (lf 3825541157)) (lf 96114251522628260181950494) (lf 5839052823))) (node (node (node (lf 1543577607) (lf 68725987057741) (lf 1543577607) (lf 1543577607)) (node (lf 7969822186296669536392) (lf 66528440164409) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7583670313) (lf 3350935) (lf 7583670313) (lf 7583670313)) (lf 56630151012359)) (node (node (lf 5033517067) (lf 9371954918371161129118) (lf 5033517067) (lf 5033517067)) (node (lf 17044242358287) (lf 69827243728991) (lf 17044242358287) (lf 17044242358287)) (node (lf 31339772715033) (lf 3514795) (lf 31339772715033) (lf 31339772715033)) (lf 12248998395249496195084)) (node (node (lf 25840603750407) (lf 16712081609) (lf 25840603750407) (lf 25840603750407)) (node (lf 123708011454623) (lf 9482770504547611443392) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738221912093) (lf 3408255) (lf 35738221912093) (lf 35738221912093)) (lf 132506252353743)) (node (node (lf 117108257235077) (lf 140203907735759) (lf 117108257235077) (lf 117108257235077)) (node (lf 10994736881380318609451) (lf 3195163) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 140200551768223) (lf 53332287348761))) (node (node (node (lf 13355901063) (lf 139103322218701) (lf 13355901063) (lf 13355901063)) (node (lf 120407194837147) (lf 9445854497302812229816) (lf 120407194837147) (lf 120407194837147)) (node (lf 1532087) (lf 3375433) (lf 1532087) (lf 1532087)) (lf 40136939708425)) (node (node (lf 24740957888523) (lf 123710025179297) (lf 24740957888523) (lf 24740957888523)) (node (lf 122606352326799) (lf 9445881521099734106334) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115288719513) (lf 3260783) (lf 106115288719513) (lf 106115288719513)) (lf 52232104534031)) (node (node (lf 113810124955787) (lf 1958123) (lf 113810124955787) (lf 113810124955787)) (node (lf 55528357437477) (lf 3482023) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557138605) (lf 1835104) (lf 106115557138605) (lf 106115557138605)) (lf 745559)) (node (node (lf 47830836371463) (lf 17248952559) (lf 47830836371463) (lf 47830836371463)) (node (lf 33538124898317) (lf 3178785) (lf 33538124898317) (lf 33538124898317)) (lf 96718788228421268288241696) (lf 136903762043081))) (node (node (node (lf 79790579942186610048679940) (lf 53332690034719) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 51131384569883) (lf 140204578791643) (lf 51131384569883) (lf 51131384569883)) (node (lf 12685058213) (lf 3539277) (lf 12685058213) (lf 12685058213)) (lf 119311039013001)) (node (node (lf 81000834017453136398098436) (lf 9445746397715736690848) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8191210140077751713934) (lf 70927023611969) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9150449853405433594008) (lf 3342709) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 8781650092566125297862)) (node (node (lf 5435957261) (lf 16980517069) (lf 5435957261) (lf 5435957261)) (node (lf 56628540203047) (lf 3178765) (lf 56628540203047) (lf 56628540203047)) (lf 35738356244511) (lf 14564368581)) (node (node (lf 963870386017198214) (lf 13724936101521842143284) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4228243495) (lf 3522861) (lf 4228243495) (lf 4228243495)) (lf 1153027620096901280) (lf 9150562459341049888920))))) (node (node (node (node (node (lf 90119) (lf 6376087627) (lf 90119) (lf 90119)) (node (lf 48929945346069) (lf 138555110105268) (lf 48929945346069) (lf 48929945346069)) (node (lf 61027123585063) (lf 3244337) (lf 61027123585063) (lf 61027123585063)) (lf 55531042054213)) (node (node (lf 92919001325703) (lf 69825498701855) (lf 92919001325703) (lf 92919001325703)) (node (lf 51131384569869) (lf 1144052309766652090) (lf 51131384569869) (lf 51131384569869)) (node (lf 16443154581) (lf 3539279) (lf 16443154581) (lf 16443154581)) (lf 43435877294091)) (node (node (lf 112710479093899) (lf 194620672491620) (lf 112710479093899) (lf 112710479093899)) (node (lf 53328528793629) (lf 70926889525313) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228358203) (lf 3277175) (lf 4228358203) (lf 4228358203)) (lf 8781650092016033906830)) (node (node (lf 88520417992841) (lf 138554170245292) (lf 88520417992841) (lf 88520417992841)) (node (lf 10847144912193109417990) (lf 3211535) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 35738356146207) (lf 14832803989))) (node (node (node (lf 9463472261) (lf 9224371956933029609626) (lf 9463472261) (lf 9463472261)) (node (lf 84628054252200188107194376) (lf 140204444672215) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4362461229) (lf 3359035) (lf 4362461229) (lf 4362461229)) (lf 116561655931012)) (node (node (lf 7379454317793297612932) (lf 140202833862815) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 121508719730837) (lf 17249050869) (lf 121508719730837) (lf 121508719730837)) (node (lf 12819292327) (lf 3359067) (lf 12819292327) (lf 12819292327)) (lf 120410416439435)) (node (node (lf 7527046286980976582788) (lf 16040911047) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 53330676293649) (lf 141304224751809) (lf 53330676293649) (lf 53330676293649)) (node (lf 16845856939) (lf 3309947) (lf 16845856939) (lf 16845856939)) (lf 62127843418129)) (node (node (lf 46731190542357) (lf 69826438291503) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716168335497) (lf 3211543) (lf 101716168335497) (lf 101716168335497)) (lf 106115691372703) (lf 16577667287))) (node (node (node (lf 4764917767) (lf 68725718556701) (lf 4764917767) (lf 4764917767)) (node (lf 32437673631771) (lf 13872496543863466033208) (lf 32437673631771) (lf 32437673631771)) (node (lf 7583834153) (lf 3506497) (lf 7583834153) (lf 7583834153)) (lf 113812943986823)) (node (node (lf 13624254603) (lf 106390194929471084095537232) (lf 13624254603) (lf 13624254603)) (node (lf 52231030431771) (lf 69826975227967) (lf 52231030431771) (lf 52231030431771)) (node (lf 66524816023605) (lf 3260771) (lf 66524816023605) (lf 66524816023605)) (lf 14832738507)) (node (node (lf 81605370723245044522893318) (lf 136355549855912) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 123705863938193) (lf 3219847) (lf 123705863938193) (lf 123705863938193)) (node (lf 68723570810909) (lf 1179664) (lf 68723570810909) (lf 68723570810909)) (lf 123709085556881)) (node (node (lf 954848893111279748) (lf 131407411798191) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 96218878664843) (lf 3391773) (lf 96218878664843) (lf 96218878664843)) (lf 9371806279240076607646) (lf 53332287332377))) (node (node (node (lf 40133315338247) (lf 139103053717661) (lf 40133315338247) (lf 40133315338247)) (node (lf 120409073901723) (lf 68727731871803) (lf 120409073901723) (lf 120409073901723)) (node (lf 7852204085) (lf 3539273) (lf 7852204085) (lf 7852204085)) (lf 12101460473106039095304)) (node (node (lf 24740957921293) (lf 123709890961569) (lf 24740957921293) (lf 24740957921293)) (node (lf 122606218076303) (lf 9408965512754617893054) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115288703145) (lf 3408241) (lf 106115288703145) (lf 106115288703145)) (lf 100949364644900102929465414)) (node (node (lf 113811198828687) (lf 16040943819) (lf 113811198828687) (lf 113811198828687)) (node (lf 10773348927599102173188) (lf 3383707) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 139101174472861) (lf 14631485652)) (node (node (lf 87421443301511) (lf 2007157) (lf 87421443301511) (lf 87421443301511)) (node (lf 95119232770189) (lf 3326245) (lf 95119232770189) (lf 95119232770189)) (lf 141300197744825) (lf 123709622493337)))) (node (node (node (node (lf 1138823) (lf 8255135771) (lf 1138823) (lf 1138823)) (node (lf 48932092846103) (lf 69827109511271) (lf 48932092846103) (lf 48932092846103)) (node (lf 105015105904783) (lf 3195187) (lf 105015105904783) (lf 105015105904783)) (lf 46734412128261)) (node (node (lf 92918464454789) (lf 69825364418639) (lf 92918464454789) (lf 92918464454789)) (node (lf 85837127663781805736280076) (lf 68727731888189) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 3825655847) (lf 3277139) (lf 3825655847) (lf 3825655847)) (lf 58829979639883)) (node (node (lf 112709673787525) (lf 6778560549) (lf 112709673787525) (lf 112709673787525)) (node (lf 35736342749201) (lf 70926620958785) (lf 35736342749201) (lf 35736342749201)) (node (lf 4228341787) (lf 3408249) (lf 4228341787) (lf 4228341787)) (lf 62127843434573)) (node (node (lf 114908697043081) (lf 62129856929871) (lf 114908697043081) (lf 114908697043081)) (node (lf 127005875314855) (lf 3408145) (lf 127005875314855) (lf 127005875314855)) (lf 69823216705583) (lf 1761367))) (node (node (node (lf 10000375941) (lf 53332555816989) (lf 10000375941) (lf 10000375941)) (node (lf 119307817394327) (lf 140204310323383) (lf 119307817394327) (lf 119307817394327)) (node (lf 3154452497) (lf 3178813) (lf 3154452497) (lf 3154452497)) (lf 56630151028807)) (node (node (lf 1006739467) (lf 140202699579599) (lf 1006739467) (lf 1006739467)) (node (lf 8117414157133615939732) (lf 141304224522429) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16577388711) (lf 3539291) (lf 16577388711) (lf 16577388711)) (lf 1053962173398212746)) (node (node (lf 43431850270727) (lf 15503777959) (lf 43431850270727) (lf 43431850270727)) (node (lf 106113677910173) (lf 141303956250849) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738222026781) (lf 3416479) (lf 35738222026781) (lf 35738222026781)) (lf 62128917192721)) (node (node (lf 10182981046451145187332) (lf 110621361574202983892762670) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11342749833) (lf 3375385) (lf 11342749833) (lf 11342749833)) (lf 140200686117023) (lf 14967038103))) (node (node (node (lf 10134560903) (lf 123709890977949) (lf 10134560903) (lf 10134560903)) (node (lf 50031738707979) (lf 16712130777) (lf 50031738707979) (lf 50031738707979)) (node (lf 11216124825265393434640) (lf 3195205) (lf 11216124825265393434640) (lf 11216124825265393434640)) (lf 127007486173319)) (node (node (lf 11476885643) (lf 106390194929471083827036192) (lf 11476885643) (lf 11476885643)) (node (lf 86440483642843358226989070) (lf 115457138711704186634616894) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 35737953443865) (lf 3506533) (lf 35737953443865) (lf 35737953443865)) (lf 14832738501)) (node (node (lf 87420906365063) (lf 1925227) (lf 87420906365063) (lf 87420906365063)) (node (lf 123708011454617) (lf 3285391) (lf 123708011454617) (lf 123708011454617)) (node (lf 95509714816837451367415836) (lf 1376296) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 132505178546321)) (node (node (lf 17044108140551) (lf 140203773255855) (lf 17044108140551) (lf 17044108140551)) (node (lf 129204227498123) (lf 3522845) (lf 129204227498123) (lf 129204227498123)) (lf 35738356260897) (lf 66526963769417))) (node (node (node (lf 13745036271621) (lf 9298167940976811344028) (lf 13745036271621) (lf 13745036271621)) (node (lf 981886983952621706) (lf 67627146502203) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 3557072917) (lf 3293515) (lf 3557072917) (lf 3557072917)) (lf 14027399367)) (node (node (lf 42333143932933) (lf 141302345441489) (lf 42333143932933) (lf 42333143932933)) (node (lf 122608365592727) (lf 70927023841377) (lf 122608365592727) (lf 122608365592727)) (node (lf 136901614280873) (lf 3506545) (lf 136901614280873) (lf 136901614280873)) (lf 100949364644900102929432590)) (node (node (lf 7600842271574514024582) (lf 15772246187) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 99517145063557) (lf 3522823) (lf 99517145063557) (lf 99517145063557)) (lf 139100905906333) (lf 7852499029)) (node (node (lf 118207768879239) (lf 66528306045013) (lf 118207768879239) (lf 118207768879239)) (node (lf 11611234445) (lf 3522857) (lf 11611234445) (lf 11611234445)) (lf 141300197728417) (lf 136904298930377)))) (node (node (node (node (lf 1409359877) (lf 16846135515) (lf 1409359877) (lf 1409359877)) (node (lf 31337759285257) (lf 66528440279095) (lf 31337759285257) (lf 31337759285257)) (node (lf 131404458746023) (lf 3326259) (lf 131404458746023) (lf 131404458746023)) (lf 11953940561512800755716)) (node (node (lf 110512261111941) (lf 123710025195727) (lf 110512261111941) (lf 110512261111941)) (node (lf 103914386186389) (lf 114852675792889672658288700) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228309015) (lf 3473749) (lf 4228309015) (lf 4228309015)) (lf 12175328513094859710474)) (node (node (lf 95118293049477) (lf 7449927751) (lf 95118293049477) (lf 95118293049477)) (node (lf 35736342732825) (lf 141304359002305) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819341499) (lf 3506553) (lf 12819341499) (lf 12819341499)) (lf 62128917192783)) (node (node (lf 7674566190327676371080) (lf 62129856897071) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1035927981531652230) (lf 3522833) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 69823216672799) (lf 5973401623))) (node (node (node (lf 7231862348606289805445) (lf 53332555767885) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6789122479188201341064) (lf 2039929) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7583686673) (lf 3211583) (lf 7583686673) (lf 7583686673)) (lf 56629748359175)) (node (node (lf 1812062219) (lf 9371954918371161194702) (lf 1812062219) (lf 1812062219)) (node (lf 1302559) (lf 9445872513900345000124) (lf 1302559) (lf 1302559)) (node (lf 35737953558569) (lf 3440993) (lf 35737953558569) (lf 35737953558569)) (lf 51132458688525)) (node (node (lf 25840603750411) (lf 16711999689) (lf 25840603750411) (lf 25840603750411)) (node (lf 123705863954585) (lf 9482770506747171700960) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570860061) (lf 3539325) (lf 68723570860061) (lf 68723570860061)) (lf 123709085573321)) (node (node (lf 99516339658901) (lf 140203907735783) (lf 99516339658901) (lf 99516339658901)) (node (lf 32438747504683) (lf 3490073) (lf 32438747504683) (lf 32438747504683)) (lf 105015642808479) (lf 1777753))) (node (node (node (lf 11208351879) (lf 123709890928845) (lf 11208351879) (lf 11208351879)) (node (lf 10404369013426501148682) (lf 136905641107641) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 168229171806260) (lf 3211591) (lf 168229171806260) (lf 168229171806260)) (lf 1035945575865442438)) (node (node (lf 1155085) (lf 141302345490653) (lf 1155085) (lf 1155085)) (node (lf 86441664369572614550765582) (lf 140204310388959) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 94300641436780481776877608) (lf 3391851) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (lf 61028197556295)) (node (node (lf 113810124972175) (lf 8255266859) (lf 113810124972175) (lf 113810124972175)) (node (lf 8265006124671624741008) (lf 3350935) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 103916399599773) (lf 1638472) (lf 103916399599773) (lf 103916399599773)) (lf 8855446076609772716176)) (node (node (lf 47830433718279) (lf 1974511) (lf 47830433718279) (lf 47830433718279)) (node (lf 1053944578930204810) (lf 3473695) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 4362575905) (lf 123709622509769))) (node (node (node (lf 40133852274697) (lf 1826911) (lf 40133852274697) (lf 40133852274697)) (node (lf 51129237069845) (lf 140204713140443) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416622757) (lf 3440973) (lf 12416622757) (lf 12416622757)) (lf 14564270277)) (node (node (lf 81000833945388945089052676) (lf 8302034753247350751392) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8191210140627843104918) (lf 70927023808577) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184537) (lf 3228021) (lf 136902151184537) (lf 136902151184537)) (lf 131406606491847)) (node (node (lf 1140973581) (lf 16980467917) (lf 1140973581) (lf 1140973581)) (node (lf 1368103) (lf 3440907) (lf 1368103) (lf 1368103)) (lf 9298010295745849426076) (lf 7852433429)) (node (node (lf 118209782210711) (lf 68727329300533) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684992653) (lf 3326251) (lf 12684992653) (lf 12684992653)) (lf 9445602264933595545760) (lf 9150593986187843240136)))) (node (node (node (node (lf 4630618117) (lf 14967070875) (lf 4630618117) (lf 4630618117)) (node (lf 84628054144109948558278664) (lf 69826975031351) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1071961176664260750) (lf 3506487) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 112713432342661)) (node (node (lf 110512261243017) (lf 140202833862871) (lf 110512261243017) (lf 110512261243017)) (node (lf 121508719730843) (lf 17249050875) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819308727) (lf 3424599) (lf 12819308727) (lf 12819308727)) (lf 129206509478091)) (node (node (lf 6346382602072256233604) (lf 2023655) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 53330676293661) (lf 141304358904033) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325099) (lf 3195259) (lf 12819325099) (lf 12819325099)) (lf 62127843418185)) (node (node (lf 936836693155217544) (lf 69826438324303) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 3825541129) (lf 3277077) (lf 3825541129) (lf 3825541129)) (lf 106115691405487) (lf 7986667543))) (node (node (node (lf 2617319431) (lf 53332555702301) (lf 2617319431) (lf 2617319431)) (node (lf 7969822190145161576584) (lf 66528305946681) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4362444817) (lf 3375425) (lf 4362444817) (lf 4362444817)) (lf 12027736550504451858438)) (node (node (lf 80396297311661228071944203) (lf 9371954918370892693662) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 34636696870935) (lf 69827243728959) (lf 34636696870935) (lf 34636696870935)) (node (lf 66524279136297) (lf 3539297) (lf 66524279136297) (lf 66524279136297)) (lf 12249052440094493458444)) (node (node (lf 43432789794823) (lf 16712081577) (lf 43432789794823) (lf 43432789794823)) (node (lf 88521223381137) (lf 9482761497348356702400) (lf 88521223381137) (lf 88521223381137)) (node (lf 68723839311917) (lf 3441023) (lf 68723839311917) (lf 68723839311917)) (lf 123709085573265)) (node (node (lf 117110136316053) (lf 140203907735727) (lf 117110136316053) (lf 117110136316053)) (node (lf 10994736874783114616842) (lf 3244315) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 7084410014100092207262) (lf 66526426882121))) (node (node (node (lf 13356032135) (lf 123709890863261) (lf 13356032135) (lf 13356032135)) (node (lf 102814874558603) (lf 2056315) (lf 102814874558603) (lf 102814874558603)) (node (lf 12483739828) (lf 3408201) (lf 12483739828) (lf 12483739828)) (lf 44535120437257)) (node (node (lf 42333143932939) (lf 141302345490641) (lf 42333143932939) (lf 42333143932939)) (node (lf 122608365609119) (lf 9445881521099734106302) (lf 122608365609119) (lf 122608365609119)) (node (lf 136902151184567) (lf 3285391) (lf 136902151184567) (lf 136902151184567)) (lf 61028197556239)) (node (node (lf 113811198697611) (lf 2056427) (lf 113811198697611) (lf 113811198697611)) (node (lf 55528894308389) (lf 3514795) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557138589) (lf 1966192) (lf 106115557138589) (lf 106115557138589)) (lf 185823505596500)) (node (node (lf 47832447049751) (lf 141303419363537) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094009357) (lf 3178789) (lf 4094009357) (lf 4094009357)) (lf 106115691421881) (lf 119311441666201))) (node (node (node (lf 79791760605869319544422404) (lf 53332690001999) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 18143888187405) (lf 140204578791611) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058197) (lf 3359055) (lf 12685058197) (lf 12685058197)) (lf 7969930299079227113608)) (node (node (lf 86321394720907) (lf 9445746396616225063072) (lf 86321394720907) (lf 86321394720907)) (node (lf 1318945) (lf 70926889590897) (lf 1318945) (lf 1318945)) (node (lf 9150418326558640242840) (lf 3162487) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 8191291231262545068174)) (node (node (lf 82209907356971112272592904) (lf 16980517037) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 56628540137479) (lf 3195149) (lf 56628540137479) (lf 56628540137479)) (lf 69823350956091) (lf 16443449557)) (node (node (lf 963870386419851398) (lf 139104933028053) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 7449468967) (lf 3359023) (lf 7449468967) (lf 7449468967)) (lf 1613893) (lf 1794139))))) (node (node (node (node (node (lf 141837671120900) (lf 6376087579) (lf 141837671120900) (lf 141837671120900)) (node (lf 31338296188951) (lf 136355885252788) (lf 31338296188951) (lf 31338296188951)) (node (lf 91277957943849737030778894) (lf 3260721) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 46734143692805)) (node (node (lf 110511187370119) (lf 69825364451407) (lf 110511187370119) (lf 110511187370119)) (node (lf 85835946946058649289785356) (lf 2072701) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9002857885867424645268) (lf 3162451) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 58829979623499)) (node (node (lf 112711552835723) (lf 1925351) (lf 112711552835723) (lf 112711552835723)) (node (lf 18144022437905) (lf 70926889394241) (lf 18144022437905) (lf 18144022437905)) (node (lf 4094124075) (lf 3309943) (lf 4094124075) (lf 4094124075)) (lf 1712209)) (node (node (lf 114908697059465) (lf 138554572898476) (lf 114908697059465) (lf 114908697059465)) (node (lf 100617059377319) (lf 3244303) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956079) (lf 14295802005))) (node (node (node (lf 10000343173) (lf 1810525) (lf 10000343173) (lf 10000343173)) (node (lf 84122774184073) (lf 140204444672183) (lf 84122774184073) (lf 84122774184073)) (node (lf 3154485265) (lf 3391803) (lf 3154485265) (lf 3154485265)) (lf 116561924366468)) (node (node (lf 7379454317793767399558) (lf 140202699612367) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 121508719730829) (lf 141304224719069) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819292311) (lf 3391835) (lf 12819292311) (lf 12819292311)) (lf 129206509461643)) (node (node (lf 1171471) (lf 16040911015) (lf 1171471) (lf 1171471)) (node (lf 87046200935750735069642768) (lf 141304224686305) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 16845856923) (lf 3342715) (lf 16845856923) (lf 16845856923)) (lf 62128917192777)) (node (node (lf 46730922074117) (lf 61029808201775) (lf 46730922074117) (lf 46730922074117)) (node (lf 12416524455) (lf 3277079) (lf 12416524455) (lf 12416524455)) (lf 140200686117047) (lf 14564384919))) (node (node (node (lf 4765048839) (lf 68725718491165) (lf 4765048839) (lf 4765048839)) (node (lf 50029859676187) (lf 13872528070710259286072) (lf 50029859676187) (lf 50029859676187)) (node (lf 7583637521) (lf 3522881) (lf 7583637521) (lf 7583637521)) (lf 127008023060679)) (node (node (lf 10403045515) (lf 106389051217826615441096736) (lf 10403045515) (lf 10403045515)) (node (lf 34636696838159) (lf 69826438225983) (lf 34636696838159) (lf 34636696838159)) (node (lf 31339638497305) (lf 3309923) (lf 31339638497305) (lf 31339638497305)) (lf 13758980237)) (node (node (lf 87420906365067) (lf 131956832010408) (lf 87420906365067) (lf 87420906365067)) (node (lf 123708011454621) (lf 3227907) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570745373) (lf 1245208) (lf 68723570745373) (lf 68723570745373)) (lf 132505178579089)) (node (node (lf 954862087250813060) (lf 140203773452495) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 129204361732267) (lf 3440925) (lf 129204361732267) (lf 129204361732267)) (lf 1581121) (lf 66526426865737))) (node (node (node (lf 22541666164743) (lf 139103053652125) (lf 22541666164743) (lf 22541666164743)) (node (lf 981871590655615114) (lf 69827243630683) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4094074917) (lf 3162443) (lf 4094074917) (lf 4094074917)) (lf 12101460473106039078920)) (node (node (lf 42333143965709) (lf 141302345474257) (lf 42333143965709) (lf 42333143965709)) (node (lf 122608365592731) (lf 2105473) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115288703129) (lf 3441009) (lf 106115288703129) (lf 106115288703129)) (lf 100948774286038799349235726)) (node (node (lf 6420178585566483398790) (lf 16040943787) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 10773348927599370608644) (lf 3408135) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 103915996946589) (lf 1744981)) (node (node (lf 100615985504407) (lf 68727597867109) (lf 100615985504407) (lf 100615985504407)) (node (lf 11611234469) (lf 3211559) (lf 11611234469) (lf 11611234469)) (lf 141300197744801) (lf 136903762026697)))) (node (node (node (node (lf 9262121092) (lf 104576584825608357357895706) (lf 9262121092) (lf 9262121092)) (node (lf 18143619751945) (lf 69827109511255) (lf 18143619751945) (lf 18143619751945)) (node (lf 131404458746027) (lf 3227955) (lf 131404458746027) (lf 131404458746027)) (lf 55530505150469)) (node (node (lf 110510650499205) (lf 52232641437727) (lf 110510650499205) (lf 110510650499205)) (node (lf 85837127663780156267462668) (lf 68727329235005) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 3825655831) (lf 3293523) (lf 3825655831) (lf 3825655831)) (lf 50033081278475)) (node (node (lf 95118293082253) (lf 1603345245796859940) (lf 95118293082253) (lf 95118293082253)) (node (lf 53328528793617) (lf 70926084087873) (lf 53328528793617) (lf 53328528793617)) (node (lf 8254906427) (lf 3424633) (lf 8254906427) (lf 8254906427)) (lf 44535523155985)) (node (node (lf 114909770817677) (lf 62129856929839) (lf 114909770817677) (lf 114909770817677)) (node (lf 127005875364007) (lf 3440913) (lf 127005875364007) (lf 127005875364007)) (lf 69823216705567) (lf 6376071255))) (node (node (node (lf 11074117765) (lf 68725718605901) (lf 11074117765) (lf 11074117765)) (node (lf 101715094462601) (lf 140204310192311) (lf 101715094462601) (lf 101715094462601)) (node (lf 7583686697) (lf 3244349) (lf 7583686697) (lf 7583686697)) (lf 43435608825863)) (node (node (lf 1812045835) (lf 122609976598687) (lf 1812045835) (lf 1812045835)) (node (lf 8117414157133615939724) (lf 16980549821) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16577388695) (lf 3318163) (lf 16577388695) (lf 16577388695)) (lf 1679437)) (node (node (lf 25840603766799) (lf 16712081639) (lf 25840603766799) (lf 25840603766799)) (node (lf 123705863954589) (lf 141303956250817) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723839311931) (lf 3441021) (lf 68723839311931) (lf 68723839311931)) (lf 114912858317001)) (node (node (lf 10182981059645284720644) (lf 140203907735787) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416524425) (lf 3408153) (lf 12416524425) (lf 12416524425)) (lf 105015911243935) (lf 14430036119))) (node (node (node (lf 11208302727) (lf 139103053766861) (lf 11208302727) (lf 11208302727)) (node (lf 10404224882845128286218) (lf 16712130745) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 450613) (lf 3260741) (lf 450613) (lf 450613)) (lf 1035945575865450695)) (node (node (lf 13624369291) (lf 106390194929469984315408416) (lf 13624369291) (lf 13624369291)) (node (lf 86441664234464075638292494) (lf 115457138711704186097745982) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 66524816023593) (lf 3359079) (lf 66524816023593) (lf 66524816023593)) (lf 14832738445)) (node (node (lf 96216999387271) (lf 8255299691) (lf 96216999387271) (lf 96216999387271)) (node (lf 123708011454609) (lf 3293443) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557187757) (lf 1409068) (lf 106115557187757) (lf 106115557187757)) (lf 132506252353681)) (node (node (lf 30238650343447) (lf 9372026984762366017742) (lf 30238650343447) (lf 30238650343447)) (node (lf 102816082649227) (lf 3359007) (lf 102816082649227) (lf 102816082649227)) (lf 4362592313) (lf 53332287234073))) (node (node (node (lf 22541666164741) (lf 9298167940976811278492) (lf 22541666164741) (lf 22541666164741)) (node (lf 1286173) (lf 13946297033705294348346) (lf 1286173) (lf 1286173)) (node (lf 7852171285) (lf 3342667) (lf 7852171285) (lf 7852171285)) (lf 14564270279)) (node (node (lf 42334217674757) (lf 123709622460577) (lf 42334217674757) (lf 42334217674757)) (node (lf 122608365592719) (lf 70927023841345) (lf 122608365592719) (lf 122608365592719)) (node (lf 136901614280857) (lf 3539313) (lf 136901614280857) (lf 136901614280857)) (lf 131406606508239)) (node (node (lf 1187857) (lf 16980517099) (lf 1187857) (lf 1187857)) (node (lf 94569275629700) (lf 3178761) (lf 94569275629700) (lf 94569275629700)) (lf 9298023808194401697964) (lf 6241820693)) (node (node (lf 118209782161559) (lf 66528306044981) (lf 118209782161559) (lf 118209782161559)) (node (lf 103915460010125) (lf 3244331) (lf 103915460010125) (lf 103915460010125)) (lf 141300197695649) (lf 123709622395033)))) (node (node (node (node (lf 2483101701) (lf 14832853147) (lf 2483101701) (lf 2483101701)) (node (lf 48929945329673) (lf 66528440148023) (lf 48929945329673) (lf 48929945329673)) (node (lf 855780147877691534) (lf 3522869) (lf 855780147877691534) (lf 855780147877691534)) (lf 11953940565910847266820)) (node (node (lf 92919001391241) (lf 140202833862875) (lf 92919001391241) (lf 92919001391241)) (node (lf 121506572230805) (lf 14020102025499227422780) (lf 121506572230805) (lf 121506572230805)) (node (lf 7986470967) (lf 3490133) (lf 7986470967) (lf 7986470967)) (lf 12175328519691929477130)) (node (node (lf 112710479093893) (lf 7986798663) (lf 112710479093893) (lf 112710479093893)) (node (lf 53328528777241) (lf 141304358969585) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685107371) (lf 3539321) (lf 12685107371) (lf 12685107371)) (lf 53331750412305)) (node (node (lf 936828446616682632) (lf 69826572574799) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1384489) (lf 3178773) (lf 1384489) (lf 1384489)) (lf 69823216607263) (lf 6376054807))) (node (node (node (lf 1105927) (lf 68725987057749) (lf 1105927) (lf 1105927)) (node (lf 7969714099905612644488) (lf 66528440393817) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362444841) (lf 3277119) (lf 4362444841) (lf 4362444841)) (lf 56630687948871)) (node (node (lf 5033287691) (lf 8265145767599913156766) (lf 5033287691) (lf 5033287691)) (node (lf 34636831121435) (lf 2089087) (lf 34636831121435) (lf 34636831121435)) (node (lf 35737953558553) (lf 3473761) (lf 35737953558553) (lf 35737953558553)) (lf 12249052440094493458500)) (node (node (lf 43432789794827) (lf 16711999657) (lf 43432789794827) (lf 43432789794827)) (node (lf 106113677910161) (lf 9482770506747171700928) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738221977629) (lf 3359103) (lf 35738221977629) (lf 35738221977629)) (lf 132505178595529)) (node (node (lf 117108525703317) (lf 132507192058063) (lf 117108525703317) (lf 117108525703317)) (node (lf 32438613270539) (lf 3522841) (lf 32438613270539) (lf 32438613270539)) (lf 140200551833775) (lf 53332287348809))) (node (node (node (lf 13355835527) (lf 139103322218709) (lf 13355835527) (lf 13355835527)) (node (lf 87421711769739) (lf 17249018073) (lf 87421711769739) (lf 87421711769739)) (node (lf 1499317) (lf 3293511) (lf 1499317) (lf 1499317)) (lf 1646665)) (node (node (lf 15944059559947) (lf 123710025212065) (lf 15944059559947) (lf 15944059559947)) (node (lf 86441664369572064459407374) (lf 140204310388927) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94300641405253634983526424) (lf 3162479) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 43435743043599)) (node (node (lf 113811198713999) (lf 7181262891) (lf 113811198713999) (lf 113811198713999)) (node (lf 1351717) (lf 3416479) (lf 1351717) (lf 1351717)) (node (lf 139100906021037) (lf 1671244) (lf 139100906021037) (lf 139100906021037)) (lf 712789)) (node (node (lf 47832447000599) (lf 17248952559) (lf 47832447000599) (lf 47832447000599)) (node (lf 1053944579064422538) (lf 3490079) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 4362543137) (lf 136904298930391))) (node (node (node (lf 40134926016521) (lf 53332690034767) (lf 40134926016521) (lf 40134926016521)) (node (lf 33537051025421) (lf 140204713140411) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622741) (lf 3457357) (lf 12416622741) (lf 12416622741)) (lf 13490495625)) (node (node (lf 81000834017446539126980612) (lf 9445746397716005191840) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8191210140627843104910) (lf 70927023743073) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 136901614182553) (lf 3277173) (lf 136901614182553) (lf 136901614182553)) (lf 122609439662223)) (node (node (lf 1140957193) (lf 16980467885) (lf 1140957193) (lf 1140957193)) (node (lf 30239321546759) (lf 3457291) (lf 30239321546759) (lf 30239321546759)) (lf 1564735) (lf 102762974726248130400518164)) (node (node (lf 819742003801809030) (lf 68727329169461) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 846771849111306380) (lf 3391789) (lf 846771849111306380) (lf 846771849111306380)) (lf 1153027620231151776) (lf 8265118743802991411352)))) (node (node (node (node (lf 2483200005) (lf 16846119115) (lf 2483200005) (lf 2483200005)) (node (lf 84628054252200188107210772) (lf 13798705064517816729654) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1071961176664227982) (lf 3522871) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 117111478853765)) (node (node (lf 6198790635083801870468) (lf 123710025162911) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88521223348365) (lf 139105067245789) (lf 88521223348365) (lf 88521223348365)) (node (lf 12416639143) (lf 3473751) (lf 12416639143) (lf 12416639143)) (lf 113813212455051)) (node (node (lf 7526974222789667537028) (lf 1892551) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35736342700049) (lf 141304358904001) (lf 35736342700049) (lf 35736342700049)) (node (lf 12819325083) (lf 3219847) (lf 12819325083) (lf 12819325083)) (lf 44535388905489)) (node (node (lf 1220629) (lf 69826438324271) (lf 1220629) (lf 1220629)) (node (lf 10920724715757726105608) (lf 3293461) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691405471) (lf 103367511432038939215052822))) (node (node (node (lf 4764803079) (lf 68725987057693) (lf 4764803079) (lf 4764803079)) (node (lf 7969822190145161560200) (lf 13872528070710259515480) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 7583834157) (lf 3408193) (lf 7583834157) (lf 7583834157)) (lf 12027736550504854511622)) (node (node (lf 9597722763) (lf 9371950412022486253726) (lf 9597722763) (lf 9597722763)) (node (lf 52228882915351) (lf 69827243663423) (lf 52228882915351) (lf 52228882915351)) (node (lf 66524279136281) (lf 3162467) (lf 66524279136281) (lf 66524279136281)) (lf 12249052438445024641036)) (node (node (lf 43433863536647) (lf 16174882985) (lf 43433863536647) (lf 43433863536647)) (node (lf 106113677893785) (lf 3162371) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723839311901) (lf 3473791) (lf 68723839311901) (lf 68723839311901)) (lf 132505178595473)) (node (node (lf 99516339626117) (lf 132507191861423) (lf 99516339626117) (lf 99516339626117)) (node (lf 10994736881380184383498) (lf 3277083) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 9371810785588751548590) (lf 48934106505241))) (node (node (node (lf 7305658333200028598407) (lf 139103322218653) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 120407060603019) (lf 69827377979499) (lf 120407060603019) (lf 120407060603019)) (node (lf 1482805) (lf 3424585) (lf 1482805) (lf 1482805)) (lf 12101460473106039095364)) (node (node (lf 42334217674763) (lf 123710025113761) (lf 42334217674763) (lf 42334217674763)) (node (lf 87421577519247) (lf 9445881521099733975230) (lf 87421577519247) (lf 87421577519247)) (node (lf 101717107875993) (lf 3309935) (lf 101717107875993) (lf 101717107875993)) (lf 61029271330887)) (node (node (lf 96217938911367) (lf 1925323) (lf 96217938911367) (lf 96217938911367)) (node (lf 10773132750418941878276) (lf 3522821) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 139101174472885) (lf 2031736) (lf 139101174472885) (lf 139101174472885)) (lf 1761493)) (node (node (lf 47832446984199) (lf 2105585) (lf 47832446984199) (lf 47832446984199)) (node (lf 33538124849165) (lf 3227941) (lf 33538124849165) (lf 33538124849165)) (lf 106115691421857) (lf 136903762043033))) (node (node (node (lf 84122371432583) (lf 53332690001951) (lf 84122371432583) (lf 84122371432583)) (node (lf 33537050976269) (lf 140204578660539) (lf 33537050976269) (lf 33537050976269)) (node (lf 16443220149) (lf 3408207) (lf 16443220149) (lf 16443220149)) (lf 1663051)) (node (node (lf 95117487743115) (lf 843877) (lf 95117487743115) (lf 95117487743115)) (node (lf 18144022470681) (lf 70926889590881) (lf 18144022470681) (lf 18144022470681)) (node (lf 9150449853405433495704) (lf 3211639) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 8781587041621250719886)) (node (node (lf 79724190736521) (lf 16174915757) (lf 79724190736521) (lf 79724190736521)) (node (lf 10847144912193109426215) (lf 3244301) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 35738356211759) (lf 14564368533)) (node (node (lf 1253401) (lf 139104933028021) (lf 1253401) (lf 1253401)) (node (lf 4228243471) (lf 3522863) (lf 4228243471) (lf 4228243471)) (lf 46734412161093) (lf 6241869899))))) (node (node (node (node (node (lf 1106053) (lf 8255135819) (lf 1106053) (lf 1106053)) (node (lf 31337759301641) (lf 138554908508340) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015105904807) (lf 3326257) (lf 105015105904807) (lf 105015105904807)) (lf 55530236715013)) (node (node (lf 110512261111943) (lf 52232909873183) (lf 110512261111943) (lf 110512261111943)) (node (lf 85837127537679366701088780) (lf 68727732084829) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1499191) (lf 3195219) (lf 1499191) (lf 1499191)) (lf 50032947060747)) (node (node (lf 86321394720901) (lf 1917158) (lf 86321394720901) (lf 86321394720901)) (node (lf 35736342749209) (lf 70926621089889) (lf 35736342749209) (lf 35736342749209)) (node (lf 4094124059) (lf 3342711) (lf 4094124059) (lf 4094124059)) (lf 44535523156041)) (node (node (lf 114909770817679) (lf 1957999) (lf 114909770817679) (lf 114909770817679)) (node (lf 96218610196615) (lf 3293455) (lf 96218610196615) (lf 96218610196615)) (lf 69823350956063) (lf 16443416725))) (node (node (node (lf 11074084997) (lf 53332555817037) (lf 11074084997) (lf 11074084997)) (node (lf 101715094462613) (lf 136905775308983) (lf 101715094462613) (lf 101715094462613)) (node (lf 7583686701) (lf 3506491) (lf 7583686701) (lf 7583686701)) (lf 1630279)) (node (node (lf 7379454317793767399556) (lf 122610245034143) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 6936696433977169445004) (lf 17249050845) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16577454263) (lf 3473755) (lf 16577454263) (lf 16577454263)) (lf 1053955576194228362)) (node (node (lf 17043571204107) (lf 16577781959) (lf 17043571204107) (lf 17043571204107)) (node (lf 88521357631641) (lf 141304224686273) (lf 88521357631641) (lf 88521357631641)) (node (lf 9224227824150619963546) (lf 3375485) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 53331750363153)) (node (node (lf 46732801155093) (lf 69826438094895) (lf 46732801155093) (lf 46732801155093)) (node (lf 11342766217) (lf 3293463) (lf 11342766217) (lf 11342766217)) (lf 106115691307167) (lf 14967038151))) (node (node (node (lf 79187223900077411688054791) (lf 123709890977997) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 50029859659787) (lf 13872528070710125068344) (lf 50029859659787) (lf 50029859659787)) (node (lf 7583834129) (lf 3547567) (lf 7583834129) (lf 7583834129)) (lf 118210990497927)) (node (node (lf 11476787339) (lf 106390194929471084095537184) (lf 11476787339) (lf 11476787339)) (node (lf 52228882882575) (lf 115457138711704186634747998) (lf 52228882882575) (lf 52228882882575)) (node (lf 66524279119913) (lf 3342691) (lf 66524279119913) (lf 66524279119913)) (lf 121510062301381)) (node (node (lf 96216999387275) (lf 136354878521512) (lf 96216999387275) (lf 96216999387275)) (node (lf 106113677861009) (lf 3252619) (lf 106113677861009) (lf 106113677861009)) (node (lf 95507501207548606221221916) (lf 1277980) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 132506252353737)) (node (node (lf 954862087519248516) (lf 140203773452463) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 102815948431499) (lf 3473693) (lf 102815948431499) (lf 102815948431499)) (lf 35738356260921) (lf 48933972287513))) (node (node (node (lf 40133852209159) (lf 9298167940976811344076) (lf 40133852209159) (lf 40133852209159)) (node (lf 981886983952629915) (lf 69827243630651) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094074901) (lf 3244363) (lf 4094074901) (lf 4094074901)) (lf 13490512069)) (node (node (lf 42334217707533) (lf 123709890896033) (lf 42334217707533) (lf 42334217707533)) (node (lf 105014031999119) (lf 70927023841401) (lf 105014031999119) (lf 105014031999119)) (node (lf 136902151184565) (lf 3457393) (lf 136902151184565) (lf 136902151184565)) (lf 100949364581849158054887438)) (node (node (lf 7600770206283894702214) (lf 16846250187) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 99517413531813) (lf 3424519) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971885) (lf 5973385285)) (node (node (lf 118208171548823) (lf 68727597867093) (lf 118208171548823) (lf 118208171548823)) (node (lf 103915460059277) (lf 3260711) (lf 103915460059277) (lf 103915460059277)) (lf 106115557171361) (lf 119311307448473)))) (node (node (node (node (lf 1089541) (lf 14967087323) (lf 1089541) (lf 1089541)) (node (lf 31338296188949) (lf 69827109511223) (lf 31338296188949) (lf 31338296188949)) (node (lf 131403384971407) (lf 3277107) (lf 131403384971407) (lf 131403384971407)) (lf 55531042021381)) (node (node (lf 92919001325701) (lf 69825364418591) (lf 92919001325701) (lf 92919001325701)) (node (lf 85837127663781805736230924) (lf 14020102025499227619420) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7986421815) (lf 3342675) (lf 7986421815) (lf 7986421815)) (lf 58829174300683)) (node (node (lf 112710479126669) (lf 1892455) (lf 112710479126669) (lf 112710479126669)) (node (lf 53330676293663) (lf 141304359002361) (lf 53330676293663) (lf 53330676293663)) (node (lf 8254873627) (lf 3449251) (lf 8254873627) (lf 8254873627)) (lf 53331750412361)) (node (node (lf 114909770817673) (lf 69826572574823) (lf 114909770817673) (lf 114909770817673)) (node (lf 127005338427527) (lf 3457297) (lf 127005338427527) (lf 127005338427527)) (lf 34638307647519) (lf 5973401671))) (node (node (node (lf 13221601413) (lf 51133398229021) (lf 13221601413) (lf 13221601413)) (node (lf 119307280507017) (lf 1117028512710705334) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362461201) (lf 3277117) (lf 4362461201) (lf 4362461201)) (lf 56630687899719)) (node (node (lf 2885787659) (lf 140202699579551) (lf 2885787659) (lf 2885787659)) (node (lf 8117414155484147122316) (lf 139104664395965) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9076653869361651826838) (lf 3375457) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 51132458688581)) (node (node (lf 43432789811215) (lf 16175128777) (lf 43432789811215) (lf 43432789811215)) (node (lf 88521357598865) (lf 141303956119745) (lf 88521357598865) (lf 88521357598865)) (node (lf 33539064438813) (lf 3473789) (lf 33539064438813) (lf 33539064438813)) (lf 123709085573325)) (node (node (lf 10182981059645553156100) (lf 132507192090831) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 828755251310133384) (lf 3424537) (lf 828755251310133384) (lf 828755251310133384)) (lf 140200551866543) (lf 16577650839))) (node (node (node (lf 13355786375) (lf 121510733389981) (lf 13355786375) (lf 13355786375)) (node (lf 10404368998033204142090) (lf 17249018101) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 483381) (lf 3293509) (lf 483381) (lf 483381)) (lf 1035941177416278150)) (node (node (lf 13624500363) (lf 123710025212121) (lf 13624500363) (lf 13624500363)) (node (lf 86441664369572614550798358) (lf 115457138711701987074490430) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524816023577) (lf 3424615) (lf 66524816023577) (lf 66524816023577)) (lf 8117504253868195217548)) (node (node (lf 113809185431687) (lf 7449960523) (lf 113809185431687) (lf 113809185431687)) (node (lf 8264866511433774596240) (lf 3318163) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115557187741) (lf 1425454) (lf 106115557187741) (lf 106115557187741)) (lf 8855446076609906966728)) (node (node (lf 47830836387863) (lf 1974385) (lf 47830836387863) (lf 47830836387863)) (node (lf 129205167055019) (lf 3408159) (lf 129205167055019) (lf 129205167055019)) (lf 35738356228129) (lf 66526963769369))) (node (node (node (lf 40133852209157) (lf 9298154428528259072156) (lf 40133852209157) (lf 40133852209157)) (node (lf 15944730714125) (lf 13946306040904549089338) (lf 15944730714125) (lf 15944730714125)) (node (lf 93091568025198314593222676) (lf 3375437) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 119310502125705)) (node (node (lf 42334217805837) (lf 141302345375905) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010483411371519295630) (lf 70927023808625) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115288604825) (lf 3178869) (lf 106115288604825) (lf 106115288604825)) (lf 131406606491851)) (node (node (lf 9346855575561) (lf 16175161549) (lf 9346855575561) (lf 9346855575561)) (node (lf 98967322140804) (lf 3227913) (lf 98967322140804) (lf 98967322140804)) (lf 9298023808194401697948) (lf 7852433477)) (node (node (lf 100615985488007) (lf 66528305913909) (lf 100615985488007) (lf 100615985488007)) (node (lf 12684992677) (lf 3260715) (lf 12684992677) (lf 12684992677)) (lf 869299194305118368) (lf 136904298930329)))) (node (node (node (node (lf 4630585349) (lf 14967070923) (lf 4630585349) (lf 4630585349)) (node (lf 48932092846101) (lf 69826975162455) (lf 48932092846101) (lf 48932092846101)) (node (lf 1071961176664260774) (lf 3359031) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 11953940565911115702276)) (node (node (lf 110511187435657) (lf 123710025195679) (lf 110511187435657) (lf 110511187435657)) (node (lf 103914386186381) (lf 14020088513050675216444) (lf 103914386186381) (lf 103914386186381)) (node (lf 7986405399) (lf 3359063) (lf 7986405399) (lf 7986405399)) (lf 12175328519692063694858)) (node (node (lf 112711552835717) (lf 13208400242012120989734) (lf 112711552835717) (lf 112711552835717)) (node (lf 35736342732817) (lf 141304358969569) (lf 35736342732817) (lf 35736342732817)) (node (lf 12685107355) (lf 3162491) (lf 12685107355) (lf 12685107355)) (lf 62127843434513)) (node (node (lf 936836693155233932) (lf 69826572574767) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 2751782949) (lf 3195157) (lf 2751782949) (lf 2751782949)) (lf 96114251527134608856891438) (lf 7986667591))) (node (node (node (lf 1006706695) (lf 53332555767837) (lf 1006706695) (lf 1006706695)) (node (lf 7969822190145161576596) (lf 66528440393785) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3020234769) (lf 3326271) (lf 3020234769) (lf 3020234769)) (lf 47834057990151)) (node (node (lf 5033385995) (lf 9371954918371161194654) (lf 5033385995) (lf 5033385995)) (node (lf 52229017165851) (lf 69827243729007) (lf 52229017165851) (lf 52229017165851)) (node (lf 66524816023607) (lf 3490145) (lf 66524816023607) (lf 66524816023607)) (lf 100344237589254090412032012)) (node (node (lf 43433863536651) (lf 15503794345) (lf 43433863536651) (lf 43433863536651)) (node (lf 123705863954577) (lf 9482770506747171569856) (lf 123705863954577) (lf 123705863954577)) (node (lf 68723839311925) (lf 3383707) (lf 68723839311925) (lf 68723839311925)) (lf 114912858284177)) (node (node (lf 99516071190661) (lf 132507192058031) (lf 99516071190661) (lf 99516071190661)) (node (lf 32438747488267) (lf 3162395) (lf 32438747488267) (lf 32438747488267)) (lf 140200551833759) (lf 66526963769431))) (node (node (node (lf 11208417415) (lf 123709890928797) (lf 11208417415) (lf 11208417415)) (node (lf 102815008792731) (lf 17249018041) (lf 102815008792731) (lf 102815008792731)) (node (lf 1532085) (lf 3342663) (lf 1532085) (lf 1532085)) (lf 48933166964805)) (node (node (lf 42332338626571) (lf 141302345490649) (lf 42332338626571) (lf 42332338626571)) (node (lf 88521357582479) (lf 140204310257855) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115288719529) (lf 3244399) (lf 106115288719529) (lf 106115288719529)) (lf 61029271330891)) (node (node (lf 96217938911371) (lf 13355992209000575352874) (lf 96217938911371) (lf 96217938911371)) (node (lf 24741763391493) (lf 3449251) (lf 24741763391493) (lf 24741763391493)) (node (lf 139100906021021) (lf 1687630) (lf 139100906021021) (lf 139100906021021)) (lf 745557)) (node (node (lf 30238650327047) (lf 16175194321) (lf 30238650327047) (lf 30238650327047)) (node (lf 1417261) (lf 3522847) (lf 1417261) (lf 1417261)) (lf 8657575993) (lf 123709622509721))) (node (node (node (lf 40134926082057) (lf 69825498701915) (lf 40134926082057) (lf 40134926082057)) (node (lf 51129237069837) (lf 139105067032763) (lf 51129237069837) (lf 51129237069837)) (node (lf 16443187381) (lf 3490125) (lf 16443187381) (lf 16443187381)) (lf 14564335817)) (node (node (lf 81000834017453136196747268) (lf 9445746397716005126304) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8191210140627843072142) (lf 70927023743041) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9150449853405433594024) (lf 3309941) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 131405532684431)) (node (node (lf 2214731789) (lf 15772262573) (lf 2214731789) (lf 2214731789)) (node (lf 56628540153895) (lf 3522827) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244527) (lf 14832836821)) (node (node (lf 963857191877664902) (lf 13724918087123332661300) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1433647) (lf 3457325) (lf 1433647) (lf 1433647)) (lf 1153027620231119008) (lf 9150593986187843240088)))) (node (node (node (node (lf 4630683653) (lf 14698504347) (lf 4630683653) (lf 4630683653)) (node (lf 84628054252196339615170568) (lf 13798732086115580952630) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8781505959233624260750) (lf 3178809) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 116561924391109)) (node (node (lf 7379382255801213173892) (lf 140202833862863) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 121508719763613) (lf 139105067245757) (lf 121508719763613) (lf 121508719763613)) (node (lf 12416639127) (lf 3490135) (lf 12416639127) (lf 12416639127)) (lf 120410282221707)) (node (node (lf 7527046286980976582794) (lf 1892519) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 53328528744465) (lf 141304358772929) (lf 53328528744465) (lf 53328528744465)) (node (lf 16845889723) (lf 3244411) (lf 16845889723) (lf 16845889723)) (lf 62128917192781)) (node (node (lf 15944596496389) (lf 61030076637231) (lf 15944596496389) (lf 15944596496389)) (node (lf 92919941079177) (lf 3326229) (lf 92919941079177) (lf 92919941079177)) (lf 140200686117051) (lf 14967054551))) (node (node (node (lf 1543626759) (lf 68725718556749) (lf 1543626759) (lf 1543626759)) (node (lf 1269787) (lf 13872528070710259515448) (lf 1269787) (lf 1269787)) (node (lf 7583670289) (lf 3440961) (lf 7583670289) (lf 7583670289)) (lf 118211393167559)) (node (node (lf 10403029131) (lf 1843297) (lf 10403029131) (lf 10403029131)) (node (lf 34636696870927) (lf 69827243532351) (lf 34636696870927) (lf 34636696870927)) (node (lf 35737953542185) (lf 3195235) (lf 35737953542185) (lf 35737953542185)) (lf 12249052440094493409292)) (node (node (lf 43433863667727) (lf 16711753897) (lf 43433863667727) (lf 43433863667727)) (node (lf 123705863938201) (lf 3187075) (lf 123705863938201) (lf 123705863938201)) (node (lf 33538661785629) (lf 3506559) (lf 33538661785629) (lf 33538661785629)) (lf 123709085556937)) (node (node (lf 117108525670533) (lf 140203773485263) (lf 117108525670533) (lf 117108525670533)) (node (lf 10994736881380318601226) (lf 3293467) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 9371810785588751548574) (lf 66526426882073))) (node (node (node (lf 1122313) (lf 139103053717709) (lf 1122313) (lf 1122313)) (node (lf 120409073885339) (lf 69827377979483) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094107701) (lf 3457353) (lf 4094107701) (lf 4094107701)) (lf 99135164195684672269221896)) (node (node (lf 15944059559941) (lf 123709890961617) (lf 15944059559941) (lf 15944059559941)) (node (lf 105014032031895) (lf 9445881521099197104318) (lf 105014032031895) (lf 105014032031895)) (node (lf 136901614297257) (lf 3342703) (lf 136901614297257) (lf 136901614297257)) (lf 52232104501263)) (node (node (lf 113810124955783) (lf 1925291) (lf 113810124955783) (lf 113810124955783)) (node (lf 10773348927599370633253) (lf 3547567) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 106115557073053) (lf 2064508) (lf 106115557073053) (lf 106115557073053)) (lf 1794261)) (node (node (lf 10256777044238889312262) (lf 1974481) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11068316684945203691532) (lf 3260709) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 141300197744829) (lf 123709622493385))) (node (node (node (lf 92918464454791) (lf 69825498701903) (lf 92918464454791) (lf 92918464454791)) (node (lf 51129237020685) (lf 1144052860663316666) (lf 51129237020685) (lf 51129237020685)) (node (lf 12148056213) (lf 3457359) (lf 12148056213) (lf 12148056213)) (lf 50033081294923)) (node (node (lf 112709673787531) (lf 876645) (lf 112709673787531) (lf 112709673787531)) (node (lf 18144022470673) (lf 70926889590849) (lf 18144022470673) (lf 18144022470673)) (node (lf 9150449853405299277976) (lf 3228023) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 8781650092566125297806)) (node (node (lf 88520417992845) (lf 16980222125) (lf 88520417992845) (lf 88520417992845)) (node (lf 10847144907794660253702) (lf 3260685) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 35738356211743) (lf 14832804037)) (node (node (lf 13745439023113) (lf 136905641074869) (lf 13745439023113) (lf 13745439023113)) (node (lf 7449600047) (lf 3178801) (lf 7449600047) (lf 7449600047)) (lf 55530505183301) (lf 8255152219))))))
set_option maxRecDepth 524288 in
private def p700452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2240064e5983ca08dc11a849b01120bbc0a2800c9caf12c42668e4b0465391e51384e10fba29620b8c2fb04de02b400c81711ab20c8418783231caa2df47238b47089e2e640d44e559a86352454285c5033a034c1378d47047e0a9c15480ad003203cc07886ad07ae392459f8b95035206ac22e87650ada219c289880f05ea394e0a88e518846353a727c9ad120d39261eb86ad1a8a2a142e28bb7049a093c28087fb0ada219c23887771c8b08f45ecc095063b10d46a5417795962b344888a1c82e30674069826f1a8e08fc17d82a70a520aa441280ad003205c46ae8aff063a113c26189e91c8e39141268bb7167e2f640bb832596aa34a454c417782ee342c13788bf064a08445234e45815a393a720cd291a5630f218ec26f015a006418e8b7916fa2cfc5a38bb71c9138ee5aa8d2915290c76056826f003205dc722417184de351c0ce80d3047e0bec154885b1aaa215c4258763054e37cc71d817115da2c0c6b08d5b113623e43a68d4306160c740738d491a8a35340f385650aa60bcc11b820d8936116a0b8ce4104de02b400c820d167e2edc0b88b7d168e39265cc81af03521d5c183824e82e3083459f8bb71c7609bc6a3819d01a608fc17d82a9109637cc42b8763150a0a9c2948825015a0064724880b152a34a45aa81711c9f0c2c722c0f1087a39146ad4e4d896212cc11e8e4b812a352a0b8c2fb1c7609bc6a3819d01a608fc154884b1be6215c3b18d49113a23e4382820d167e2edc0568a851c9220244028019167a001463e8e4b1ab61d3439c87471a86355c6a981710c5a1b92725c26f015a006471e4e498b8a0674069826f1a8e08fc17d82a7015a00641278251060e0c2c2808d4501e20f5c2b6847108fa08dc3d78a58841b390471d826f1a8e0674069823f05f60aa44258df310ae1d8c1538529104a02b400c8b95035e06a43ab87690ee61dc4106831d060e093c6a18d49177622745a38a9911f22d1469487050e761d240028b551aae354c62d862d0cbd390613780ad0032113c7208e4796f22df459f8b47176e2e64128824d0eae0c1c0d54e419c82356c13780ad0032391617d80d302ee350c078874d084610d40cd81971a9e390e6a5808b1bdd3906227826f015a00647208b3f176e09441268757060e06ac5cd8e3d16962dfa71dca3304de351c0ce80d3047e0bec154885710961d8c3c582a70a522094056801915ca2cac58b8d5b1ac238e46938b631a6a38ec226844f1c822cfc5db8cfb04a209344028a5f0b0e38fa720c26f015a00645bc8e3d887a111c0784e3b84de02b400c8e3d08a215ec5308e410eae390c59f8b79172a06a418e8e3a9c872edc67d824f056e38fa720c1af172a2cfc6428cfb0eb6201471fcacd1596263c50e4e3d84de02b400c8e3d035e06a43ab831d04a22edc59f8b791c7538f60568b9517322cfc5a38bb716fa09341858e3b887a03c271cca951532298452f846d1c6f1dcc71ac2511c6706bc718cbb71c5f34645ca4e2d8aea161c6a4815105ed38ae250849b15b938a62fa85f90b3a168c273845a9c4f23e447b88151be5389644f89cb02aa1cec3804e238a5214e4710c3f51a99387e47d88f903321bd43d3880f117938764c389951bee106a70dc349047538660ff82030cc9380e2d78e029bf7226c6fd441f81921aac067841e9c1b29cc7064e1790aa21243b14e159136288c56e4e0f9c1e271c5118ada9c27227c4e58ade9c23271c56c4e0f93f61d8c4e38e0d912a2b7a2b4c5690aae116a705c2331a8938264e08a7115b5381e70389069be71f546f94e07926624d46a980751a95381656c8ae114ea380e2da845a9c03067c0d18da89bff09741544dfd8c0217f46d4c0051b521d6a6fdca230f6137e6391870b1a8637de0aa8d569beb23dc47d879f112a37ce3f087629be314d429584529bdf05340a3800c9bdb04940aa82d11122355a6f5c07100e6352c49e8d529bd324f46a54de79bba352a6f2c96d120d378e4998906938f27044e389069bc305543804ddf95fe377649d8d5c9b7f24e449d8dbe9bb727945234dd99532375e5238dd59a5234ac6854dd38b52353a6e8c8c50d7e373e6588dcd9a5631c26e5c155032937264e58ae09b8f2f246e2ccb91a61370e4408d569b8324c44978dbf9a9601dc6a94dbd918e231457587091b77357c6dcc9791aa936de38987091ab635546dac96f1b6724bc4834db1998a240a6d7c8470ec536b60028b4f169936ae38288cb119a220441d8d570e6235526d4cc8b1b4f336c5a44da595b235826d1c83b107a25ce6aa89731abd36864ac8d9f9232241a6cec4d709c6116a6cdcd8f119936666958cb09b2f357c6cac96d1b2724c44834d919362353a6c7ccb11b1b34ac5e14d8b979a34dc6574d89937635826c3c4eb09be116a6c2cb09148d360e4b989069b031f4c3ef87629aff0cdc6a14d7d907a23326bdc8cd119620dc6b64d798af62be42ec479b9222125c3cd875b190e322c5a18b4b19fa330c50f8989120535de0a4814f02fe003430d86ce8ed71dac4fc4d75861e15e443c8249059e0b4401f81de9ae712b40f38a2e940b1e1c2418a049ae31f2c51e4d6f888610c41c4cd4b0712353a6b6c87510f61d6a6b5c7250f961972064c0c90d5535a637c870101921aa26b3c7010e061cc43544d65948e28f42478a1e9ac7199432e803d0c79) (q (ReplayFast.packedGroup 6 0x2edc6588b3f16aa2e546948ebf83523af62368a989d2f3a5c720c46108da17647208a989d7708dc11e804b03f516ee4058e36856b0674069826f1a8e08fc153851308b615946a6845d0aea35646a885691abe2c146a18529055220940b880ad00320ad43ae876110ce1ab40798b7916fa39f459f8b47176e2e640d78757049e0acc7598ebb0b750ad60ce80d304de351c11f82a70a26116c2b28d4d08ba15d46ac8d510ad2357c5828d430a520aa44128171015a006415a82b30b763a5c7598ebb9bee3ae675b8d5c8cf31ecc4638caf16c62f341698125032e19e40c84df7899e1f3c2ec8c3f18862d5c5ad8baf196e088446388cd00be22043828df703253ade18e8eb5887a356a759c2bd0402080c758c5d9118e3abe6218ead997232da74bc19d1a8a06a45ca8b3f167a3a0e002803503f62f641194e6d90160942724ce3d1ab50c7649d831c856f343c5d742b5833a034c1378d47047e0a9c289845b0aca353422e85750ad2357c6a182a902e202b400c8d4904221d8c3fd880f049e2edc5dd8b3f168e2de45a28e55000a07f401a81f91ca60bc2108cd59160a14a44128d47033a1d9443081af1aaa2e5459f8bb71c920934127850f100a2a546948b55187a32c42ec8217118d05c61378d47047e067406982fb05520a9c0b88d510abe353410882b5061a039c6ac885b1aa90ad610882b7056a09bc6a3819d01a608fc17d82a702e235442ad854f08b6121c2af85631abe14a41548825015a350c741884b10b6215c3b1878b1d323a6c6a28e6d09b617a4250849d1aba3aa46b08e8f1d2e3aae4c38e911a9e107420b814712be0f4a754c89b1d472b745708961150139b6056826f05f606740698d47047e0aa415381711aa2084415a82b71a863a0c74c8e6d1d453a9e6ae8ea59be63a7a751c19d05f605c46a8826f1a8e034c11f82a71d060aa40568211056a0adc6a18e9900323a742fb4beb96be2faa750cb5f1a653a7e5138e629d3b06746a3823f054e156c2a7845b0552212c42b87631d3635143c585631abe121c2948825163e2cc44728d611ab6065c7478e391a4e2d8c69a8acd132e26546fb8d4e9d3713640f68e869d33351c42588570ec61e2c2b18d5f0abe216c2ad854f08b6121c2948825033a129424d85a10b4a177c2538d4f1ac23a1c6a28e891aba3a3c7488e9795ce3a5654a8acd1a4e3a4e69b8d349d23261c4cb89a71ab6355c3a6889911f21e844c1895d0df13a3e530880b04a22eec5a38c0d1912114c0d3875a9d1337cc7314e878fae08da741cd4304220adc13780d305f605c46a880ad003235641848d451cfa03cc735c19d1a8e08fc1548825054e14a42b18d5f0abe35342ad854f08b6356474186ad09b23a1c11b82330f661ddc04b88671aa61d8473587f31ac228947444e87833a351c11f82a9104a0a9c29485631abe157c6a6855b0a9e116c6ac8e8309b207b42568e891aba3a342fb8e87047a066c3bb86770fe53a1e04b80951aa6352c7358d61163a3a1a746c7b30f9608f4745c0971aa53a263568d591abe209474487b30eee1fc44338d53101e204c7358d6116322b72744c19d047a398c04a8b2d1a963a1e21c8d5a9d0b34ac6944e8389b2067425285a5046e08cc6b087b3012e39ac6a94e7d96f22df459f8b47176e2e640d481ab089e39ee3ab82509cd72bac38c8e7a842309bc6a3819d01a608fc17d82a702e235442ad854f08b60aa46a485a31cc235147328d59063e0842732c84b10ae1d8c0f9889d05e508466a1826f1a8e0674069823f05f60a9c0b88d510ab6153c22d8d490b46158c6af8d59042207cc17982ef115a22bc0a2814b1aae35840068aeb1cee39aa108cd591a86067411f82fb01a609bc6a382a902e23544153855b0a9e116c6a48e611a8a08442d185631abe14a441280ad003239946ae8afd1cfa39cc24f82f305de21cc407814502a6052c3b1800d1aae1d9473b88c31cff39fc6584e7d9a86067411f82fb01a609bc6a382a902e23544153855b0a9e116c6a48e611a8a08442d185631abe02b400c8e81029639f2740cafd1a9206746a3823f054e14a4154882505ea065c439880f0e0a230c3b18cb10eca39fe5aa8d29152a2a6428789e91c6539f60b88d51033a034c1378d47047e0bec15385631abe2bf46a18d490abe35340a8814502a6353c0068d571cee39ac6b08b1d084e356a719ce33049939ae6a1819d047e0bec069826f1a8e0aa40b88d51054e156c2a7845b1a9239846a282110b46158c6af8529104a02b400c8e6a9cf7230c6588e7996aa34a471c4e778e0a1c3c0cd8e75811a354a739c5a30bed39c66738ce9196939be56e8d609ccb35646a3819d047e0a9c2ad854f08b6168c26d8e651cdb2b942fb4e659a8e067411f82a70ab6153c22d84db0b4639942fb4e6b9c72399c4618d999b3234a2734c4ad144a0bcc177880f02a622ca732cd47033a08fc153855b0a9e116c2d185631abe14a41548825165a2c646ad8d611cce38e46948b551962230c38287131cca065a733c87310fe0bd4732c1531aad398e52c8781140d39862d181e509b20bcc11b8e5f901e1ddc3cf876282e30674069826f1a8e08fc17d82a7055205c46af885d10c615a44288d590ec60c8418783231a8a35246a18e5d83ca397403e814b046a1e7c1784e5d83ca39643cf82f305e2126c0a282331cb7) (ReplayFast.packedGroup 6 0x2c746ad4e81965a2c646ad8d610e3e220c6fb4a7f88b6357c41285f709b612846ae87cf14fe32c45aa8d29152a38e452d850f1ac23b644398e2a94ff3bc44638a7f150221cc4b08ae09cff351c0ce823f055221846aa87651ab235140d58e6b172a21e443e8e77967e32143ad4e539a8e158c6af87770a9e156c22d8529104a0674252849b0b4a177c25382371ac2398c6a288831c72357469487cf1db937160ce80d304de351c11f82a70422158c6a182a902e202b400c8ecb01e61ab474b819d1a8e08fc15385631abe1ab4154854f0ab6116c6a48e611a8a168c2438529104a35646e288670ff6203c12782f305ea2eec24f8153168e355c60687091ce6394c6ae87cf119a39a66588b551a522a5454c850f13d2114a6e2c19d1a8e08fc15385631abe0aa42a7855b08b635247308d450b4614a44128d590eca37147398e531aba1f3c74081531aae1c2473f88cc9ca708fc5968b191ab6358438f8e671bef38e46cc88c89b8b168c11f849f09b60bcc6ae88730f9e3b64463850f155732dc6e28a948b8339a473142119a860674069826f1a8e08fc15382a91ab205c400c8d510422115422c84871cee357c431856b10ca2aac4288aa1155e35346aa87631ca637dc2e085750b0e160c6b08d4f145a2b6c4dd8eb49d6739c44644df7961a2c2c57c8d5b1aba35845138df709362b6c727c9b31c9d37de52c879f125a393c56c45c1833a351c11f82a9104a0a9c2948d511ca63bbc75985c11bee310c5ad8cb71de21f3c75c4ef1918e23344398ecd0e3e356a6fbc5d9087a133c18ecd5b063a35722e0c2b308b235442538eb71aba133c3e78df70bb217046218b5b196e231c466887311021c7c7628ad89ddf1e2c0ce8d4503da391c6ae8b0b1cae176461f8c4316ae2d6c6868cb71dde126c77881ab172a2cfc642875b10f2231c3d987cb1d1608d2778cb0b0ed21dcc4638d8510e63b346ad4eef846e3a343ed88cd0e32354a776c7091aad3bae5b18d351599394e11f8d4903e63bac7294bfb9a6e2fea775c5b31ca139de6a88d43033a034c1378d47047e0a9c29482a9104a05c40568019150a15b41eb80f116f22df473e8ecb167e2d1c59e8bb718122e6400280351dae1c1477585831a9e065c0aa8def1cee355a775c19d1a8e08fc1548825054e14a476b8705160a3bac1288453101611842368ea19d421762775cb05033a351c11f82a70a520aa4412844f0a1e06bc3e18773152634a45aa8c3d1962176446384cb1102065c0cd8d4b1aae3ba60a48ee78116003276bcb051dae142c161825108a62324405846d196e37145494ee59aae354c0cb819b02923b8e046800c9daf2c1415a8453035e143c3e1877315262f666cc88cc856b113c23082510bb221e462288c916be32ea108cd51033a034c1378d47047e0a9c29482a9104a35640b880ad003215a46af8ec31a9a0ad425884710ada1404289821117b21d743b088670d5a03cc76b8e7c9d4331147508a9297b30674069826f1a8e08fc15385691d8611c42b68501096235346af8d510a520aa44128171015a00645ec8ed783fa13e472acb050b760aec1618e549d932eec736cd01181939565828ed69c833b4c6ad45bb8bb2390461e8b551a522a542dd8a9897b30acc1378d47033a034c11f82a71d8635342b48d5f160a350c29482a9104a05c405680191caa0b0c5ec87630ff609445db8b3f172a06a40d5846d0ed22a646cc88c697b335140ce87650eee06ac5ca8b3f167a001401a81fb17b208d272ac5d91c8230f40d48b55172a34a459f8a95176e39b2108c19d01a609bc6a3823f054e15a46af8d43055205c405680191d9603cc72a86ad03fa084474bc75d0ec2219a15acd591aa20674069826f1a8e08fc15385691abe2c146a18529055220940b880ad00320ad474b875d0ec2219c35680f316f239f459f8bb718123b2c764850b0afe0b0c2c1825108a6353c405846d152634a45aa8cb1118e23243e68705032e066c770cd53011a37ba764c0ad003209bc35680f316f22cfc59e80051cfa3b2c6a3819d01a608fc1538ec31a9a15a46af8b051a8614a4154882502e23b247708d5c9d93072c7644ee184de351c0ce80d3047e0a9c6a38edf9d863b6e75b8d4c9d972df45a38b9916f22cfc5db824d049e113c3ab81ae9d2f09bc6a3819d01a608fc1538ec31a9a35642b48d5f160a350c29482a9104a05c405680191d2e07f41088ecb0a160aec2bf82c31db61d8c3fd825117762d1c6068c8908a611b40d38a990eb634a43dc8edd96aa32c44634edb960a20943b28ed91dae357276cc7cf118e32c45aa8d29152a2a6471ac80b13d238d276bced31d693b566748ce69da736fc49c893b1aa6352c3e684cb118e3b461108ecf856e32ca765c19d1a8e08fc15482a71ab207f476582109d9b220c4408d611aae26e456f4ecb833a351c11f82a9104a0a9c29485691abe2c147598ec31a9a3adc6ae8ec99bee3942763c50f15293b166ab89b91ab508466a38ec31a9a15a46af823f1a923b0440787630422142c1268bbb168e2d14002803503f2394e72982ee9d8715942a9845a9d830bcc17a814b03f108466ac8b050a52209472082109d2f35640ce80d304de351c11f82a70ad2357c5828d430a520aa44128171015a00646a28e7d01e239541598ebb0f661ddc3b187fb1d2e142c1618251118e))) (q (q (ReplayFast.packedGroup 6 0x1dcc0d78b95167e3024642845304921d6a729c26f1a8e153c2ad845b0a5205c405680190bbe394a78ec873110635842d28b1d145a26e45704f1b89b62cb43ec8e9e9e33116c6af8ae515fa2bac6ae8d6109b6289c2d28e9f0f3e3a8a5ecc019015a09bc0b8819d01a6351c11f82a9104a0a9c77d8d5f0abe35342a7855b08b6039c6aa8861109e1d8c78a8529087e10dc2128d5b1a96353c6ce85a10bee2cb458e8d5d1ac21f3c5ec8e389e2f143c5494f15833a351426c81ed046e1e8c21b84251a96353c1c285a1095d37de1378d47033a034c11f82a9054e157c6a680e71aaa218442787630a9e156c22d8efb1abe14a44128171015a00642d181f305e621cc45688af1aae358438a8aeb1bed38de5cd8bb99b4e001204dc26f1a8e0674069823f05520a9c1088efb1abe14a44128d5902e202b400c8d511772026c71b843b02f2353407b8ec316f22df42438b3f168e2edc6048b991dad3c4e62182d31e232d6c5ea4f0f915626e437c4e379ab20674069826f1a8e08fc15482a7042235445dc809b1df6357c5828529104a05c4390844702ea11046ad8d4b1276357426787cf119a32cc65b8b5716b62ebc62182210576176204dcd5104de084405680191cfa026c71b4f0d8afe075c16941ab919a23243b4887903563c2e3ad8ef7972a3464642409b9dee35746a28bb91ab235441378d47033a034c11f82a9054e084477d8d5f160a05c405680190d5a1c840738d4d1d86026c4338761088e10bc2208d5b1a9e352c785893d0fe53c2e1c284dd1e1208dc041808f094a00341e189b1082d026e6a28825033a1d943bb81ab172a2cfc59e8005006a04a4784842f0882353c6a584dd070a026c04782371aa6003425287cb0786233420a8417195e056c4c38b631aae31ec440862d0dd53c2611a849f04793c1e2298b951a32302277bcd511dee08424d8c9b71362241a77cc09b1a953bde22384411ab638d649d8d4a977335646a8826f1a8e0674069823f05520a9c1088efb1abe2c142948171015a00646a48ecb1c6a2ee477c8d5c977335646a8826f1a8e0674069823f05520a9c1088efb1abe2c1471a8019015a3b2c5dc8ef71c6d3c160d78b95167e2edc763824c9def35246ac826f1a8e0674069823f05520a9c1088efb1abe2c14294882502e202b400c86ad0e42039c4338d4d0ff63b0c1278487176e2eec59f8b47172a30346448efd1dee23342608cb1035e114c5aa87730a1e34a45494efd8f721f0c3ad4bb99ab235441378d47033a034c11f82a9054e084477d8d5f160a38d41088d5904de351c0ce80d3047e0aa400c80ad1d960a9c77d8d5f160a05c477e8bb909963c0e6a58f0192763bfe2238d5a9dfb09bc05680190f9a354c49c8e489df715ac4328d4d01ce355277cc4cf0f9e2ee471b8ef7904a3564356872110ce23344078cb3196e2d5c5ad8baf188617642ba817505e607241104bb99a9214a44128d591a8e02b411f875d0ebe21846aa872101ce23346a68cb3196e3b0c5ab8b5b090e2ebc62185d90aea142c2178175049a353c1108bb903922d0c17982ef1866058c2cc8ef5956a22ca71acd5104220064056826f1d9638dc6ac82111dea35146a4819d01a609bc6a3823f055238d41534ef59a8a35240ce80d304de351c11f82a70a520aa44128171015a00643b2877710c206ac6aa8b950e42039c59f8d4d176e3b0c126824f03ca142c4028237119212c4779ccbb1de329fc2ec4eef8eb606bc772c80b08da2a4a76ec7af0f520bca75cc1af1d1b143c3b98a929d0332d473fcce9171d39a62208d4a9c6f10ec07b4e358d5a039c4338d4d101e3b0c0f282f31c5716cc6e2c42f1a9d29fe5af8c4484230674069826f1a8e08fc1538d590422158c2a7855b1abe116c53f8ae515fa2bac6ae8d6109b616942fb4a7f84de351c0ce80d3047e0a9c108854f0ab6116c24385631abe350c29482a9104a35640b880ad0032371453f8e350ec2219c35680f316f239f459f8b3d1812001401a8e2b1c6e35743e78e69118e233444188810e0a35846ab819b032e2c740a48d5b001a1c9473a4e37833a351c11f82a70ac6357c29482a9104a2cb458c8d5b1ac2220c71c8d2916aa32c446388c90f9a1c143898ee49c57072c3b0845b104a39fc6ae87cf1c6e17dc25884d70942352c0328221175e2d5c65988c710e6220c4408d611aae38ac57089bf150139fe4128a2709b6398c3d985f71c6f15d42d085a51a9e358409c888305a6362c4634e3594fe351c0ce823f054e158c6af8529055220946ac87630ff6213c6aa8e350bd23a046ae8e7f0f9e3ae46588b551a522a5454c850f13d238da73fce811aba06746a28e8d1d7232c45aa8d29152a2a6428789e904a238c40d44e35833a351c11f82a70ac6357c1548a7f0ec6213c6aa8813101e153c2ad845b0a5220946ac8e351a8a394c73f8d5d0f9e17dc7788e2b196239e46b04e7f9ca639ae26d85f69ca7357c412849b0b4a129c6b088831c7234a45aa8cb1118e1ecc3e78e631ab938d66a3819d047e0aa43b1884f1aaa204c40782a70a9e156c22d8d5909b239ac4418d610b4a2b742568a25046e08cc04b87f294ff351c0ce823f054e158c6af855b0a9e14a415488251ab21d7c3b288611aaa394c73f8a7f1d0235743e78eb919622d546948a951532143c71a4eb9918e2334441871f1ac2) (ReplayFast.packedGroup 6 0x15fc7728b3f172a3afa772cbb71812094477284529e7317641698461091a06a45ca8b3f167a3024002845303b23cde2878f1f15253cd64dd8e03082d3cce1e28d929e6309bc6a3809b1a8a0c9c6a48019015a39f415a8d5902e208fc0ce80d30a52141c2338bd90a760abc0d4845301ee20945ca857f0e422cfc0d58b3d176e32bc002825116c604a40eb88791e5f2f341694f218a1609420d5c1ab10fa232215ac09b1ab209bc6a38d430682354478b82b49cab39546ad4f1d98f634dc62c471590021db459e8f1d16890ad61378d47033a034c11f82b5055e356404d8d43067635141a08d510652352438a8d5f0ad63c82783cf07035d3cb6400876d1e4732146448f1d967e2d1c5ca8bbb1e393c866a383411aa2353421e8f199c6a356a776c7cd0f9e3b4e7908d52985f04e42254715803209bc0b88d430a523c8c38a80d3162a356c76987051a8e3cb46178d5d1dda220415e82c310fa355c2ec8c3f16ae2ebc686822100be06540aa8d4f0846353476184871e313bb67918715003209bc0b88d4301a62c546ad8ed31e5a30bc7768d5c9e5b2c546ad8f25899e132c6f34b1588861c4c6a58b151aad3a862c38e8f1d413c8e13780ad003220d441c880101e62de45be8b3f168e2edc5cc8f1d84a2113c0d742b5813609bc6a38d43068235446ac82b51e2f2c346ad8b051cab38d46af4e418396001271acd951a9610d46f0c97b1a9926e603b82209183132c71a42b584de351c04d829f104a350c1948d490682354419d8d451ab205c4056801901a60ad438288c10a0e119c72a8bd91abe114c431886510a215fc0e684b51aaa1d8c38f87090e323c746ad8d571aa618fc79288c7195e32cc5b18b57179a2ebc1698221024a3902460cd59013609bc6a38d43067635141a08d510652352414f82b50e0a20940b880191182357c431886510a235543b1871f0e121c6478e8d5b1aae354c791863f1e5a231c65b8b5b188617642c385831ac2353c45589b91bc1230615a8705104a05c413780ad0032230478b8c2f1aba3cb4776c8c719663bb45ab846d1a1a291a796cd43015a034c44082bd10f20b0c6ab85d9187e2d5c5d7822100be06540aa8149029e353c0068423085210c46a680f11a96356c5bc8369167e0fd45db897104a214041ea4eed8e0a350c05680d3196632dc5ab8b5b175e310c2ec850b057615fc2c184530442353c604805f167e06545bc81551dda03ca617cd4302e209bc00c80d31e5a231c6178cb108da0c92796c70511020af41618f2d1aae17646a58c3f08522d5c6a78baf02aa0884720c05f032930be05688c7196e2d6c62185d90a160aec2bf8453181239046174f17803202b413781711a86230438288251a8e034c26784b50982080426585cd1aba352c79688c7195e32c45b18b55179a34a41698125032a02646a987191aaa03cc430884f16f21d8c59f878b18123c7c78b84529e5b22046ab8b151e4f24ec6ad4b158e0a10c43928d4f1aa6055404c8194918320946a387cd0f9e085c10188c11aa63574793844f08da2c54795cefd04a23ca66448db79a022eea58ac8250ff6202c5498d2916aa30f42ec85750b0e160c6b08d4f1c8235544308763144636dc58a8d5b088624fc6a54db79b6e355c6e4c8ab1b91390638f8e409e4f085c3e18b7f035e34a45ca8b55167e30f460485d90a1615fc2294f2590e6220c6b089b91e1e25746b44f23899e3c8649c8d5c9e3b355438f8d5b1da71f3c10188c11da6357268bcd191a2d30be59f8b7901e52dfe3e181af172a2cfc6428efd10162a5215ac82504de02b400c8715056a141c23383db01e2152c5bf8cdb185d3abe75788cc97b3119c2838bd8856b09bc6a388250e2a357c43188510ec61e2c0b88019056a357426787cf119a32cc65b8b5716b6343462185d90afe3c6678f8a469db31d2c6a942b5803202b41378171104a351c38a8d5f10c621443b18eb71a9a03c45bc8b7d167e2d1c59e8bb718122e640028ed9090e289c15a88cd196632dc5ab8b5b18ba310c78c81af08a61dc428585d90996084c6a58f1b927e19946a94f19919a32cc5ab8baf03961184110806500ce3c566a58efb927e354a15ac8250f861f340d78d53056a15d42c385831ac2353c5878e091bc53b660ce8ed9035e1d5c3e18251119a14042858cb708b62d6c4fe8c430bb212c4265848506ce352a76cc23f08ba0ad422d85750b0e160c6b08d4f1daf29d41e085269cf730242294df788a62f666048c0d167e2d1c5ca8bbb17b11c560b8826f015a006472a8df701e2084438a8d5d099e1f3c4668cb1196e2d545ad8d2918862a542ec850f05863b6272ac26f015a006429b853b0a5a03c45bc8b7d1ca72cfc5a38bb717322f626fbcb7916fa2cfc5a38bb718122e6476b844d08a22f6673d81ae8e2b05c413780ad00321c5422784611ca91c561088a33035e2e545ce8b3f169e321468b8cf70e2a23346588b551a522a6454a8e3913ee143c40588ff14dd1c5610b8efd04923952108c7c30ee623346cc8a98813735640b8826f1a8e02b411f8019033a034c15482a7104a14a41088efb1abe026c2af854f0ab6353422d80e7090e3554430884f0ec61e2c6fb8d491e2a3c645ec872b0e4e1c546ad8d531aae3c6c6ae87cf1e3a231c6588b551a52394c78f8a9314b63a3c6b08b1d145a22ac56e4f1f88da)) (q (ReplayFast.packedGroup 6 0x133c71d8f3f1ac2161c2ec8e7918793cfe3dc874d04de351c0ce80d3047e0d0c154885710961d8c3c5885d1abe0a9c294882502e202b400c889b11f21e8c79e85750b77176461e8b551a523b942dd4f3d91362b7428c8ea89c7709bc6a387b9033a034c11f8d4306860aa442e8d5f10ae212c3b182a70a5220940b880ad0032352444e88f90f4a0bcc2ba85d90b7630f42878e3a9e5f1d346a3819d047e0d0c154885710961d8c3c5885d1abe0a9c29488251be623e4439889d11361ea46a48d610b0e3ca479c84b10bb230ec79b8b6303fe3cba79cce6308fa296279bc5871e6e30ec61f8b6316ae2f345d782d312f2080478f8ea09e6f085c1018f139e261762798cd3717993ca60928196976f09bc6a387b9033a034c11f8d4306860aa442e885710961d8c15388251aa205c405680191a8a39f43eb80f107ae2edc47c874d1d692ede6af85291aa2067444e889b0f5635246b08e8715da161c25884710b7614042b647b984de356415a809b15ca1ee45db8f291ab62c1c57a8d5d1ac2356c6a385631c7f11142198d4b1c7e353a795c9751bc53ca615a8bb704de351c0ce80d3047e1ee42b182af1e4721946aa80e71bc13bf667e8a1c976f026c15a8d591abe2c0457e8d5b176e357277bc2511e521d6a76bc4af1ca7352c1c28d4e976f24ec4968d4b120e10dc54fc9711a991f0e4628caf19662d8c5ab8bcd175e25e23dcc09b056a35646a88b0d160a11466ad84511abd163e52c8a9f15b5114621d8de0849b2d140024211961a23046ad41d18e2a001204dc2b5013605c41378d47015a08fc00c819d01a607446a8833d065635146a482110ac60abc4328d5501ce163c22887c302ea351c0ce823f1aa2158c15788251ab209344668cb316ae2ebc6a68bb711060af43dc8d60976f067411f8d471ab209346a88563055e20944668cb316ae34345d78caf16c634d45e6886310a21d8c3c589791e3e37dc23082210576072c0028b41168a2d0c5a38cfd177609444058de11ab611142198bb7148e352c6a78d611aba2c4c71fc5a909e217c26e4c59f0b4a116a228c26f1a8e0674069823f03a235441088563055e20946ac82b5049a05c42c788cd19662d5c5d788651aaa039c6a6809b0656352419e8d4508a2220c15e8d6102ea1ee65898221096217c42d48d4f08662dfa228c01904de351c108819d01a608fc0e88d510ac60abc43188510ec61e2c04d832b1a92114478f850b0a1e14044128d59056a09340b8858f119a32cc5ab8d0d195e2d8c69a8bcd10ca35540738d4d067a351405687c305a608040e5800516822d0c67e897b1ab611142198d4b1a9e36743dc8bb7948e38fa3e1c17305691ee66b08b130b5217c22c7c2b5042209bc6a3819d01a608fc0e88d510ac60abc4328d5501ce353443188510ec620946ac824d01360cac6a4833d1a8a05c405680190f9e080c3dc858f089a1f0c43c8f2a8f8735745918d470ac623246578b63179a34d43e182d30aea17c42788d4b088a2dfe4bd8d5a8f873574591878b025204b409782bf000a353c6ab8b41168a2d0c5a38cfd17760944405897b1ab638fc6b08a230b5237222c7c01904de35646a3809b03a2354419e8d45065635243dc82110f9e357459182030f860ad40ce80d3047e158c15788651aaa039c6a68825049a05c405681af02e62e5459f8bb7181209442298879090e23246578b63179a0b4c2ba858f0b2617c46a78d6109ce3b5c22d47b98f86113c12481af1dee3bf2108c26f1a8e026c0e88d510656352419e8d45056a35640b880ad0032034c6af817902e605d43dc82110a0e119c1ed85471856394c61647b99a8e08fc0ce8825106a200479682af1dfa1d6c5ec81cf10fa121c4658caf19662d8c5ab8bcd175e0b4c110850b08c2094471887b884232dfc4668caf196232cc5b18b5516ae2f346948baf06a60af443c887d044211847728251176e2cfc5ca82109dcb114479b435392f20d4c59f8b950a961ee4230846d04422a4c0e5880b1b6f00141288db716892dfe3e18b7f10f23c8c77e4b7f840623246578cb116c62d545e68d2905a62dfc285846d1526202c7954eb98e421cac3938db59b6a3552746cb45006a00126dacd5b1b6a354a4d7c9af136a241a5ecc54f0ab6116a4bcc1cd05a6122411047b988a606bc6068757168e2eec128454b889e3ae21a9cb3d1dca001428581cb02520b4a127cc2b0a95074615a81d11abe111c21d8de11ab50936390872b1aaa25e46ad41d18b8a0ad40b6809b1ab205c413780ad00323a340fe835305663b2c21d817902ea03dc41c824f19661ee45ab850708ce2f642e88baf049a114c5db8bbb167e2d1c5ca8b45035e00143e181d0849f23244668805049e3ca477e4f059a0232223dcc839196232cc65b8b5516ae2d6c6948baf18863c1459f8b951e621764285824d17762d1c5a28c0d1912001479c81a71dde1ee479dc1d304413ce62858b7f08a6124c1104f3190723c1459f8b950982084610881ae9e0b2edc782845104993c166588b551a522edc772824f089e1d5c7824ed1899e176275fced1119907460e882209d1b0ad404d8d5902e209bc6a380ad0032351473e83271a923cc421d817902e603dc41c81ab195e32c465b8b6316aa2d6c5e68d2918863afc2ec8f3908c221e443e81a9172a2cfc5db8c8504a23a343ad4ebf8a16) (ReplayFast.packedGroup 6 0x352c2fb8e990b4a35844488d570e76066c0cb807f1dd10a7e1a285a31cc907463dc826f1a8e08fc0ce80d3053e38cc47482af03a20d4e5548d5e83a309bc6a3819d01a608fc14f87b91c6623a41578529065a35247968d51176e36e46ae8e7d15ca05c405680191d4235842c385d903a230ec61e8c3f16c62d545ab8bcd1a522ebc79f8ea710023cdc7728353100a1f2477b4ea1853e1ee46a88f2f176d38ce796819d047e09bc6a387b91aa22edc14f8db91aba39f45728171015a006406982a9054e2094425885d10b6215c2948d5f1aaa1d8c073878b1a9a3b0c2438e331e3e3a846b08f2f96363bfa719c26f1a8e0674069823f054e2edc3dc82a910b635540738d4d1d8621746af8529053e20946a88db91aba39f45728171015a00646a48e650aea176461e8b551a5238ca796c19d047e09bc6a387b91aa22edc0698d45067e0aa4153884b10b6215c6aa876301ce353476181ed1d0e13747344e7d81a612c42678d45067e0aa4153884b10b6215c4708d550ec608dc07381ed1c8b3b0c6a64db9853e2edc6a887b916563bfa14fcbb71aa21ee41378d47047e06740698e4504de351c6a8829f176e39f46ae8aff1612357c6ad856b1a9a039c6dc4e7d84de351c6a88bb71cfa3cba781c92d120d39f61378d470f72354414f8bb7150a2bb45818d611ab610ec2178d4d1a9e159470185531d86289473e4f018a32144c56d4eef92de241a14fcbb71aa21ee41378d47047e0674069829f1c8b0abc42d8d551c77039c715cd4d155b111c2208d5b1a961c5649885bb92e2241a2a5c4cf09963c0c6ae429f976e35441378d471e5e2edc71d8e2b1a9209bc6a385bb053e3c046ae8d51099e39146b0858702e214a42ec8c3d16aa34a461f8b57175e152c29487b902e209bc6a380ad0032067409482b9025e05bc00282211aae2cf45a487150f661efc3e487d1167e2d2c6a98b9519161ccc777875b11e2357c3fd88990ad61d8c6a680e71aaa186455687889e0335441378d47176e3cbc5db8e3b1c5635247228d611aa2161c5198f0102e214a42ec8c3b16c634d461f8b57175e3d0c1378d470a9702b400c81d11d4e10ec6a68ec3090e3c7c4008ea083a330f45aa8d2918762d8c5e6826f015a006403081d10a9520063b688011e593d0e0b8826f015a006409482b902de0b040028221167a2d045a28769167e2d0c5a38b9519fa2eec0d7844d089e09443ac880b02ed3c066a88e3b0996352c7808bb69e5b3cb43ad4f3f82e62eda797cd5f0ad610ec6a64ecb9a262ece65c8bb29d4f073c2ec8c3b187e2d8c5ab8bcd175e0b4c3c6822086a7088415e83528a9705c413780ad003201840b781ff000a0b4c59e8b45100a2cfc5a38b951776152c1284bbf995a2efa73ec9bb15c22b6c44a895b150139165db8d511c8a39e66aa8eff087639264be8d4c9c8b2edc6a88eff04de351c5db80e71a9a3b0c2b28d51085e11046a78d4b070a3ccc79a4e4394b62a522ddce2b1a9238ec5db8d510f7205c41378d47015a08fc00c819d01a60aa415388251096217442d88570a521d8c6af8d550f16039c6a685651d86121c78f85bb1ac23a842588ea68b7709bc6a3819d01a608fc1538bb70f720aa442d8d5501ce3534761885710961d8c3c5885d1abe14a44128e2b1a9238ec6a88171015a006479f8a2d1e7a35742ba84cf0b7538ae5db8d510f7209bc6a3823f033a034c19682a9054e216c6aa80e71a9a3b0c7158e649c772edc6a887b902e209bc6a380ad047e00640ce80d31a8a0cfc15482a7104a212c42e885b10ae14a43b18d5f1aaa1e2c0738d4d1d8607b474384b109c2128424d8d5d1cca3cf457f8d491ac2161c2dd4bb79aa21ee40b8826f1a8e02b411f8019033a034c6a1834305522edc57288e51c7639147218d610b0e392426784cb1aba352c5958d5b0336065c218808b1bde353a724c26f1a8e1ee40ce80d3047e350c1a182a910ae212c3b1878b10ba357c1538529104a05c405680190b75390e0ce8d47047e0d0c15488e515ca215c42587630f1621746af82a70a52209458b8b1b1aba356c26785bb0b06353c221819b1c86065a722c26f1a8e1ee40698d43068602b400c8d491d9603c4211819702a2353a719ca99152a11b43b9850f1c6538ee0ce80d304de351c11f87b91a860d0c15488e111a62b9442b884b0ec61e2c42e8d5f054e14a44128171015a00646a28e7d01e238ec6a48e491ac2161c2dd84b11c89392600c80ad04de39f43dc8b1b1c9138ee72e81e71d0e0bcc2388e398a26116a5dbc26f1a8e1ee40ce80d3047e350c1a182a910ba357c42b884b0ec60a9c29488251aa205c40568019176e38ec6ad8b031e5e358471c8d2916aa30f473c85870bb212c421e8d4d0aca3b0c753c4cf1d4d39e61378e789e5f09bc6a387b9033a034c11f8d4306860aa442e8d5f1c76356c581885710961d8c3c582a70a5220940b880ad0032226c7978f3f1aba133c7a085bb0aea15fc79e8f1f14122a646ea8a409e831ecc3e888f90e92354a79fcdf314463ce479e820d88e2144c1064f2f84de38ec6ad8e79815a00647658e3c9c771ee41378d47033a034c11f8d4306860aa442e8d5f10ae212c3b1874d1c762bb457f8d611aba226c6f988f89c771ee46a1874d04de351c0ce80d3047e0d0c154885d1abe0a9c294882502e202b400c8f2f1aba)))) (q (q (q (ReplayFast.packedGroup 6 0x357426684b71cae352c22981c9012a15e411e87770f4a1fcc33c88811aae1cdc0cd438b9ac2350c6a38d450676074415984b11aa20674069838b054e20542de8455144a398c0f6c7630fba07b411b45bd88c200640d48b99168e2df45ca8b3f1812350c6a38d45067612c40ce82bd0fba288c11b823d1c9a29640f5808908a603ce00685010152116c07989fd0d5a3a5a1c5cd6108c200640d48b99168e2df46a18d471a8a0cec15984b11aa206741c58761101e213c42888131aaa16f422a8459144a15b456e83d7094a03c411980a90bab01f472d45bd88c200640d48b95167e2cf46a38d4506760acc258819d1d86353406e8e8287170e2c4318569155e391c3b1438b87161d8c15e8777144a3ce21c5c7dd14463ce215ece651d7507466a38d43096235646a8819d1a920ca40e88b0d160a2c2c6ad8d5f1aba218c42888c10ec620046a241d19a86351c6a48329104a12c46ac8d51033a034c1c581d1054e095440a8e911aba38cc6a2820f0996085c1098d4b076616f415e886310ca1d8c6aa81f3144e17543ec861f0d8e05440a58d4f001a00cc1b484231a991b1e06981908bab24ec49f8d5b1aa61c7c4668cb316ae317433186270f620b8c0c842bd9a86351c12a819d09620ca440a8e911aba38cc6a284cb1a960ecc0698d5f057a219c0c881511a9e10c40cd87451ab50af625a882508c205c400c8765035e2e545cc8b3f168e30245be84530af6298429682bd1d6e02bc07845bd86520a9c12a83b304ae205422d8e7d0b7a27f4242836b032217060a5800c8b7b116c1d9886703220ecc0a5800d06d600cc363819a876701fc77341d19a8e0ca441284611aa205c400c819d01a614a40e884cf099a12dc7488d450352352c4288e57172a02546af81e5167e06447618c0902a235342298d4f0af629841d982bc83a3351c14d8ab5065212c46ac8d5101a635740e881fd0996352c2ea875f0ec2203c42885bd0b8224fc3fa45bd9d82144c2de815105e2064402581f88bab0a6c1948d510baa25842b58eda92c3116422a856d0b821ddc3b181f30f3e0bcc17884a3028a052c006836901160eba2e0c4551d3e3ce425385c08bab3b7c6a841d19aba351c14d8ab50652209423084b1003206746a281a9172a2e7459f8b4f167a30246428cf712c21fec4078811109e21446aa8d5f0baa079411982f100fa07422eacd451aba14a419484611aa205c400c819d01a63b0c6a680dd000a00d42ea8aa10f661fc46a98719119a32c46598b5516ae34a462e8a990ee627dc3ad89090c621972550ce4d154215ec2294e519a9e0544178822f03212a86258823d1c9a0224229800d14c20af40a283b101a125864008e330ec6002c3bb87811cb2296448d8a308717351c6a48329096235440ce80d31ac22a841538255102a095c7488d5d1c6639446a2845b099616dc5128d4b1cc61d8c45781f315ba2b8425789610716241a731c77710c6398a748c4b1099e13346a28d4b1cae02540f3823d1ccb1ddc3b14e51833a0ca41538257102a09542588e331a8a132c6a58e7d0ec639944338e511a9a0d9c1fa86c912ee065c0a883d49ccb0ca41538815096209547198d450996352c43289fd118239942424e51944622bc7288ea29cfb0ca43c08861090a24ec732c93f0756066c0c88e5d82a61d3a719c8010ec61ddc11b823d03c6396a550cd611a8e352419484b11aa20a6c71984cf1aba3b7c2db8a2515423ce43bb8e5d0ec6203c4098adc9cbb16dc45781f305e52a86431885115421d8c4578adc9ca316e47284e339a8e0a6c6b08d49065211842588d51003206746a281a9172e2d0c6108e331d86353472e8e57099a079c6a58095047a1ddc7324e5d833a12c41948d61053635147198ec31a9a35744008e5d1ccb1d8c4078813087a108c6ad8d4f137616e456f4e5d833a12c41948d61053635147198ec31a9a11843bb8e4d086a1352719ce5d03ca16dc11b82f30eee22a43b14db995ba2b7c4908d7290031f740f382368bab17546a842bd952a14446938d37184509be0cb819b03a3051472d417180320674069823f015a09bc6a381710f7207441a282a9054e2094425885d10b6215c294855f17b21d8c6af8d551a9a121c74d878b01ce35146a1829f1a923c7c4008db915ca2cbc58f88e5153235746b08197033634a402f8b55175a0af47328e9c857b017c02482bd112208846ab87d102923b8c6a94db99a8e067411f8345055221746af885710961d8c1538bd90ab628b46b08aa91aba2b9c0ce8d47047e0d14154884b10ba0a9c2ad8bd910ae1d8c5548d5d145a358414f8d491d3635146af8529104a2a646938d2916c62d5469a8bad1a1638cc0cb819b00be36e4732c2bb0b2a08846a787d11dc138ce4688f41148d36e60ce8d47047e0d14154884b10ba0a9c2ad8bd910ae1d8c5548d5d1abe1e2c74d8d45090e28b46b08e8f053e35242a7855f10b6065c6dc8d5711223a6456685f7093a3aaa6dcc1551132353c7a08e9104420af45664aa99be6136c74f4a2d9b9228b479e4801847e351c0ce834505520a9c5ec829f1a92215c42587631d36351424384611bee142c4008b2f163e23946ae8d610336065c26880491a96022c0068ae51d3a22440a48d56900312c411f8d47033a0d1415482a717b20a7c6a4885710961d8c74d8d450ab621747528d5d09a2) (ReplayFast.packedGroup 6 0x35145bf8d4b012a352413d8825096235640b8819d01a63a84434885f1d3e1d8c6ad838b1aba17343568d431a9a351404a827b096205c400c819d01a610c46a7886b1b8632bc5b18bcd1af63adc16888811aae1cc46e5486b8f661f2c11c8d530f5a1d0433d81950c3637ba1c5c8250fba3a8c54e8239162a07241c548699a9635646a48ea11a9a351404a827b04da209423084b102e200640ce8d5510d2036c3ae87650eee06b411c8b95172e2cfc5a18b3d174230246428c21000a00d40fd848709aa114c7488bcd16c632bc4bd8d5b0e3e2334464887916f503d63cf87ab047102be6a18d4516fe352c04a8d4904fa09ec13688251ab205c400c819d01a6357c7508d4d10da3a7c6ad80af10d61fec407881301ea15fc24684b71aba21c46e18caf16c62f346bdc2cf059622040928d570e620652438c4611dca3bea07acd591a8609ec6a58d45012a3a7c6ad86ad1a9a09f42308019033a034c6bd887109aa2dec6e18caf19622d8c5aa8bcd1a523b7c0b88019035a2e545cc8b3f168e32145be875b01ea21f405582d09b8736ac46388cd032a22043928d571aa6053c0a4800d0c360da40194b7b8ed21edc77148719a8605c400c80d3183e308459f8b4317422dec5cb80f5035a000c05587550ed2077c1658bcd16c632bc58a88cc815f1ab46a18d4b1a8a02546a4882508c212c40b88019033a034c3ae87650eee06b411c8b95172e2e640e48b3f16862d1c6048c8518422df407a80ab015e21c4243857f03f60b2c0288bcd032a2d8c3828731195e370c464487188a613542bc82cb179a2f3c5b18b55195e30942888b1514c623343db875a90db21c43af886c9d4303bc6aa843d1ab63a7e4988eee96ff3a8474f884d1aaa03bc6a6844316fd3b963b487b51dc73c2c0d64e9f9d421d7c1368e9f10e135ee13d80190aea15e42c3858308a635846a78c0918222b7c59f8b4f130e26ec4e58b79172a32346ad8d5701ea06b43898881016202ac3b48d7b0dd232bc770cd3718f53b7e3b98a989db715d42c385831d4b35846a789c715bd3a867528ea09d6f02ac01f80f51d6b00145bc8eab9a322cf2752c4431e312a762ba85870b0635846a78a231c1229646cf8a9d15b53a8e4398883110235846ab8a2314b22a7456c89bf1b3d3a462bc8e911aeb35d43ad4ea184da21b474fc4351a9a110c74ec97d1ab53a4643e81d9059d3946441858707170e2c46441d19ab2354478b81d0928b356c6af81ed9aba24b46f241d19a8a350c19784b11aa2067406981d11aba13347488d4b0ebe1d8404a823d0fe619dc13741d19a8a350c1978d5101a6074404a819102a2353c2188f2683a335146a1832f01e612c46ac8d51033a034c6a581ed03a225144078811102a21346aa80ef1a9a3a742148e509d3b0cbc11b823d03c60224006814501a20f0c719c4291a9d25160ce84b11a8a0cbc400827b104a118400c87631c661d943bb878110be02a40d6823d14b235545ca805f012e246c59f8d53167a32f438c8005119a32cc5ab8c5d0cca198c2ff8633120e252c48141d19a9635146a1832f01e609b46a880d303a21d7c438894504dd3a6673888cc928b1d142218d5a918315d456f426f84de01f40cd4211923a19420e8cd511a9612cc0ce84b11a8a350c197880101e609b423080190ec638cc3b287770f02002405481ad046e2e545cc81e5167e2d1c6048b7d08a614040e8845a83db35446a584b3033a12c46a28d43065e2004079826d08c2356400c87b30ed208dc11e81ad03c607940448097172a2e640068d53167e2d1c05487b5181232145be84530eb614043fd845b0ec61e0452c891b03a2217c6aa80ef1a9a16ec4a241d18032067443686ad01ea0f5c2b8836d090903ce6ac8d5103a203cc2678d5d0422133c6ae84cb1a9607b44608d5b1d0710f473ecd4d1ccb24d44ba89069cc70f146a741ed9ab220941008217096a133c6ae84cb1a96084c1878d4708c200640f6884f155e355272dc30f195e32c45b18b55179a34a454c8773035e2e5459f8c09190a114c3ad857910fa0b3a72cc36707ea391e4af8906955f24ec49a893f1ab6354c483871f129623346598cb516ae2d6462e8ce71e36198c4e887710bfe244c0d78903172a346465e41ed9ab207b4513886695431c947934a27926a19e4483897792ee35324b0c3ab07e921964668caf19662d8c5ab8bcd18ba0b2c020865e8d8f1bec6ab467992763ad22dec30f1106161c463838b9b160b3a0f6c30f1a8e2094230817100321d944308863035e35546af8b95173224ec5828b3f168e356c6048b7d0e3e114c4668579195e10f45b180f1179a07ae05582ca81e707441598d471ab235440f58b051616357c6ae885101e507ae230801903522e645a38b7d172a2cfc6048b3d1a86351c6a2833b1ab235440e8830f056620942588171033a034c2de838b1106161c0798761109e214440a8d551abe0a9c29481eb08aa1164243856d08a60f5c53080f1015602bc1688511179e34ac61241eb856605c400c819d1d763b0c3d98d4d118e0374657800516c62f34168803f059d03ce6a18d471a8a0cec258819d01e607b422a87771cc612b411b40f388c200640d48b99168e2df45ca8b3f1812350c6a38d45067612c40ce82bd0fba08dc11e8e4d03d61ebc044845301e629622dec33b1ab2354418788250962)) (q (ReplayFast.packedGroup 6 0x5c400c819d01a608cc0e4884d1ada09fc3c68caf16c62f346bd8d45033a12c404a823d04661e94230897f18122cfc5ca819b035a1d043b287f29aef034c5cb84311a9d2e5e04a81aa8e97350c6a28d590886352c04a8b0d139e11842588171003206740698d771a920c3c6c58d5d096e1d2c19d8d4704fe036c3c68caf19662d8c5ab8bcd18ba34342e6843110be353c43e8881110621e454e8ee31aae2dec0ca87730ee21cdc51e8d531ad62e5c48a8b3f19f635923a5cd59033a12c46a289cf1aee352418786ad012a2c3423081710032034c11981c91ada09fc3c68caf16c61d2c0c88bcd1a9e04942c182ca9adb06746b64d8b9d06352a6c4cadb1ac135de356809501a60cbc11e826f032219dc72e4d75969a32b46624d6d9a8e0ac42b5843d1a99335662e866483db00dc6a88d5b03da36546a541ed899a07b2617cf011ac121ae2c385831b1119ce5e9866799d231fa07cc1e5146100de6a28d43015e35646a8819d01a6357c01b80f904f71c1438f87130e4a35546ab8d53012e12c413d8d5d099a352c49b89070d36256436786730cce08f46bb86fc84f7025c3f88de3047a1a6c4ac86cf1aee199c37e40f99ab203e413f827b160a35146a1846102e2006406984430b9a10f42188d4b1a9e02540d58d49153a06543c68caf16c62f344358b7e974327dc5ce8cad19ed2dfe6a181710032034c6aa8d7b0e623adc6ab888105a121ae00c8461160a09ec13f878d196a2d646738cb116aa34a46578b63179a09f40b880db15322a544e88773129a06b45ca8b9d167e2d3c59e8ba11812321466a8cf7000a35d424684b705960b3c4fb813b110621aa3c6c8c9119a1e3443c87691dc52a7609281551aae22044648d8b05a11d2e11e819b032219dc0aa874e83570cbc0d4c151032103e65828d451a8611842588171003206740698d4703520cec5cc82a905622d1c28b85290ef22df46a4830f088638f421e8b151a9602a46a680f9012a09ac761883904661fec24381ab0392396a01bcd5f1aa2356c5bf8037153a354c38c8c2e84df0cbc13740379ab62c1401b8d491ab61d2c617cd551d3e352c21a8e488e97006413d827f1ab62a746a98b97167e05c406d80ef0e952e5e2308b6d172a06b43b48771119a32cc5ab8c5d1ada19923a5cd5b153a354c59e80050e961da43b888cd19662d5c62e8665007a19723a5cc8518122e842e68d5b08c206b45cb8b4318021d2c4668caf16c62f346ba848d096630bc1654d759d22114a3a5cc8518122e8454e8d5308c21ed477287cb10f23574464893b195e352c5b184b3179a35d422940379a8a350c069832f04de1d2c3a2873d1aa635546ab80db04fe09ec5828d4308c2006401b8b3f16da2e540d687690ee223346598b5718ba360c6b6c65d073600f403c403781b609fc13d8b0500322cf4002862d006e1da43b88e36806f036c00c8b3d000a18b46428c0904fa09fc13d8b0508c235b44648caf196232cc5b18b5516ae31ec6948c5d1c9a360c32e80370d621b92726c461160a35140ce87b31dca393454a8a6308a538de466865d196638466878c5c96ff35446af8b051a8a350c23084b1003206740698d4703520cec5ca8b9905520ac459f8b470a2e2cf46048b7d0ef23524187897f1c2202a45bf826b0baa2f343b0881b104208f4119819b03222d8c3d9805103f612946578ecd0e0a232a708cd431a8e0cec6a88019033a0014078803507ae10d42b68d4b08aa025411e82330f4a07ea5bfc171033a02a405585d50596072411947798a2e0cec12a82590baa08f411981e303ce0794006876308b61de423c8032953b24f449c8d4b099a35724bfc4890af2114a2a5c41d08360e141e0845a815f3544057854b12fd289e0028eab189125fe6a880af144e2a7477f8b7f01c603944bf4d899b12353a5bfcf231a8d288e5118d60953b2a740718b7f1a99370e43f8ace9b07199433187710c5a16d25bfc26d1dfe25f44364a9d9ab2357c4128d47153a21844278763088e1e2c230801903522e5459f8c851812356c49d8d5d096e114c2968d5b160a0c8c49e8d530e4e1f2c4668cb119662d545ab8d2918ba2a54531875b0ee205d43324a9d9dfe118400c81a9172a2cfc59e8d5501ae00146ac8cbd1abe2c141918825127635743908931127a241c6a9894b0f96018c4668cb316ae317433186650c6617fc4814a27815e39a46a8497f9aaa21c64bf8d4c90d723f44d548699d2630ea400cd551d3a35322dace37035903ce1938800815f354407980af099e132c6ae8d4b0b6a09b4513886c8b6b16d4426c9351b0516d66aa84d581de39f21c5c45316a6304a0e8ca271aa102be0798d591aa207445bf8d4b015e2c345858ddd1ab502be6a18b7f1a922094057838b0ec21fec4078811102621346aa8edb1a9603bc6a680db1a8a02546a4827b08c235640b8801912f6356c38f84d5146612dc5bd88cd086232bc6a78b63179a217c44188811ac2355c0aa89cb15b22b7c38185b5124e28ba42fc2cf05a200fc0028b3d16822cfc5a18b95174606b43aa81de89ab352c6a48d4508c212c40ce8d5d10e223346578b63179a10c46a7885f09aa220c4408d611aae272c5258ad889ab0b3c168848d007e13540028eab183d217e6a4823903920b3c2de82cb110235840928d571c22272c512870300b207ea1c5c0af1a86) (ReplayFast.packedGroup 6 0x35844dd8ae093ff1d7c3b088970ff21d1c47b48df867217d42fb84711be638dc3ea889708b6145c6ee48cf8f0235246a883391ab6233c46f89ff1c4e38a471b87d5173a35342128d4f0b4e377617982f500a207e25cec54d0ab2116a4ffc8cf1a920ce45ce8d5c8f03356c6a48d510672377447a8e4d1aba27fc2d1859d0b56116c2738e2908fa1e04734c7610eba2f642ae886e93ff356c6a48d510672377447a8e4d1aba27fc6af8e290aba154471b845a9ccb19fc3418e5d9bfa1afa4ffcd491bba0ce447a8e4d1aba2a144ff875d0ec221bc72e8bd91c5139763b08455155127fe6a4833911ea39346ae8e5d13fe1d8c40a82f305ea014471b81f89cbb0ce47148e370bee139c22d85190a2e2b7470a82f305ea01443a54e5b9c2e29c451489069c9b0ce45cece491a9639345ce85f49c9b28cc72685a30b3a16ac22d8d610aba2b9c6af4e4d8bee11c427d8459093e0bcc17b8815053603141344e49946638ec71e8d5f15ce35842d585f71b3a135c28b851915be2b744d98edd145d37766a48339113a228c44b876313fe357c6ee8d4b1c7b38ec2ae855108b636747394e3b8bf217d42ce8d9c9bbb357c4bd8b469b2b330c48149ff9ac235245738d5d1bba352c7148e3713fe139c6ca845a9c6f168c7354e2b9982240a4ffc78113fe38da6eec4f10bee1e042d1859d13fe116a6cac54d168f10dc6a642959142355a07cc0f9067213bc2fc85f70b4616742d5845b1ac215746af8ae71bb903e619c8b471abe03e43b088971b2a23d43f78d5d15ce35842d5829510422b7c56e89b3145e13642fb42958fde35745738d610b56225c3b08339052a08c42fb4d95912e1d845a38d5f0672204c40a829503ca38ac2798d951c6f116c2ce85f69c5735745738d610b5636e26cac4e51a960ce46a185f7173b169c2158d4e853f18a4375429586720bcc2d1859d0b56116c6b084e515ce35743f7823709061e0207ccb471abe0ce45ce80f90ec61f5c0f388f510de304c6ca81b3052a0a7c22d4d959d363a1c6c5c4e508b5304e2ce825705e503e65a38d5f173a0ce43f188f501f2139426c84f308b635742ce8ae71ac217d428b85191b720bca07cc0f91aba2b9c6098d6081f31d7407c8c138b5617da5cec339113a228c3b18d610fc62b9c6ae84f30f021e1c11b82eb0bed1e0652c892d1ce628c207cc7830f0208dc52c892d01f12d1e19c8b4706722dfc2fc855d1ce6116a5ccc237004a06d40dd80a1001601245bc4b7f8aa216742f94b7984d2116c2d182ee968f139426c845b0aa216742fa4b3f832e066c0a283b29543220c2c382d081230214048800c92ff2d3c5ce44d598261d6c5a98c8e83db10ec7154019803207b426a493f9696219660784528edb00140a18b411a3a2e0a26ace791aa108ce6808b98841f38445c641ed9aa238ec00c41eb95c235820e8ce651a9503ce54e8452815f0c9c0f64037864e03cc15482b104b23b0c3b181e50fd208da00ccd591aa200dc26784cb1aba352c00c893b0466356a00cc1d11aa200dc7928d5b0032355421e8870803335446ac8d43006e07440578f251ab62c342658d4b099e357410982170402083c0fe80d309aa35244bf8d57087a00641368351032210c40aa8d4e8033350c58684610032034c2188d4f02aa065439b8d530eda32bc5b18bcd0b9a05c40f588648edb2334465876d104e21f478581ae90cb05c400c80f116f22df459f8b47167a2e640d780050eda1dc443244d589aa1ab4069893f1b1517060a285c0927f0ca40cd893f0e9d135606984d515412d464e18d4e9543054c6a38329032125fe44082170402083c2308171003225fc46580ab19762586166884d96be2f5a2dec00516a62d42057cd51006e132c6a584cf1aba350c6ac80991aa62a846a880370996352c0e884cf1aba02bc4268d54883718b433140af9aa235640578d43006e07447928d5b161a132c6a583b30152085c100820f08c205c400c80d31b2a35244bf8d570292258413f80ef0b7a35346b084311a9e272c1e1841908360e7c5bf8e0292ff22044658caf16c62f3416782cd12fe04ec54e49619a8e350c1d9819d01a610f46a6856b055e032c4b049c5938a35826d3cb4318a536562658d4b0766133c6ae819d01a635b46c5c4d51a8d16ce2d9845a9af7114c4818c0f19b3336c6614b7f8ace0fd2119c7251df507461198d51006e132c6a584cf03a23572557cb5918bd07460e88d5484672dfc6ad8d591aa2357c01b84cb1a96084c10b84b5099e083c2308b050e3e20e44668cb516b2339c6598b5718ba32c45aa8d2918e2357400c8935127e2abc78d89d11aa6241c13e81a301b617fc218866312962a6454a823313ee244c6bd8cf5135609ee5a58cd8846708cc13d84529af7298452f8a5d08a630246068b3f168e33bc63389f70d2e242435a4d778b7222c417b4d6d865207b25bfcd511e4a00da54ec0051b4e303a3c6c41b1a9d1d2e25681f884f71994331862d0c522a545318dfc846730246078b3f169633bc5a480050c5a197c2ff89f7153107b612a82a8806f350c0578d591aa206740698d45006e07b413d8d431a8a35642218d4b012a11843a58d771a9208cc19d8d4704fe173400c830f161a1e346578b63179a350c0b880d3087a10c45bf8d4f153a0652119cd59096235146aa8d771a920c3c04a8b0d08c2))) (q (q (ReplayFast.packedGroup 6 0x352c7198d571aa61c1c01b8d471e4635146a883131a961d7c14880a70e9a23ec6f98d5d09a21ecc47b887302da1d943ae805f1e4a352445e89bb1c6a357c4b8853d108a2bfc4a3890f123e246c793812515b615d42ec8bb7187a27941924adb882e2b6c1e08a80976f35442ec8ea7187630f461f8e2716c62d545ab8bcd18e22ebc16886bb176e088a793ce4d032d3c967918291014e1d340a881970046028c02689d31c993c8e14887e313be23ea78dc2e905d6107278cc75f0eba2e6445e8f179e0213642728b9d1b9217d2780c5f90bee15646e44ab39566357a5ccc0a10fc61d7c77282ed05d616745bc84e517313b962fa8ae109b22e726e2c4d51be110660248166852310641484d958c521e4c33144199b2a355c17d8d4b006e351c02f834d0e9a0cdc1a481831aa235246a284cb083200a4012808d12fa354c6aa8dc512f6357c29e8ee49b8b132c17d897112f63c0c6af89071aba14f4487891b123e2bfc6e285d9085215d4761c41d1a9d37163e888450e0e0bec3b28c3d187e2d545ab8c711a522ebc62e8a95153208843328a5b13c627940e781cb1b8910666a583491a8a0d346a884cb066e060c3a68d9505f600dc6a3805f12fa25c44bd8d551abe241c29e8ec31dca247c20c8e329dff2cf40024ee59a92355c3b2875f0eba261c4358e4f1ac222f44488aed11e217646f98d81187e35746a98b5710d21c1c62e85ff1dbd3b0e1a68d5112e2241c6a58ec3136e38ca761c2fb1b2a355c1a4834d1aa20cdc6a48971120e243c01b8d4712fa35544bd8d5f108a14f46a58d450996060c3b2875f00be3c0c48d891f125e18846ae8d5301461f4457f8707006a38cc20e83c10aea2a042ec8c3d187e2d545ab8c711a522ebc62e8a951532088c110866513c627940ce81cf1b8b389c3c486bb11b2036c56c8dfd14be35826cac75f0e720a441a48183135e280e4be8971120e24bc48e86fd0d522756004800b01450a46148834b1aa22ab46a140a18012002c05049639362353a2d9cd4f0b5b16b42d9493d89c213b422d467596be2e4a1e2c4190dfa0f1435446698126021c00644f78832353a01bc715006d0b8e5988b2b1aa2133c6ae409d8df61c044b186a8806f02740528037036a0a462dd80a6806f02740528291006e1e2433a8037013a02941488789005225f431042918ebe36043f180a6814b043427b409d813a00dc3af8049001a00a401180250f1236043f18291065a0aa415882e105c63b0c2af8d51014a022c0a88e331a9502960248d43014a277c47b8dc5070a27541f48416852300dc04e8049001a00a401287890ebe36040118291068623640b3816511da26f43af875d12fa08444b88d6885230aa4158855304d502763af875d00120404148809d06861d3427b82a90b8205243be88fb11e62c6c45e409d82020a44334809c92770b4c16881cb1b6d24e66808b448ef7279454c4669867e06d4154409d8016002404e809e852325f408080c509ee002c004875f0ef636041488669013b24f404e46698e8e1d7c6c080cd018a00dc19f81b511f61e2433489d50df91dee0058009006e027c3f181b50c421e2227bc74d1dc90a4612a800b001200dc3af875d12722c6c45e82910f1213dc3bd88f28523002c00481b5052224ec47949398016002401b89390f1206d414888fb12771d1c3a6809e9273002c00484f711f61dee1a1833f0cea027a27bc0090e8e188201bc75f0ef61e1c27b8939067e0aa41588ec30aa636543a3874d1406138411b803703d209ac004893b01413a864cd89a11205365627b878712720cfc158877b11f62cac5014b4b9696365249cc77b1d422cac77f88fb068624ec49c80a69dff1d1c3a6893b014f029c00380a49d4313dc3c3875f14063a8277dc1e10eb62e8c774cd1d190d3b9e71386e91d36266c66c4d75920635d40024ee58686065a750c2af1dca032c1fa84811d4121a657985d910d23b32772c2af05620cb413584571d413b7e3e8866489ef13dc011810d0e2a029c2ddc92f0b75280e23e856b14052fa65a7865f169a18040024b5396a62fa276dc45303c2302c68e8ba29d9b2b345678a5d14be3ade5068a0b19b13a8e38e817b17122d8c63d86eb0dd218ac748c6291c4d29261e0841489ef008c080800d021a350c3c3877b01060cfc6a58e8709ee157c2208d5089ef11dc27b8b2b1d2113de3bd833f11ea23ec39c8787055611dc75184770ebe1d7422c851d0a4a095c2fa88bd09ee29244eb8ada9d5717d46a84ea388b61384750c97b14053a7e3318e9d955e344274dca5f105a20321c1c38308a62f9468e8c0a9d232c945014e87846e08f40258e838046003273ec083011e0032735c2371a8939361f584189c930ccc45088f29c4f19fc3408cd98eb6240c66c8c8a8d5f17ec3578789168f278c54c4ae1867217da4ffc8a315bd237e4398891119f2b7c6b047818e9a0cdc47c43b79682302c00283b708a503e66a48d5b1a86354419c80f90f02233c46f8d4f13fe38a471b8b9d084a35324ffcd5b1a92354446f8d4f1aba35246a883391ab62b8472489fe95c3357419c88a31ac22b9c6af8e3d13ff10ac6a548df8672169c2fa88df1aba27fc57088a31ac22b9c6af8e3d0ac22d1c6a54ddd96aa31c435d4ae19aba169c2fa85f708e2392427d8459093e128417982f7018a09a42b18d5f15ce) (ReplayFast.packedGroup 6 0x35441a688f910e635146a987d110ae351c4298d550b52065c45081551a92353c2ca8ada9baf136c5ce4bb7875a0cde38a80a11a8600dc3ae8e170eee1d7c1718337069a3c042fc85f711f235845ce85590aea21cc2d084a70b46353c7448d49117a35744d78ada96ab090c12080f295b702546a285bb1aa61f446a584d1006e215c6a3875d1c2e357c41287650ebe017c5018971024a012448380a3121e003c68449b1839e2f5219bc2e31a9602546a280a10b76354c01b88571a8e214c3ae8e171abe20943af805f1aa214f426583371eaa357457f87d11c9e25c4483891d155a355c4d889e51bae1dea556c89f1ad126c63ae8e171abe214c6aa88571a8e35447aa8d5d1c9e25c4483891b123e243c3e88aff099614f46a188250eca1d7c38384291a9e2b6c2ba85b90b5e35245408ad910e623545db81251e4d0cde6a88d611eae02363ae80371c2e357c5768d4b012a351426588571a8e14f417180a11a8616ec6a988531aaa1ddc412876500be1f440468aad1a921e0419b88a1032e355c011870701463d0c0268d4f13623c9a556caed0b0e176461e8c3f16aa2d5c6948baf1a1a1dec7a68a4514160fd23c1cc8b0eb50b8e04a8d450142350c2dd8d53006e215c6a388531aaa1d7470b8d5f104a1d943af805f15ca2cc45958b1b11a623a41718d511aba358429e87d1011a065c069802301fa028c025804f013a355c3838f431a9e38b42ec8c3d187e2d545ab8bc3175e31741458221047e365470c82f0811b35146a987d11a8e14f46aa805f024a3d240468d490b0e176461f8b571a1a29145058782811b054c6ab870701191e0e2c38ea70bb230f45aa8d290ef60fd66308a94812b02846a180370eee02542ea80890692352c07e8f4f032e37bc0a48d4f0f062cc41fa47839a961d7c3ae88f9117a3c5c1fac4291aa108de1fa816588e60dba050c5bb1aa600dc42b8d4710a635543c187770ebe017c0b680e50e3a2ab45988f53069623e478c8d61046e228438a8d4b014210ac6a789bd02ca2d544b88b8b1e061aa44a3817b123a049437e4f5382da3d4a178c2f11a912ab65568d509eb30bcc6a44f579aba3d564b88f029ea71c540534f5196620ce447c4e2f95ce3b320b2c5bb02da1c5405381fd014235243688c71006e214c6aa8d530e3a215c6a380e50eba385c6af88250eca1d7c4b886bb0d7e3c0c35489470c02357448e86fd00923d240068165004e38bc29483f5081617d2717cae71a522f0c147828b15322a54122824113d2297434b81ad1c5e319278cc03711aa234c42b816d0b76227c38a8f19014d3b965aa823f17860a2a11bc75f0eba0d2c47c88bd1dca167417585a308b6139411b4ef99df235127a7c337028a065a7a6c1cf0f7e08827a5c26f1a9138660e58c3f16ae317461e8b5517860a3c1458f2f1c31023602f85c102a209bc0468d4f1a8a354c3e88f429e93008c05e817d02390f16026804f07893d1e418824505153d1618983171a8a02546a14f43934e16142ec8c3f16ae31743a385d9187a2d546948a9515322794434888b18c100de4ee8036813f002404f4f3f81d6036c0024f3d98ea33a46974c6194ba297c66c4b5b96b63182764c4531d92094a79cc2fb06260bf46a88d491d4739cc75140f995fe03e2791c58515993a8e5ce8e3a9ce7135c7394b4f85fe0c5c1888d491aa2351471d8ee51687168c5ce4403825e05ec5c48b8b16c62d545b08bcd18e21aec35f86830d0217fc30089031c4e32fc662888d0c522d0c5a78ea317ca2d3400281d9008e0b4c248840306f923064608d608e8f18ac33142918bfe1afa01bc715006d027e005809e806f1d7c14880371b021d1c47d4e3395ce354c3838873014e351402f8125032e034c01183f31e4a38cc0518b63009634d47918ecd05ca16147554f2395ce1c1c092819705de034c7928e330aea3a4c7664e338e0e316463786630daa1aea01bcf23014e1d3414888fb12fa35546a5875f1be635746a284d10f6623dc43980371a8e1d9402f8e331142227c6a48d6105fa26bc5018125009205544bd80a31a9e357c4a3800f0b2a21144878d09927e0b4c16881cf048a09045eac75b1916336c0e58b49000924fe573859505fa2f345ea8b6316b62eac6848d271a7e088c1108a47148a06840e689e51d9a267455b8903152a330c299893e876f16545a08c0b076e0014229824114c214cc2884e339e46029c3a6829111f625f46aa8d530ebe37cc6ae8d450f6623dc01b8d470eca017c6ab8e330b52008c0be80a3006a013472689469e3b1bac78e86629bbb1c1c31586291c6a389c6ee8c7c9c9b034c3838873121e2464726897b07e6353c6af85f5108a15d47928f371a92228c6b089a715ce3b3469a8d3d16c62d6462c8c6f18fe198c35d86d51c693cde38382fd027e3cb433186650c52389c35d8c6f16c62f341688f2f848a09046fe4f2d98b2316c5b18b55179a31c416986bb039e389a792c5ff1dbe1afc748cdcd18b516a66a98d4b1aba351426880a70e9a1d943af875d00be065c02480a30012251c482890f123e246448d897b1abe21147488151117a16a456d4e91824a355c38388731a9e05ac45182ed1ac217d44d38ae70a523a442ff89e51dbe2a647428c5a9d232b9c71a8c7b18fe2d8c5ac8d091a4e34f45228a9515763b3271ac7070dd23a443754e339aa2)) (q (ReplayFast.packedGroup 6 0x1aaa34fc69f1aa91a8e3518d568d8b1b146aa469d9aaa1a746ab46c18d8235520fbc1fd056607da090c3d704da1ab4090411b84da0f5c0b6811a82cf1b440b682b302cd05a61fb86d102da05a20c8c1911a850bd617a8d4885f30be46a442f785ee35220c9c1931a8506660cc8d428dff1bfc6ab46258d5a18920e3c26d038d07160fe81c4838709b40fe81c28c47195431147d99aa61f646ae47d59ab21f546ae41f183e235220f9c1f31a91079e6a481e71a8921c66aa88711abd0fa61f48d4c8abf35446a6855f1a8d15966a385651a9915ae6a38d4d0ad6357a2b0cd5f1aa215846a641139a9a044c6a3410d821a351a088cd551a8604446a643e787ce353208bcd4d022e3552084cd430212353245ec6d1156a0acc45e416b87ee1b44159816a9c3f356455a82b31c3e350a0cbc1971a8506560ca8d428337066c6a14e299aba35247148d508d931b246aa41159aaa04546a347319aaa350c3988d568e5f35546ac872f1aad04166aa81051a9903fe6aa80ff1a85042e6aa810b1a851d066a98d430e8235523a1cd551ab21d0c6a14dbb9b76356a3a2cd5b1a861d146aa4df39aba37cc6ac46cd8d9a3552361c6c31aa91b2e3658d5490ab356442a8d5e90c7357c4318d4690bb351c6af885d1ab1385e6af8e171ab1211e6aa88471ab121866aa88611a8d214e6aa88531ab1234e4698d58954f2a9c6af48e591ca356242ccd551ab221646af48519abe21446a3484f9aaa213c6a3485b9aaa351c42d8d5890cf2a1445f86ad10cd21b6542826d117e1ab443648e991d23562455cd611156355a44ccd571132356244dcd6111363562457cd61115e352244acd61112a3562468c8d11ab1235646a8d5891b323646ac48b5917e0acc36888b48beb1b4445f8ab5056617d259bc8bf0da23bd245bc8bf156a0acc45b48a79a92229c6ab48ad9a9222b46ab48b19aae35844588d48915335844548d4885b70b6c6a442d985b23522174c2e91a91228e6ac8d611146352214acd59052a352244ecd49113a356244bcd49112e356247dc8fb1ab123ce4798d5891e323c46ac48f991f23562437ca8504da1ab4437456d8b8a2a141eb856c966b2a1451985c5156a273c59a4b2f950a2ad42e288bf14662cda19ccd511a920ce46ac4b199aba358458c8d50938735446ae8b2f1ab10d366a18d59069a354246ec6fd11ba1c0a459c9c31392241a177c2f705de206c459410d9a8604346a64f6995322a544f48f6794c2114a7b2c7cf099e0c844668f63948a3d866598adf9a1e343256ccadf094e2b627aec30d1eb93d7e17d832b068a35246ac8f5d9106232a56ecadd15be28847adc959120d1f8e3f187d70ec51fb63f68d449eab23e447d88991c2d163e2a8855d08b628942c74f5390322a0a20ec415083a25947a44f4f89ce136c22d4f49923227327a2ca0d141618ec3ad8ee99dd2314a7a1ca5f105a19fc442880c9e7313a40d9823c9e33279c4f28eb69d4f2c9470b88f69d17279c0d187c917f93a2614482191d072f0c6958bac97fb088c7658a4696bf2d7c5fe4e4d825e224416946fb8d361bea719c63f0df508d611a8d44972332e45c84e1985160a2406f80d5034203ca6d7cb99147e28f426487c909a9362e54a8a99176f298452f8b9993ce27a426a4b79817a3a0a5b1c8531b5d2d6648c891b15c52d5e39f88f711f2211c6c04b4392fa015c1774adb8336042c2e08198955b0a2c14385430346135626a845294931f3c465497d85de0bd43d581f892f725ec4be8d5f1aaa25c641c8aeb119122ee1e0859b082d1ee66578cb316c62d5c5e68baf059a1ee410d4385870a11542a5841711730124063800c914301cc6a98781926e241a2fac8b90ec222ea2d6c905071a105c20e80c707a516a626c8d8a84df09bc6a444ff8e421c647458d4289fb0bbc6a443378046047218bc36709090bce6978b5918ea1afa01bc9df006d0b8e27c85ad093e0bca04aca491a9d02367808d9d0a9a167c2fa4037806e215c6a3808d05f602547a28d5116623a8c79c82e31a89025604682fb0b7600dc42b8d470eee0254171826f1a860c5c6a88b3117323d42137c5d501fa09ba171c08d05f600dc42b8d470eee1d7c3ae8d4905fe0c046a18d510baa2cc407e88f91e2e065c0a488bc812b023417d803710ae351c6a2831305fa35446a48b31014e02546eb8e28814f17e45a185f6812b16ec04682fb014e02540cb80230146012c0698d5d006e215c6a38d4505fa35243bb83131aa22cc43c088a31ac222846ab89d510a635543ae8e171abe20943b2875f05c615642fa85a71a9e269c6a28d530fa21c1c439805f1c663c946ee8f1c85c713ec22c8b78812b35142dd8d531aba1f4401b88531aaa029c3bb88571a8e02341898d5116620bf46a4878111420bec7a485a8811b025419b8bb71eaa0234050c4ff08aa13f2046c75f006e214c5db82e315b625c40468907123a2ab46ab891f012a35142dd8d531eaa35743e880a11a86215c6a38d550eee1d9402f834d11f216a4011817d1c9a00d40514adb9c9e0232501cb5f176902366b085bb012a2edc1718d450142350c6a9803710ae351c4298d550eee1d943af805f13a625c478189071aba247c3e8808d1aa20d3447c8adb004605f40518a03006a39346ab4adb976e0b8c01b87770142350c2dd809513a625c47818d5d011a) (ReplayFast.packedGroup 6 0xf8c6a642a18542351a1f6c3ed1a990fce1f98d4c852f0a5c6a343f187e23532080cd4d0202351a07ecd4d01fa350a14cc2991a8d0a7614e8d46820f351c0838d4281f7351c07d8d42820735540818d469093357c4248d589bc3356c6f08d5e8cd719ac6a947379aa6350c39b8d568e6735646ab87331aa51bb63768d568e5b35546a9872d1aad1cfe6aa8d590e7e354a3a4cd591aa61d246a14dab9b56350a39acd5b1aa61cd46ab47399ab6356439c8d568e9b356c6ac874d1a851cee6ac8d570e76350a731cd5b1db2350a39ecd5b1a861cf46ab432b9aa235241958d46866b35246a183351aa10cc66a88d4906623512199cd491a8a0ccc6ac432f9a92350c1978d44865b35246a3832d1ab10ca66a38d490652350a193cd471a920c9c6a248e391c635621a2cd471aa20d146ac433d9a8e351419e8d508683351c6a183411aa10d1e6a18d45068e35421a5cd451aa20d2c6ac4d7f9ab235fc6a448ed91da35620c4c1891a8505fe0bf8d42867f351c6a2833f1ab10cee6a38d450676350a1a4cd591a8a0d246a143439ab2351c1a18d42830f061c6a1418d831a350a473c8e71ab1063e0c78d4291af235c6ac4a4f949e357252aca551ab92a6e54d8d5e93bb27746ad45df8bbe354246dc8db1ab123ae4758d5893c327846ad49db93b6356a552caa51abd23864708d588bd317a46a84a5794ae3572568cad11ac127664ec8d5a962f35746ac8b171ac12c866ae8d5f16423562551caa31abd2c466b08d591622357a596cd5d1ab62cb46a84b2b9ab635745958d58961f35846ae8b0f1abd2c8e6ae8d5f16463542589cd511ac22c4c6af4b279ab6357c5938d50963b356c6b08b1d1aa12c6e6ad8d6116363562592cd5b1ab22c946af48ef91de3562594cd511abe2ca46ac45ed8bda35422f5c5eb1aa12cc66a88d591662356a58fcd511ab22c7c6b04a0594662812500ca85146628023fcca330caa07f43fc4b3b94662a144e785c5117e2cea4a0c6551466273c4a0437187ae0dc2091c3d704da05b43568122823b09b4356816d023937be6a78def1a85047e13683d70d5a05b408f434f84da22fc0fe82b302da0d3a6fccdf91a9d273636889cf156a2732518cab51461194632a86508c9b1954368864c8ca71b44329464f8da219543274de59ab637946af49c79ac2271c6a7498587ae2a144e786ad1309260654289cf0d5a26024c1ca8507ae1ab44c14a07950a281a310c6ad0caa188237ec6fd1aad38366af8d611c1a356220bc4171a9d0ac61588d469bc735746f18d529ad31ab46b48d5695032a1454040c98da203226b3cd431ace355a541cab515052b8e5718d609c2b35746b08e151ab1384e6b08d4f1aae384c6ac426984da09a22b7ca8504da17142b7426784da0acc1334265856609b41324351917e09b40fe85c505660d42702cd5f1ac238146a74e099a9e357c7048d60855f0abc6a342ab8556351a153c2a71a8d0aa61548d46855b0ab46a343cf879e353a1e9c3d707a50f261e48d4c881f398c6a6440d881e353a1fbc40d1a9d0f2e1e58d4c878735341e18d4e879b0f346a743d187a2353a1e3c3c71a990f561fb83d48827104c6a743a5874a352a204c4091a9d101e2038d4e874f0e9c6a5439f873e352a1d1c3a31a950e1e6a783871a950e461ca8390871f0e3c6a7439387ee0e4a1c6c38d1a9d170e1fb82b3156a170a517ca33145d07ee15981fa83f307f40fc41f583fa0acc0fa457384da2a141eb85729c0735847018d4e89f328cc0fe85c509f113ee519839503fa13ea2aacd5f0aaa35322a6cd4d0a9a35421e0cd4f078235322a8cd5f0aa2354253eca7d1ac129de53b8d5e84bf097c6a3426384c635222d2cd510b4a3582172c2e51a9116be6b085af1a9d16fe2e28ab5056616fa2edc5db1aa1102e2058d4e8b3f35442cf8d60882310446a7459b9a9e166c6a845a19aa216846a742eb85d63522173c2e71a910b861708d4885db0bb46a445e58bca35422f1c5e31aa117862f08d508bbb17746a845b99ac235242dc8d4e8b6335842d88d488b5735446a485ab1ac1374e6a88dd31ac1169e6a88d490b4e353a2d1cd510b4635222cecd510b3a35226fdcd5d1ac237ec6ac46f98df2355a380c7011aad1c0e3818d569c4b35646b08d431a9e38946ab4dbd9b7a356a30ccd550c32354a30fc6550d5a187a30ec61d1aa5186e6aa861b1aa52cce5428a33117e2ad44e78b32967328cc4e788bf156a171459c4ded9a8637b46a74e1d9a8638746a74ddf9ab6377c6a54a5994b2357211ec23d1a8908e611c8d44847708ec6a24e1b9a8a356470d8d428bdf17bc6a845f78bee35422fcc5f91aa117ce2f98d508be317c46a840a383fa19541ca80a28e9f22fc36886ad139e19543a74751917e05b436889cf0caa1d424a4c395146619544e789488ea722fc4e786550d5a05b43a940879aa6021c6a540999aa6350c04c8d4a82fb05f46a1418b8316350a0c2c1851a8508be1178d44812f354c6a180971a8939d673a8d428113350c0448d448127354c0498d4a811f352c0478d448307060c6a14ef59df2354a045cd4b0116350a03fcd4300fe352a1b7c39506dd0db61ca83d706d9251e5198655072a251a050c3950b8a28cc0fe80a092870e5451989cf12851a963528d568d4f1b4435686a68d531ab4354441f8da2107c6a746ab8da2))))) (q (q (q (ReplayFast.packedGroup 6 0x2d8c6ac49d59abe356472d8d6088330e5432a81fd13a90ace0b682b30da210625abcd551ab22d5c6a947799a8a35246a187791a8d2aa66a68e591a950af66a282b305792a166ae8d591aa22a145544a2d9ac22a146a88a2d1ab1152e6a68d4f0a96352a781cd5b1e063572435c86b1ab535de6ab8d611a9e35dc6a443b39a860ecc6a545d59a8617546a240f581ea35120e8cd5d1a9a07446af40af9a8e35140578d489adb35246a38d6d1a852cfe6a18d4b167e352200cc8bf0b8a00626dccd61146635146dc8d488423195410846799a9619e46ae4f359a8a3d2c6a1474b83fa1d2a6e5cd571a86372c6a74b979a8a353c6a58d43172e35220d4cd4f1a8606a46a441ab9a8a350c6a781ab1a9117066a185c11a913aee6a282b31d753c3e6ad8d611e1e355a777cd5b1dde3552794cf291a853cae6ae8d531a9a3cac6af4e619a9235147308d509e67356c6a68d4f1e66352a71fcd511ac238fc6ae42b5917e0ad26e4cd511b9235825eccd4717b23542754cd61150a3aa46ac4edd9dba352278acd431e82356238acd4b1a9a1c546ad4f099e123512776ceed1ab539167228d46962b2c546a14ec19a8607f47608d489c5b353c7168d429ccf350c7338d48813722fc04d4ef99ab6353c79a8d609d2f22fc3568a851d2d395e6a28e571a8537ae6f58d5a938b27146ab49c99aae27246a749b39ab626cc6b049b79ab626dc6a74b5196a2355a4dfcd57137e35824e0cd4f138235826c8cd911ab526b66b089ad1ab529ee53d8d6094f329e46b04a719abe29c46b042938526351a151c2a31a8d06f60de8d46838307046a341bf837e351a514ca291ac12b4e5698d6095ab2b546b04a2b94563582510cd611442357212bcd4704ae352212ccd4704b2352216ec2dd1a910b7e16f8d48882b10546a74a259aba28946b041ef83de35224fecd5d13fa357a2adcd510ab6351a135c2b304d506e60dc8d44836335140d88d46836b35140da8d468367351c0d98d44837706ec6a241b7836e35126b9cd451a9228cc6b941e39a8a078c6a44225844a35120f2cd4503ca352226ecd4b09ba3512115c22b1a891bde37b8d568de71bcc6ab46458c8a354a320cd530c82355a511ca231ab9383e6b08d5f1aba35647078d4e94e735845398d5e9397355c6a789cb1ac12b5e56b8d6094eb358453a8d5e8b6f35842db8d4894a7294c6ae44d99aa213646a244ef9a8a35442778d4a89bf357426f8d4a89c335742708d4489d735742758d4a89cb35142728d5089d335142748d4a89db35742768d4489eb35746a584f51a8908b61168d4489cf35742738d5089b7357426d8d50844f089c6a2423184623512279cd5d1a8a13cc6a84a4b949635721d6c3ad1a9524de6a989371a9524ce6a989331ab9381e7038d5c926b357449a8d4a949b29346ae4dbf9ab636fc6ae492d9ab624b46ae492f9ab624bc6a94dc19b82356a2b3cd5f0ace35322accd4d0ab235422aecd5f0aba35422b4cd470ad2357a2b1cd5f1a8e158c6a8429b8536351a2a9cd470aa635322abcd5f0aae351a2a7cd470a9e35422f3c5e71aa119c63388d528fe3354c6ae87f11a893b4e7698d5a87530ea46a543ab8756352a1d0c3a11a950f861f08d4c8cf719ec6a94ed99e2a35721d7c3af1a950d9e6a583671a990da66a683691a950dae1b58d4a89c7352c2718d5089af354426b8d4a9b3b352c6ce8d509b0f35746c38d4a9c9735147258d4289e335746a584f11aa1379e6f38d5a9bd3354c6f48d5a9263352c4988d5a9b2f356c6cb8d4a83d307a46a246478c8e354a325c64b1aad02066a980811a8502166a980851a89020e6a280831a9501f66a2807d1a85096e12d8d4684c309846a442559a8e09546a446f58dea355a0a3cd4f028e350a0a6cd4f029a350a0a7cd57029e350a0a4cd570292350a0b0cd5702c2353a0adcd4f02b6355a0a2cd43028a35220abcd4f02ae35220aecd4f02ba35220a5cd43029635220afcd5702be35220accd4902b2355a16bc2d71a9105466a48d4f02a2350a42bcd5910ae351a4fdcd5d13f6357a3f3cd530fce35123f4cd5d0fd235122b8ca8504da0f5c2e28570913f35646b0889f1aad18fe6ab863f1aa51a863508d568d37355c34d8d548ddf1bbc6ab46f18de2355a321cd530c86355a324c6491aad05566ab8d4f02aa350a4dacd57136a356a762cec51ac126f66ab8d5b137a353a0b1cd571a9e058c6a441539aae350c0a98d48937735846a789bb1ab5212e6ac884b1a8d1a666aa86991aad22966b088a51aad224e6ab88931ab1097612e8d469bff37fc6a346cf8d9e35526facd611aba37d46ac48f591ea356247bc8f71ab11fb66a987ed1ab108a61148d448cef19dc6a947db9a8a1f6c6a947dd9a8a1f746ae47d79ab21f5c6a247d39ab21f4c6a94d819aa636046ac466f8cde354a3f7cd5d1ab21fbc6a247e59aba1f946a947e19ab21f846ae466d8cda354a3efcd590fbe354a3f5cd531ab21fac6ae47f5917e07f432a87f48fef07f445f8a330fed1fce45f865514661fca528ca511ab925de4bb8d5495632ac46af49759a9a25d46af43e587ca35321f7c3ef1a99274e4e98d5a92df356c4b78d5492db356c4b68d5e93bf277c6ad49d793ae356a54fca9f1ab504666a38d5502323532087cd471aaa043c6a141818302350a152c2a51a8d0fae1f58d4c87c7) (q (ReplayFast.packedGroup 6 0xecc48c8f6f07d61dfc0c88ec3032a24747af84e909d611dc139873b06a216e416d8b391ace1c0c408881d156509ce6f084470ace1f941b3843112ea241c1c48f6b076624647b783eb0efe064417d8ec30aea06547af84e909d61ab43e888710e362474584847508ee12c4487845d08aa115c3a788ef11ce35fc4768ab30b7e29cc13985fb00661e240068763006a01743c581c91e5e0a0c16782cb110e3ce2141cbcf179a34ac69b8c7118762eac2ec821d04fa0a047a04273888e0ecc0c881950e9e35fc17d87d10e362c243108273027604d4141865d18b631746318c5f1a56343c6238ce918e2339461f8bb51a2227442ec8a450db62a7413e86b885071b5437089d119c633b46958c4718e2311435a86b905061762139c7d10e362c247b988411ef609cc687806f19a918863e8871b16121884019800d00ba07246ac8d0f175e08740cf81a31e2d35666728c731ab23dd2310c71b1612188430f800f0eca3dc478b8d0f19ca31cc7bac9d10dae1ad278bc88d110e1d6c6458cdb169232346568cf7190e347467e87d10e362c2462e8d0d0cca19747ba8d8500ce1b747bb8f1713f13dc644688870eb6322c66d8b49191a32b467b8c871a3a33f43e8871b161235646878c5d1a1a199432e8f751b0a019c36e8f770ed63c5e79f81cd1e2d35666728c3f18e627442ec86d705061ae23bfc5670fca0d9c6f08447086225d448383891ed60ecc48c8f6f07d621c4356871b12363d7c2758b0909d211d4258890f08ba115c092815502a237bc2058307001e00cc2fd861f0ebe1d943bf826b055e35647b88b1104e621cc0f54273860e1f4438d8b091ee620bc7bc857f0af2114c6058c111a3a32b467e8c8d1eee1d6c7ba81cf18ba318c6878c4717a22ed4166827304393de641783071ef6343c62e8f7518f2311c6228bd71ef13dee61f8bd11ef3176413c82d09eeb199432e80670c521d6c6458cdb16923cfc00286830d713dce18387d10e362c242188f751ef2176461e8c3f188234ac6878ce918e231746738f730d693de63e8857f0af2114c6058c0f1a3a336c5f28cfd16920df47bb86bf1e7e18b40e580670cc6011c6318c4716d53dde63a8c7119d234ac6888c5b148a19743148a1e9eeb0c1c3e88b090b923dd463c8c75188e33a45eb8bb51a220b441698a4504e209040e58a9c9eeb1c6c35f86b504ea0b445e68d3719c231647b9c9d10da619727b8c15102aa26542c389d119c633b46958c4718e231145eb85d91bda09e413a86be9ab31d3c6ac4f6f9c4213dc7b6c1091bdd3dae1e180fd1c413d7e1c483af12320ecc0a383c309ed28c65188a589eaf0cbc0cc4f5590e621fc4de8f538c861c027a8caf31e9f282c5674f4b8c521b8a7a4ccb1196a34ac6748c7119ce3c6a7a0c6bf0bfa352279cc1351bf937c63138662953b0c4c10e8223092e01bc54e8df09e4f189c02e4f1b93a2253c35d4f178e360c4c2ff89d119c633b46958c4718e231145da86bf0bb20a0410e4edb978e3abe6748c749d4f34346878d3a9d03206c1344e699d0205ea71ec0d301de0ca40c84e3780ce1d1a719c57b0b02161c76d4dd78e1e1c6434d8d5e9b67347460584529ac30e1c0064d5f8dfa1bfc3d382109abb3abc2ec4d4f84da0e9c6a74d5b9b1e0a3a6acc3510335355e6f781909aa30e9c1d981851a9f0f4427b4d498d7e1aec2ff8e269a8f0c842678a491ec2291a3f2c443086a37823ecc7d90fca1d8a55ace4f15b12376219843f088a158445fceab0bf2166c6ce48b39ab223746ab46d19aae22cc6a742ef956a1b4445f82ef1a912b6656c8d609a8b351c7af8d5095bb357456e8d608fc735143f18d589aa7355c6af8f551ab1163e6af8d611aba163c6a849cf956a3d4a20ec6d1139e353c55a841c9a9b35747a78d509a97273c55a86d11e9128ce6a38d451e72352a3dccd5b1ab23a9c6af47819ab636cc6a946ad9aa61e046a543959aa21ab47344165872a05922e2cd511a9a375c6ae40379ab6353401b8d5885c722fc3dc41fd9a9e17140fe8a3305c635224b1c9631ab524f66a2893d1ab9364e6ae8d491c6e35426a1cd5b1aa235247a88d588cd3354c3348d4a982735446a58d5f1c7a35224d7cd471aa2304c6a440a59ab2351c6a68d43014a356a32acd571c66354a19bcd57135e356a136cd5b1b26352a0b6c26d02da1ab419b40f982da1ab407c8d58813b355c356809c813f07f40b68655013d3c066ad8f571a99393e6b08e4f1ab53a1e7438d4496b32d646b0497d83fa25f46a44b4383fa2d0c6a445b38b66352218bcd4b062e353245dcd4f1aa222ec6a64095812a35321c2cd4b1a9e0e146a64b9d9aa22e746a648a19142352a046cd511ac2352c0468d4c84df350c6a2826f1a993a8e6a68d511a923a8c6a54b4f9a9a35645a78d4a92f7356c4bd8d4c878b35346a78d570d5a0f124ffcd4d1aa23c046b045bb9aa6356c2dd8d4c8b5b35246ac89ff1ac10f5e6a783d70b5939f66a68d431e4e353a11bcd4d072a08da739cd491e36353a053cd4d1aa2029c6a44e3b9aa235247398d4a9aab35446a48e3b1a9502466a980911a892dfe6a88d5f16fe3522570cd511ab22b846a44adb9a92355456d8d428b5335142d48d509cb7351473e8d4a9cb335346a88d611e2e3512724cd591a9235147248d5689ff13fc6a246fb9aaa1bec6ab4b639aaa) (ReplayFast.packedGroup 6 0x200216bc839107a0462157c2af10720b5c2128fa685af0b5c157883b107220947d18451088a111c21f8fb10ac625d44838919071213dc45d8ec307d6169c2d085e505620c3422d8ce703653ee640b86fc9f6f0d9c7d64451855e20e441d82d71f4611445934fa39f463ec47d48de0890312041b84fb1888a111c21f856302020f0c710897506ce241c1c484151f5b166c7d84fa39f5a1114223843f11ba3e8c17d833d12ea241c48c8ce787121c847618dd315ea220c49a86ad123a29243a98cb519d2339c4e889951f6b1c0437e8fb3902e1aa27d8c5a108b50fde1e083f71b3a17c27d6cfad1bc13ebe6e98ec29f5b10dc4b68de5071226dc7d5c4f71d86146c1e942d7855e20e416b843f1f5310dc6cb42d7855e20e416b8fa7886637827d1c32b18253e864b4852307a90b5e157883905ae11146f04aa3904209aa16bc2af107220ec4128fa1088e25d47d182d7120e0e2448c8d6085af3e942b58e2107860f04206840b0812241c0068d9d0be20ebc551891b05ae009418b4fa58202044c0064fa3870e01246d08d61117636741d74fa1855e20e46f04f9f941a1352740c2f71d0213f25bcc04916f130de61c8c369f3b36742d085f09f3708ec705877d038d273e4e78a83103a1c0a7ccc40f120d3e5e1e784169f1f311c5c9817a9f0f07243bf48b9882e22e47614f55809612ba157c825157220a441e88351886200408c8977088a111c2198d9f055d3ba65248e1d996a35e66748ce713a10abe4838389121e157c580872b117636746b08e21075e0f0c48d86ad126a017c72d87cb063e0b5c6bc8dd30b4e3d7465d8cb5188e33a45da8ce718be27443318995055e067410d81cf03961d6c774863c9af322ec6ce855f1d8617bc024832b001a06f4157c2af062e09ac3af8a0085af396c45d8d9d0abe116c2d084af0a9617bc1c2804b05ae00940fb82af0ec209aa6b0c8bb06ce0f9422d85a1082d310e21f8437181325bc1364ab99b7610fc4384571825e1ba21f1c9250721028619a83e3088602821b6c9971c39028619a832f07c6132c1b68d7f031a034c17d845d1f0e2c1441e853d1572358460487cf0142176421a85bb01fa01dc38c800d119a3d9401a8cbb141a311c7198bb5044102863e7853d107a2c1422b8c3d187e310c6958d0f19722f0c6948d0d196e0a3c466819d0e3202842b885ba981317040698f8f1812003421a80fc981310a46044c458e323b4a604c0350a7a20f45828d79196232ec6958c47178631c46948c45051e0a2c0cf81a3181135e646688c70e323d52604cb05099635e42ec858108a630246078c111a32336c6568c4919862d246468a95000a297452f8abf016e1d6c4638cb519d2317c35e8dd71206185431780770e32198a6ebc9091531358655c8d61086a3c026b0c53d107a2c1426585c10f9e10d407e800d1ac232ec6238c450bb210a42ba89bb07d61e326b0c8cd118e1c6438488730c863e4a55cc43502211bee4968eee81432c1426580a10f9e121446389e314822ae454943e39afe0cd41f18b0d160a365a1f1c3350df632ec6238c4507c614f41394d5d8cfa1aea37dcd7f065e3e540c682fb1f2e233446388730b821bec6f4826d1ac21c3c19b87191aba375a37dc71f0e261c9407f86ad0df600327cbcd7f066a20f41394f958f9e1f3476c4f939d8a1c0237dc6430df535866cb883d1c9e3e5446643e386da17041978d7f03120cd417d83e31bce09b426785d90aea35842118a9e9ac3258c3c68ec3018235827c8ca5f15293b46458870087c70f8c21e80fd0222003441d8ed10bb210c42ba83871d860ebc4c384eb13a21f3c74c4ed189620ebc218838687c71c7c21e811086db0cbc6bf818d066a0bec1b683e306ce10f417d8335031a35fc197836d07c60d9c29e883d0b823e4c76883a11bce0a0c2ba842312c63b0a768c18d1afe0cbc17d833506da0f8c7c983670a7a20f458285c11f22231c65d8c47188a3b447278f959bd209b438c870f0d363ce645886fe9da30d9c197833505f6108c4b183a11e723b446f34f938f9e379a7c8c5c110e63e443848121066e030c37f4f918b8203fc006842312c60e1c6ae85b91d850f8e29e883d160a170426584431dda0f8c6218cb9196e233446388731f213a366808e8c9f2310a421a80fd022200344b187190e123d4a1f1c5d9085210d42ba83e312c61e327c7c7cd1da5357643f8f231aba3e3634d8f8b8c96241a7c2cd2b17e90db619a8f8506da10f41b34f89899e3b627c3c27306690db61b683f09f0b365c1b68de09f07282c5224f818f5a194a7bfc8970fc53df612a82a69ef738cc1104f79847e0b4208ac11500193dde07383169eeb15d46c44f73856202fc1554a4393f2290a7b8c86310a21d8a79cc5750b0a161c0a88ec29e4721cc43f888302a61bfa6aec87f1106054c6ae4f178ec21e7c6b44d5d90e621fc3804d5993c6121266ac0fb020e003259cc9a71e452a7623b8481075d23be2388479075d23b6274877f8366382a310c25505e909ce3f2827305b710f46cb4283899e2c2c6ae42738fca115422b856710e237844ba8367120e111c21883891ebe11d47b583b30d5a246448e8f6f07d61dfc0ca8ec3032209cc1a183290e9e16fc14182af10a2218c6b388ab0ec50a0e13588a5103e1c0a139cde1088e159c3f28367086225d448383891ed6))) (q (q (ReplayFast.packedGroup 6 0x2bf43e788cd196232ec6958c4718e22e4c67d80e50d7619f44e989df0f0224746e08fcb02f6049437e50099ba63a6e5d08eaa99f73a6c25883571bc22bf418284510e4e1f3c4668cb71972344c65a8ce918be32ec6238bb5196234ac6528a9f120e243c40087811b8219945238a450c0217fc2fe82211e9a33ec111500794b628246c44b3d84423d3411181cd0396001459e8b411a3234745ca8cfd143e29044f489e7035d3a6e1ab8de115fa0c1422889dd0e4e1f3c4668cb71972344c65a8ce918be32ec6238b93176a32c46958ca5153e241c4878801200e1e041368dc10cca18042ff85fd09a208847a68223148e291467dc1cd039627a478f81af172a346465e8b3d190a33ec48180050eb6287c34488791d35401e18280e5069e0e64096817b200301c44504fe19b3a0e2445d4c2b81c2035c0028b3d1692346466d8b951856303c7b48467035e151c4f38509151d3f3e1f58fa502c20e3c27b435786ae3c027e2c6bb0d7e1a0434185ff0c0235d211bc19b1c42009c11b4f67814e17147144e418abe0cac7144dbf910625ea63dc55f068a17e2622c3c10f192fd62f88ba187d22e741c68416925b0e646a685c511bf166c75543998bf217dc2d08b9c86eb07340e581cf000a2d045a48d1d19b633f46078f6702ed0d5e4a28b2d1f8a0d5c1ba839909e6237c2a28bed17f224b418183470df617dc6228ba11da524b65968fc5073213cc5fc894511be2fb42a2837506ae1c9c18c86fb13a6379c7698f03125a2e844af878d17ea105a5d0c83d0b36374c22d8aeb110611744648cb11a562f0c6388d29051e1afc54c8771003e06b42ff8ba097f3169c5fbc3310bed2fb622c84550b423f3a1ccc3571f8a2cb41cc86fb188a2fb419a85a702a2258c71485f70f1a14546a64bed965a3f141cc86fb06ae0e5c18a8945107a0dd44b189df1da63c0c6df87cd12ba257c80288811f962312393c7270e4236d25e6cc330b2d0e6621b8de686eb0dd41cc48df867a13cc7f485f90c6f16845ec43999f8a2cb41cb80ef0df50e5e1a08fe086eb039c37d43579f8a2cb44968eef20060dd4077835686eb2cb47e2892d0672169c7148ae109e2353428a89d318f50d5e5968fc5200625141ab84f30fde0d2c2fb85f90b3616842b9847b08fa39ac75d83598f5e29621abcde71f8a0d5c0928359025e1ce44de8ed31e0625744af900086b32cb47e29003125a3bbc1a6874d032e0664011812108323b4a1abcfc512c63c0c4af8397178e33a45fb8bc31a562eb45e08d37179a2cb47e2900305fa25142a2892d1dde21144ef8f031b7e252c4ad895d086e0d341ba8c7b048609041ac859b0b42116c22e863708a630346078d0119b62fb45a483bf07be0e641ab8e41043118de0e684b904310dd61a68c7b0aea374c1688ded10e6224437f4359965a400c0d1819f03423c0c4a58dbf1da60bf41218241048a0dd46808bed18ce0efc1ac4397965a3f1480182fd128a15144968eef108a0a3c14581a1033e068c1218241048a18dc781894b1b22256c4ae895f06ea277c7698dbf1a02319c1acc3590e0e1c748024359a006091412082fd200e0d641cb88911ba6237a1acc5ff06b21afc1ef8c79188e2fe2803c6970d7631e46238b9302f640160aa900189ee1bf402d8d5e872f400c0d183971fa240046238c6318f21aec35f86d30cc61ef47978d49006a26846e98d89144a0e4420b5001a006068c17e8bd7172605ec1a68c7b0aea374c16989a10396073c1018f2d1e5e199263dc5f7082e1e3426d8bf580a60e421cbcc7d18f6320c6958d37188e2fd46388c5916d60f7c35d86bf072e401436990010cc540160d18ddd1e3a40063de8203008e3cba31bcb2d1f8a400c4a2854505fa24b47778845051609141208243051e068c0cf81a107620dd46808bed2002252c7814375968a3034644800508a61d6c01a81cb00ca0dd424384b90722401420b89bb137a164c447863705a6011c5e98ce916d140162ba8dd3111e286c169849917a2343c60c5003868a3f867f4859b0b4235347f05001908a0a2c1218241077d1f862738dc88c471fac3f08df3108e23dc44b881702d61b3c00486229fff066c0cc80bd0242001c0b54ffd88323f340cb8ffb809205aa7fcc89711ed3fde47d88f910ae212c7fac89d0ec53fce7f78df31fe3212c44988f69fdf23ec47c8857109622643b14fed9fd216946e48bd91fd7139c2fc4fe98bee3aac26d8bd89def19fc3418ef69fcf1dc400f81ae9007202440182cc9fcb30442294fe38292053c0068cd5033600941534fe197b217e27efc5bd18d93f76407881b05553f6e5038a589fb31d843cf8fd79b4a07ac28f8a809fab1d8c427825f055a0aac01581c49fa706840d189f69fa337743754fcf8ae617c27e6c02302413f2e6588cb51a5633a46388c5f0cc63f2631586291e813f1e0a786509cf7346473d4fc58842379a77fcd191dfd3c1634b875b1e0a319a7e1ce6b038e3f0611d80251cd53efe1a588fa9f7b056437f4fb191261d8a201c12f0e1a01cc0bd840317161d546958c711e8139b62ce8fb0985b114c7368c2c9f77158c1a085f896ff0cd42fc8d9316fe157422d4fb18b46116a7d3c13f1b761c246f2890f0f9a36f46588cb51a5633a46388c7f053e3d027d1ccb91a7d294e5298df3109229dc5594ce788ce088a228cde11072) (ReplayFast.packedGroup 6 0x29140e681cb143e33f46828d1d195a2d0462a8f3f1a9218f249fca9f00e2277438a851b120e20046f08357202a0d3449f89d3123e39740cd83f307e20fac75590171edd39761ab8a9f0f021f444838dc1123a247c4e980711bc220044ee87150a3640541a6893f108a13444878037083239f42ca90171d560fcc0cb8125009205ac006800f1cb939f60388a9f120e39f40be8e9b0bb6102c11b5017893613ec22b85c2a02b2b9c17e884509a2243c44187cf118e32c465d8cb71a56311c65c8ca51a522ed46898ddb1b8237aa49fcde110022a7c03889dd0e2a146c422835709a2241c48785f90bee0e641f985750336065c02f8049024a274c3c0891d0fa2028c20c800f02d624fc01b8e5d985621cc47c8d691a131d843fc4c2b85fa2b9c7458d08927f1f4417e8ae71d1621144418719118630ac49f8cb105a20b4c6958241048a072c0e78c711cb9404e0e58e009a7734ac6878d291a76404654c877b13ce3b3228dc55f068204342fc8eab032e08dc28d840b018e0f52605c2fd108a224457387cf0e12230c6588cbb196a32bc6958c4719d234dc6388d2917ae31fc69a82d105a61ba43758acf048a07340e581cf0d023c646128a99181609d468e8fc518a618ea7d1cfa3159d403e02f84ff0112175404b88c901fa1f2c65a819719d204946f7814918fe317c4d38fcb0dd21ac4332500d868e157c086819b032e392c04485d5018e031471082a708fe0dba805c0fd1f9f04240a7800c9ed31c2435d86830d0235d26f5cf4d044608840d181cd18c230945478a95181e14cc1388cdb1732330c4068685120536fe0cc819701fa0eca67dc27d07e930ae2ca830911061f3c4638cbb188e2ed46588d2b1a5230ac09c8f3f1692336c6078c25097a32160e6822098570c243e788c71976311c5da8bd7196234ac69482e305a225e40e78243048a09d403acb99153101c6038807513ba2fd619880a70b5215341dbc59d1d550af60d882a680eb01c454f8907100237841ab83b7163a26cc72c82fb067a0d2c42280e515fa277c5fa85bb00ea1f2c4668cb1197632d46958c4719d231c45c98c5f0d7619f415e4bf58e3a24ba1dbc071076e2cc41a588df08561c5246fc3990b52153446f43b7953e241c1db842b12610ede03a83b6924f279c30a40758e2a01d42dd43b792c60c3440087211b7e32c46958c7108a201c465d8c47172627741db80e50d7619f465a8ce918be0d5c54f890713be0af21dbc55f067a17e475584ef0b5210ac2cd42bd861a05ec092812f0dfa189c32087cb0cc5026e1538e97102a0af2038ca9f120e0edc04d8b1d0b5626cc038833911463aac0f5813194562e72038c801076e026c58e85ab1742039454f8907136637841ab8451063e1c8457e87cf119a32c465d8d2b188e31c45c980710d7619f40988deb02f504c60928131116207ac49387029743157c59bc32b1d5501c61ab8de115fa0c7c3e788010e4211444668cbb188e2e4c54f8907013626cc1db85ab163a2fd45d08fe11d5601c419580e5123e05ec0928ec281370edc04d8b3106723a8c2158b36984b3da4299854308a52cde19c8b31153e241c4b185a71d35074e71082a704aa0f5204dc3571bc22b9c1db8a9f120e2004228831f0e421f3c4668cb1197632bc6958c471a6e31c45c98d3513ba274c4ef8dc101362cdc07281d2966f157c1958ea31d5610ac2d341d395ce243c35d86bf02f619f41fe8401024a04c437f86fd10e619045668acf1e4a17f45068c6081372b9c18f87cf0e42233465b8cb91a2632ec6238b93196234ac638890f0b4e026c07286bb02f619f409280b50f1a3b0c1e18389071e24ac2688ddb001a1bf40078681025635d204dc5a717422b9c18f87cf0e42233465b8cb91a2632ec6238b93176a32c46958c71121e0cac2f784b10442088c0e4819d1bb6026c35d817b0cfa04943c68ec305ee0fac4958fdd05621bf474b8b36813706741958ae7063e1f3c39088cd196234ac6948ca501a6038404d82a705620964433876503a6318454789e9035e2e5468c8cbd190a240c3ad868510ee20320e9cae703aa074c61543b7953e241c48788011bc20d5c1828cfb1f9e21140728deb076e26cc4ef878104da247c48e871d09a230940bd842b201530965c58b8f1a5633a46388bb10d763d3433e8f41113e1be25facdd317e90ede67d8deb10023f3c0728de1108a0c1454f8907121e0d5c57389d313be1e04136891f123a1c743e88f2509a23a2c1db900b02f62e2c5c78b8d1a5633a46878c711a522ec462e8f4d0442088c3318f4118c207340e581a10c7a2a5462985331b650ede3e8871d01ca2114182812d02f62e2c5c78b8d1a5633a46878c71184a2ec462e86bf1e9a088411186630c023d040e681cb034218f46d383b6a017049409784f70e021bf41e188930d513f3e67d89dd153e157c1a28eab04da3f3c2158dd29f9f0d5c4ee8cfb18f60d142af8eab09362a7c13684fb08ae1e043e888010e3a241c6e089d30aea12c41828de115ce402c2e180d31f9e04bc448817b171e2e346748d0f17622f4c6888c5d1e9a088c4bc82d1148e199400f8f1ea017126c1a2855f2016170c22b851d0a3613ec15682a71c42215c1b481c4a017126c1a2855f12c63f842cd84fb08ea11cc15382b11c42032c425826a99f70c1454f8907100237841ab84510e4e)) (q (ReplayFast.packedGroup 6 0x241c4a5901b205a251c21284ef0bf2144c29480e70c6e168417f857308ba11ec5c7817b00be40ee11e8e0b11de1e941c381faa07318dc2d4859b0a9e3aaa81bc5a10b3616a422d90358aba17e2819c8f711f622543f1433795ce2d8c42d878b0a8a0cda818ca470a5212c42fc4c9da02a01c41ab901b193a2c7477b90272059319668c8c64a05b3aac2fb84ef0b52251c6ca85509edf14541e94c9d80e210944e989dd2036405403883571dee039c38e8f6f1bca251c4838ae709de252c4ae895f0bf217dc31b85290b42166c42282ff0ae6117423c847b205a40bc5c7901d00be0ebc11e8e0b070e1f5c0fd4b8f908a2b9c5c58b8f1a5633a45e18c711a523274145828f0d7e2a6412082450ee2007c78c85b51dc618c43dd888f03b21e72817c7cb119940b617f871d01ce32c465d8d2b188e2f0c6388b9305160a3c35f901d04821dc400f80630b6940ae0ad800ca0531d7c3f95027884a374a811c8730df2369480fc63f145d22ae4558a2ea02b274c80a4da7920618ec6d38cbea02b40540388ef701ce27741828357203e406c039871d0fa2408c097817b17162e346958d0f18e2317433286630e8e17f42ff86291e8240246f28907105a252c66c5023913e23dc47c87770ff21d843d187a11b4a256c6b45021913e406447c501f93ba01c477b80e7060a0d5c8048de5120e257c80f870d025e10dc6f480730fa205ec5c58b8d1a56343c6388c5d084a198c3a390210c5221147a0501f93ba3bdc804890712be25744a583571bca2b9c03880e7060a406c039871d0fa2251c80e8b8b171e2e346958ce91a1e2f0c6388d291a7a2ec45e98d1118ba199433185fd0bfe189c37e86f9024a21cc4bc901f0d76408c6128545181a0a2c6808241048a40966338696a0471094810c6371b3a0e942cd84168c6f17e431b85f6a03f2b9c4168eb7147a291454384b1159615d42fb501d884a05ec09284f7070e357a80dc071086e37a280ccd810cda224c37c501593a60d5c3e787271dee0c140388fdf20123794807cafd10722332804cf6f00e13fd65788f5c9fbf039c65d8cb5188e33a45c98c5f086e24c41368de91bca2574039883902f6198c7e58fcf824a189c37e4f6f886e24c27a1cdd3082d313666d8c4c9e7f2f642a785a107ad3bde4b78071086e09b211bc6fd1d8613dc34e82369d3704bc0948fdf0d2d39765478e43946e2b2a6cac90513050cde54c8a9513ca279c63042b58a9e09aa137c79f116d08de2cd83d280e301c411b8335056a2fd44f0826f07e50ad60388237066a2a7c4008de106ae0cdc38289d713c21d34731873d1d46114457e87cf00ee13447218315119a32c465d8cb5196e3f2c6958c4719d232e406d8ca51a522ed462f8d130442088c3318665148a365415a827d0c5a37f45048a951e86296c2d58d889c870cd40538ea30abe04345d085a70b3a168c27d847308ea074a19bc071046e0cd454f88011bc20d5c60583f31cfa3a6c19b803719f6342644b8ff499f723dc47c8d0910dd0cde0388237066a0fcc73e8801153e0cdc3838e9b06ae1f446f08c0b108a241c4878afd062a23346588cfb1a5616ac4d98d291d56246c2948e431b110cde48383371cb93a6e1ab8071046e0cd41f98e7d0fa237844008a9f18162114483890f15ca2cc458e89d9062a1c6472e8cfb11990fce0cc83f3033533ee4bd84d1196e32e46898ddb196a33a462f8cbb188e2ed46588d2b1a52017c1108223034639f46ca8cfb1f9539f60408e750b82003407e81969cbb054c6088197021200343258fb498170cd42af810d0336065c0a885c1004e009471081d30a420a9a4bdcb3f1b7e0fce08485c0846f277c11b89dd00e20d1c46f8e590b2a0d5c6f08ae7153e241c4878801201a21143c08d491122269c38383f3046e2774038834711be352409f8e59134e22441ab8715201a2a7c3c0897b0b2a20046f0805f0112175401b80a901fa302c0cb85a902ca031c2a68e209a9330442ea81991f9e066a69dc1090019304607e8149032d25ee6f08801108a2b9c54f8907121e220c1818719201e25ec0cc819b1962034c07e81091a56003463880351f8a053a1f9c1990336034c1f980fd0bf205ac25885a9006a14047e28c7519d234f46888d2f159e2b345068a0f14be30945cc8c11148e32b43e28c8d991a1d6a605c707108a396457385f90bee14a45ce8559094a071c73587b30fc63c743fd86290c5a37f43328c5b1a76317211bc9df046d24fe4f48a988a3704fc57e83090f9e23346578d371a6a32d46748c7f1976311c5eb8cb11a56324444089a70b2a1ba43758acf159a302c16982d10d0619fc34086290c5a125c5308e8f1bfa3c643ba8ef6846f27740388a9f120e243c4008de106ae1c54268851b127e16ec6e08d49069a0d5c6f08801153e241c487871509a201c44ee851b127e26cc2dd8dc11a921f4448e891b05fa21144ff90091cba15d42ed859f046e06640cd80d301fa042400680351d36053a11bc4d11a921f4417e884508320f5411b80d302122de400680351cfa3a6e3838f251f8a31e46388c471a562f2c5da8c5b04423d341118665039a068c7978f370516221c2998aac9cfb227c3804e5d9d5607ac6c4854d112a2a026a4c7d105fa211457e87191d1623346588cbb196a32dc6958c4719d232e46388bb518be344c1108f4d0cc6) (ReplayFast.packedGroup 6 0x2c740388d9508060d5c43189470a35405e35f8ffd9d221992766c30915fa2204524451b876603ec0cb80c50a36353e5ec84d71a6b16942fb4863846e05f458e84ab080601c421080988a3717e475582a708ea372219bc77d038905f602f8237080601c41ab851b1a6a1f4419b8de5121e05f407782fd10c610647e68197024a31fc7fe88910e0e1c9c7e58dbd193a2ac470b8eab0f1615d47a08c7918e2311c6958bd718b637b4169866503963cba63fc42102a9218e19b8d968e4f209441d8c9c82fb0cdc6f2896d1a6a146c201807106ae3eec2b18eab0936218c20c872709f626dc2cd847507a6247c27b817d0562214463f48638ac60ecc0458d9d09c603ec28e82ad054e218c0e243379a6a08dc03883571b2a251c19b4cfb91ee23e43bb8cfa866f08dc19b884500e203bc69a851b00be100c1ab83b31d9a274c1d68d4f0bf217dc28985c308aa15ca7e4c2fd0442088c0e681cb0342067c0794f83908a0bf457387d111062e3c4638719141632c465a8cb71a5633a465c8bc31a52317c689828b1be2198c1218245097a18bc6d74ecd8fa204940a381490b2a269c44887071e4a3c747668fc8866f01c411b8d9506ae34d44a383369ccb399435d4ecd95ce31d46388ce91a5634f462d8ecd1e2b17f43324c7f9d560a9c2cd826a866f0d5c5738071046e34d43e8851b00be100c1d9808b01f6065c0928def02920cdc4d388910e0e3274412885710960eb43b18f1d0bf21e2c315852917b2121c4ec8d2f19d231fc62f8c750dd219943588f409a6b34d4773c96d0f0134d62018e750102003469a80c319aa02f406980990a36017c11b807106ae151474789d30ce21bf2747c8451b162b9c17e84d1117a37c46998d29188e34ac5e58bb51a160a2c7a68221148e090c12281cd173137c65738a951532297c52e8f19148a34546238bb51e9a08846f5c1cd13b122f63d98f1511f6203c437875d1179362e57382fd09a21f3c4418b8f118e282c7b14d35880639d404c8071032e10846f749d995ce362a393cfbb0ac6405c755451b80be08dc201807106ae2b945988b2713b20c243e788391106231c6588cbb196a32bc65b8d2b188e33a469b8cb918e232946948bd7176a317c69a8d130e4e1c6419b819701a61aec33e851b0a8a2e3c3a38df10df9146e6588d2b18e2034c35d867d00be33540278fcb0df90cde18487cf1072220c4638cb11a5632946948cbb188e2f5c5da8caf1a6e34d465b8cb91a261c9c38c8cb519d2317c6388bc300be04944bc833701de151461286bb171e2a541458c0d016e254440387471a02409219bc7cf061220e444188c71976311c5eb8bb500be04944bc8049196234ac6528d29195e34dc69a8cb71972344c3938719196a33a462f8c7f1bd6165416982d1039e08fc19b871910721f3c3a3851a9bd7049402f8def02aa003c045874709a2376c1118f4d148e279c78f8ee68e4f017c04c80811cea13440068ddb0442088c7a681cd0e4e065c66a8f831bd51c9e0548125028e05242ca89a705a23b3456681a31d1d08de2018237068e3ca43938eeea013342c5234fe3941e29127efc5f91c1611ec0e34fa995ce230c6588cb5195e32dc6958ce91a6e32e46948c7f1a6a344c3748acf159a201c78c903115313cfe69a8ace9e532dec08580ff1bde2e4e2ea819896f7066c0cb81470ba908de77782370e4f01c4366c42112610cde0a48fe30766003429484d1001e2a6478f8222846f25bc7778071136e08dc58e8726846f36ec038835708063bbc4db8b7b0a8a243c5c7834d00e2100c4b78eef136e0d5c6dd890f16f615145c78b31123a247c11b8891126213446da87d11b822b9c17e8b93193a20943668b63066e3ca43c58d331a52311c6958bcb17ae2ed4685828b12f2291c12182451731327647b88fb0f3e1fe462ec75f117908de0aa8236972713443e880d30336065c20c81551bde00a45c98825066e34cc6238bd7176a088c0b88ded0aea3aac7b78416972723dc36788170d552e3e57382fd0f9e220c41e88c7196232dc6958cb91a52344c54c8a9513ca279c52f8a5d1d6e240c6618cdb181e309425e8a4496f70d040878f3f0336065c0a38def0766009415882a7109e09ac22b84590b3613ec2f7440380e2109477b807108062c7425589bb12da3794393c91f1236409a201cb8f08060d2c19e8ef705f601c41ab8fa901ce20ec390888315e223246588d2b18e21aec35f8caf1a6e325c65d8c47172634a45e185450ef60a2c1478a99152a09041228771003e27a452e8e9b1d6e3b8c5bd85b502f6076401e879c8807100c8048de488073bdc03889dd08061094255c0711b2a0d5c6e989bb1306256c4af88cf1b123d0c2558c9c88073bdc5c7835715ce1c9c1a2884500e2365407382fb13a6260c4ae895f20361c744a380730fa231740978891080618ac4d08f1c98bb1c742a2884501ce0bec80e8b8b171a34ac6878bc318e234a462e828f0d7e1aec331819d0c4e1be446a88d91126226435787628e4f01c477b8b8f05f60d5c39387cf069e274c7ef8d44a04f374c7a18d891d86031c29183d2975f0b345d790159a1e2f425c7c07106ae40544ee89d31dee2e3c813896d0f0240d68168dc909ca40d2813cd951306256c81385f7119e362426c8c9d8f5228ba5c7cc9d1dee1c344ee812f202a01c41ab90091bca)))) (q (q (q (ReplayFast.packedGroup 6 0x2a5454c8a5d13ca279c4818c611986336c6078c25097a07541104d4f82fa3bdc19a874500e2043c0cb8b3f08420542638c74515b63bbc0a989b5032e042c07f8c710c96003269acbd90a9e28ac6c481eb1a1b20645404cfb9d5617e42ce85a8822b0574006410382060452662c1b50ec53306430884f0ec532de5cc8a46993b079417b4c8b8b4e058c7614c7f85620ab40d88255001931d60ac800c98e31b145bc86fc98d31a7437e4c5f837e0ac24d1c34b1346354c42487e297af226c514ca291fad268e1a589a297ab319c34a4bc394ea2aca5c7cfef1fe236025a6ca2b1b112d267a68bd504412d1631680670cc52ac676180c707a5274e0e7887d05a524e67f38664917b22f435e855d1b9122ae0ec82d28f63146c2ae85511b9236742fb46cd9a9e146a0bec9df02f91af675585f70aa216a231bc1c905a5176e3318a450442189c50481c90f6112ae24d82ad0562147423a845a854b18dc45f84d717b105f603882a5163a05f472744038306106437e8fb31f2505f61528b1d046e01c4201817d068203bc1a6883b068e0d5c3e782fb09562bf42a285db0e320bcc8178cb1196a34ac6748bc318e234a462f828f05161aec54a819f04860904122895114de347c6908d0119b633045a28c691206001471b86968bb710846f4439594de001449c8d1e854b08dc038840302fa0d04077834d10760d1c1ab87cf05f6220c57888c7196234ac63882a51bca24bc38c83950d7619f44988dc1123a176c63f86fc872b37944418987136a3e9c4db42a590762bc43e78883118e32dc65c8d13196234ac5e180ef0a8a362c5c7828f141637a47c18213148905f60be82a5163a1b3445e83950cdb15742a8845a872b100c1ca819b00e208dc0cc80bd02fa0a9458e86cd117a2f64090802b005e00b400383571b2a12ac7ff8ec50d7a251c4c188ab12ba1f9c3ed866d0df222943b148bd8bf23aac2728dc8872b0a9458e817d046e100c0388357012e0e5481a46cd89b234d2152c17d046e01c44ee82a51bca24bc36688bc93473efc47b88930fc522f60388357206e40b22edcaf10bb50a964ee823700e20a940be840306ae36541ca8199033602f40908007005a22f44a386bd89de31d435e48bd88060e540cd8071046e066405e82a5024200ac01780070a8a21141ab8ae71b2a03bc0be8de9117a22444b687b30fda1f9c3ed886d060617d43b188c719621e04695895b12ba2f0c411823f051525b633d8f81046922f663f8198915719ec11a863f03f50e5611b835700e236540be8403072a392a2edc70706061f2c7e5902e854b05f44ee903900e2100c21082a4872b251c04b42a589de392c2fc85f703362f6415084a51c1505f603882a5163a393c201817d033601c411b8199017a0e54090802d000e0a9458e80d3024a0d5c6ca84ab108a15147ff8ec51306256c4ae85db09a23cb44a385750b4a40843e78afd20460bf461588c7048609046588cbb1a56311c5e18bd7176a0a3c16981ff1f91176e28d8c751b3a135c2ed8c2f1156233a1cac40302fa06640cd8cd5029a01c41528b1d00a610841ca472791f623dc32dc8951b010e5628d88ef17b2372426b85f6854b100c0be8199046e01c415283950cb63ffc63f465b8cb63794487896d072a0bf40be84030332066c4ee80d3024a08dc1ab8155112237043c087d10e0e1c9c79290171f9637742fe88c51d4232746618ab11c2e336c755878b191615d47a0875b18f209146238bd71bd9196e201817d033601c411b8199017a0e54090802f054a27741ab8d95108a15146c589d3128e260c4ae865b1ffe406470f867a8cb70d5c11b817d080606640cd89dd072a01c405e8121054a3cb442285451b1615d4573800f05fa1344069812502aa16842cd88911d1e22f422d8c2b00ca11741218241000a2d2466d8c0f08a6283c0e68a4505a640546864395854a05f42018199033601c466a842102990a966cb840302fa066c0388237033202f41528121005a003c00389dd01a60d5c6ca854513a609b46f4894b12ba257c32d83951ffe22fc35e83a50bb6105a35ec5f708220eba1cac12502aa31d425883948cb721cc7918cfa872b16543e8884505fa0e540338c2b048209140028b45169a34046568c67198a1a5c4d1865b0d7a31e46238bcb17ae0a3c0ff82d293472b9c17989030d76282c4d18fa318ed30ae14582d11e622f021cac59515ce0bf46f88c2b072a349a63ac5f7075e128c1c942f38bfe0bcc3bd43959416268c69b8f3e854b05f42018199033627740698125046e0d5c66a8035029a053c498826d1bd2165444889a71bca252c3e8870715ce0e547d48c9d10ae212c15287630bf21e2c2588e6518ea33a469e8d11159a2b3c5238a5f1e3139963838e649bbb1c1c3e88f1d1e4a405c2fe8ddc872b209441c8c9c82fb01c40be8b1d072a393e4b68de51b2e393c48f891b0842409a1cac17d163a08dc03884ab08420e52796ceab0bee11c42b9845909f5218e0cf828e872b274c1ca451b8bf23aac2718dc8872b08dc038851b01de100c04c835700be21140be8b1d076601fc43187071e4a1f442558d9504da0eb47e5895b0bf217dc76685750b4a3724796887311ee36941ca8a2e9e5b04fc3838f2d0c56269478e4f2d8e0e405c2fe813f05fa3cdc796841a90c73b140a48d5f0186065a28dc23702fa) (ReplayFast.packedGroup 6 0x41362148e4aa09720c47c85049869201f40cc5047948e3c645225045833e01bc111504393ce210c54c50418482380280dd01b022140c626490098342088a4dac9b50e8a24c4804891f206140fe2118800a07b1d7c45b50399ca60eba81bc007001205aa80cc3470baa066a11bc74510023bbc80c8236a06b175419d819a9ea73b144588f52a06310647d5502d914623da812cc551a0926ce4d98800a04715e42bf838b1a0e287a810c1531e7140761228243182e347c5378a94936726cc80dceef203310d44985015929a2a52804c5d500fa400e0a48ff78d3a357a7f8c9e51ac93fb60cd8197028e0eca4d9c17d136532a63eb88f8984b313443249b3963a1d1437d85ab066a2b6c7558c0f1b76200477789b3184a32a27eccb1f068a1b327eac89b112a1d8a7e8cc6b17e13f2e2cd80949f8b16f463686948c73329431c824c9f7f0e6445f84d717393ece6e989c70f193ea66a685f09f4f374c4e38ec29f4701cc76f4d9f80a60144257458f9b3e163a7aac04d1ea91aae3558907103a205c5ac4029809200a24e6c4150f1a24944e646558c7e19543cf867a9f3f264c4c68db09f3b2c4c6e98e530cda17c27c1ca47147a12f47cf411b800e002c08d8731029e01fc0cc4f81821603fc00649c582c20e1c76149bf938a26fc4834f65991a341450e40f385a20b4c1208243039a03ca45ec34711793a666258c529c57053c0a4800c99af26ac6528cd69b7b2bd444188c89a8f1dbc30b4d378e5a332437c4d359646374c2c785f09a57311c3198efe9a3b2c64046425b867a2f6415882ad0366096c22d42b585620ad415440298052003268dc1970336053c0a48d199cea0032687c7250f9a340674c89d099ff065c0cd8149076533ce48c8942991309144448a5f050e2f2c6444cf195f62794486900899d31634606c2431819336e4f28a8e981b14cc5308c0c99a724d44834cd18f7e333e5068a44999b041408b800c9997001c028805311da0dc41d747db8fce1f6c3b14cc98d361ab2663c6190fce19ea5c9c347172532fe1a38d48997b17dc2e28eaa997313cc58c81eb0be228945ce4cad82c23b0c02d870099571e341e0854b1b3a15642f744038e7a100a1e2c049078932a64828d34950b1154542428386420a0a653c7cf1a8d28b658f8a2c97af24145eb4b4f86322d3a07ccafb01f11de614b8778987310d46de4c079872301a5cfcc39173d2f8e61c8be297e730e45f94ba998722ea2646ccad191931ae6568c6a98ab32b462a4c4f995a313a5c3ccad170d2e066568b8096e332b45b84ba7995a2e9a602ccdb18092f7e66d8bde97df336c5f74be799b62f9a652cd011c55305e6808c1688a73404229424d9a020932651cd0119fd32866808cf297bb34045ee4b6f9a022dba64acd1d1929305668e8c14800b34740024c9f9a3a346a649cd1d19e1312e68e8c4a988f34646494511988e144224ccc47093111be623846e8177311c05d4047988e011a010cc4700412f2e6238bca901b32e4406479d99721e7260dccb9183531de65c8c76990332e46404bc999722f225b4cce916d12d966748b64922f343c48b4c279a1e309a5b9cd0f16e52d866878b6092af34ac4ab490d9a562432648cd2b19211dd66958774993734dc64d4c999a6e3262643cd37190d308e69b8c2296ef34dc5bb4b6b9a6e2daa5aecd3716b9255e6698956993733444ab4917999e245a64ccccd122d2436664890c992f332c4864903998e240a64accbf1205324e65e8902901b32a44064c91994a2032647cca710193226655880c990f328c406479d993e1e72614cca10f39309e64d879c9847325c3ce4c1d99321e723bacc910ee9306e64a87749833324c3ba475b991e1d6a60bcc890eb53056643875a8a2330a42884c0d984e14425bbcc230a21126660e849896eb306c24c4b73983212625b5cc17093111be60a846e88a7303422940bb96ee02ea5b4cb7501752d9e5b980ba808f2dac0234b6596d2011a5b0cb67008d2d765b0804696832d94023402196ba0082002cb4100093d0679a80fd065e17541f944039d8a100a79fc7071fa139765738e5c878b002c1e24f378e0e3f2a171c30905c538661888e188f870c243e14d359a6a158a791c7071f89163e587858e950b1d8454242838f9e0a0a6a3cb0b1a8d3bde3838f40945b11545164bd78ec22f5a754c4571fa938fe2238e3e95bb2c3c56e4ea18ec23aa2554c47d15512d3e17d8b4e9d372c2c7b24e0f961e383a07ccae501f11de614987789b570c0c6d54ded9bda05424e9c30913a53a3e81b86bc9cfb1ccc80c4e67816a3a6a730ce7d07e5395e3d18fd896ff2c8c5bf4a539642294a71ec0e71c79393e4418e669c6f11647ce4e2d8b0a38b21ebc45907ad2a861878aa09c3f0cc47304e15899e395a6b8cb071ae1377e5818dde99f70cc467d49a39652268a5c7c733171d22f658988bc8f632c4c3d84e0d867a40e26fdc9c3200537d61968ff69bbb2c647f64d7782c635da6e0cb171be936f622185ba91bb111c46e4d8b8faa37ea4d7c32b135d35b65888e0c9a9f03ec6b64b158e562c52694cb171c291d2e3d7874a9987169c3c64c719a9e05f477b8745066a2b6c6078c711dde243c6dd807106ae15145da8b1d0b5630967968930981f3cd407f85d4976b21fc41e8afd0f9e0c546de8cb1197634ac6238d29176a)) (q (ReplayFast.packedGroup 6 0x5441c683eb081a3b0c4b2892505ea13f424f90c507a641e4005897ca18b127c2d381511d86115c1e684fb17262ed620e86ec881b0fac2d38335071a17bc0a8849d081a4312492c0cb17691036005805709fa14844af83d287d7169c19a8eab162617bc0a88415198612744929128871b169c2b0840d224a0e3420a8cc3124a0fac19a85ef1d56127458991298722015c02682f703321bb44ac89cc87d71114892438f86de38821c6d125088a3e642b085a7078241e41e1840d066a17bc7558b29071a3b0c4e49129001a0fac0cb8191071e0202894c109032e064473a838f8e9e21c21c6c38f071a003422d8b43021211d40cb819110e22a9c73a82b10e9e09a43b088a703f20bda892c40d0b4e25d4483838912323b0a206c5610b4e04940b1815d02ae054438b800d224a0da44388975120e243c893866922522de42f78e21081a3f82894c2fb06560cc419c80e5107622840bd8b8b1cfe373465a8ef70f9a21ec462512787120ebc48c8fe0a24b11140a85079866241e2891cb291d5544866a68b230be135d60e58d74a23f1f240d74383839a072c1c1511d8962291288dc8110d513f3e0bd8fcf0cc544663bb87f29c3f15d43c6411582ae0452151cbd90546387a7b0c8c31ec2376a88bcbd90bdd413e47b904f11f5445606f8862a0670d24819511386921f8c47c50bb869242ea06cc0d922230904145510f867e42ea886c32d1bea23dc885c7df1a114426028800c995322741998ca897532ea40f04c7582be31d2816c3392059441e41890ed911243b2812c63d204a287a882c77308da3b8a302cb551fca18146465103803e16d2880c19f1771230652d88c0a1ff2bf481750fd8f82323287dc9e71ac943e640b90f8934b26945a550f9903a369287bca8115c51ea646787a91b1143d60d08e01177229a443250f3867a06cc2ad82b0a1e3095c1564d1981023462877cc6b1b6141a68348cb4a1db297c1228c90a1d717040f1832f05e143a65308a5f09a9417652f8aca8b17162c82e50e78c521ef43314b5784861624168465b8cb62d5c44d8b629897312c30b50e59696340a871cdc116c6226c3eac7d511f143864f28a908cb72d5c32d88faa1bf07c402e50dd8fd21d8a86dca7d1032116c86cca2503d503ce16981cb01e53a6674c863ca1af0cc4736845b03ca0bba86ac8af0ec52f165e282b70435434e11a8f0903f5434652e899b1599333e3dd8ccea19f279c3e28a46a19b18ac5058c98990318a450686eb159e320469f50cb85de1e7c17b480193ce1dd2050c0a1100143261a588de9cb30d2c72c50b9a1720ac2863c0590469431648f83909ff33fe43f150c39c762f646aa50c1876213da85eca45148e2b044f389e5215130263168bb88143028460440af94ba2a52050c4370141021647990bd113a06d40428cc7046a24740f18652810b02140488103015d42f619990bca17f09347868452a17b34244794fb194ba2b3244cc8991f6142ee3f688fa912f0ce45ab889d112e2d8c6c088faa173145c1354ed182c63b4279cc1631e710f4600583d1017a13dc3c684a3072142de3c68053082d40ae0b0902aa16b156c27281b3090942ce2ba85e305a6072411d50b194be2b1a857cbc11e620b32856c2f105ee147413450ab8b2a2b3a854cb4b18c22194853ca0f159542967888d3ea1472d2c6d88783048e36b2850ce7b172a06b284fc9e70f05427627885f0a13716cc2a550999d2605da84bc10318fd42560208662a013131480450938b66055c3c6509183660a9a847ce5b001a06c411e508d84aa03422dbc3c31cb516c62d885b708b53ad61b383ae8977077c25d8497148903de75a80f6a11715d46e489a7159d1bee52286fb0cc541c62af832b174241c42f74c7f864e31fa844c48708b5421e11e8e0b0f4a07ea842ce531d85420e1d28ec2a1032bf46be44c793d2131a83fc12502f5131e2638a46a0fb12c42ba85eea0f7078c00648ad914e22b43b150798b5217ba83bcc490c2d41d61988b2720e71af467d85a30cd935ee4f48a6114ba35ea838c32b096217a46ce822304ae0674153506f937a322a836c77d0fe541ae4848d46a0d32abc33150678c2e41966268782a0c70e1c0ae8ec2a07f0bdc28e82f0a03721945ef83629ddf376c5238dbb9b62313c6a34db58c5233626c8c87d19191d1634e86fe8df71e5c50f423795b6020473a8f810b82065a050cdb5046e1d1437d8d7f01422cac6c88b630faa227447c4d9191f623dc44b8df281431bec4008745046e35fc56d89b501422cc46dd81510b4e065c5708eab01fe3e0423883b3009a13ec761841508b236441e94dbb8df61d1411b88011afe2b6c6dd80ff08420eca6ddc6fb0e8a08dc4008d7f08422cfa050c745046e1bec4008d7f08460544050819698e321fc465496f83463b2414440e981d2218a37dc96f0df5303e1948196976b14841e9496f92de1d1411b833515b6017c638496fa03625ba050c435046e05447c080ff0216043c3a283b3070e2b6c05085b31d86364413649b5865e303c56d49b3834620dc147496f846e1d1481f8151032e0ca40ca805f1e6a26cc6dd88011dde25bc29e890f176a26d27c8c8291f2141865308acaa0bf26847a8505d94c22b3282dc37309ed41660cd819720af39d46f7505586922dea829c13520a309041684ba99752341a827c8931be5) (ReplayFast.packedGroup 6 0x10d42b5494d814220ec3e0d1bd119107660be91bd02fa10d422880a102fa0c3c0078af911061f0455082d3088210d40848c39039208fc4648cbb140629fc0ec894d0996274c0e681cb0f9a01dc2ec82230a0e119c7f291411bed253600485d503620cec1538e0b0a5212ce25885d883b332bc7498cbb14fe05f418788830f820b4c5508af9001e0904122824303b22ee46908d8316aa12cc24b85d915962b3c29e894d14d9360e25f85350bb107660be87c11542090c1228cb5155e32ec53f830f15f2220c1698c390072010c78681d91b06176429e87e49b0712fc33190fd1fc924e60038cd503620cec15447c182fa24e43e08441014205f41878883024a46fc26687e50012175457c8971197629fc2ec84350a7a042419d81908f8324e48df812502fa2be40078009061e02848e28cb1197632d46c68a7f155e110461c84350baa04240ca81910e7a0cec09d8135107616f43e090ed0a7a17641cd84b3097e360c8aa50ed8fca05f23e0c0a1107605f461c87c10f6a1d6c33f90ed0fc94716441817d15f20024003830f014225c446588c90f6620944198827107606c48e285d519aa0cec1588f090ad14716007913f0f061ed476951c38362002400385d519aa0cec84382b1054e11648e0c81504d546fe0be91bd8e3230e249cc17d187205f4265888315f20c3c38c80770f9a232c65d8cb5140629fc55784b9044617643f284670a7a24e28a0c247228146ee020804305a524e62968e7b172a24e277ec1cd039e36cc77e4c93992633f281ac53d0a6e14b408684531cf60e2c5be8b9512061a0435a86bb00363f9c0788223015240d220dc7470df501a6034841aa3731b8c37480410c7546de1218c8d1a4629ba8dac53d0a760cec8bd51b38a6e3f927c3c0d71b59024611f80911f0e0b3a8d8c9e9148d4176148812702521afc35d85fd0c0238bc6d6894f1b62399c505905c990b32ec42682d2897312e464251af963a1b328d6cba503bd46ae46287670d7d16d60d6897f22fa2e6c89f82d305a2090412185b503b246aa8bec59322f944fe094913ea35706b47718b951736091473d8593059e0b440eb913ea3530a2c14384670b69469e300866480c704a4031817aa20b151482586bf051e2a643009104a34b11fc0e34b9f8792149a000c00100062e7a1dfc0b9077d468e33f86ba973f2e7c2de824105160a1c8d0c53f0359467e44088c88a5f090c297519d88da0a3a28dcae50bf2146c57884f0a337103c3c6519980ce3f228cbc7b30f9e1f2c1a380971cc646560cd91938332442611e823b017a00ac88451918332065c0408cd4a31f346c66a8081029e06628c6c52917b2121c6bd518b8682065c07d8b92a313052471581072031460646188c70e0a1c643848309012e46026bdc77b152a35ec54c518795e232c46578e851d263e4454c8f19159d461626484bd04263d8a8c1c8391076158a8c0cd1b0332041c7154f6396aa0a2223ec7cf1ec629221acc4f30bf239ac11e804b22c212940fd847d06b114be297828aa2ff0d1c27985f6a2c70a2c8b1828ea2fb16347f2465985f6029c2fc83030abd0a3673d8865172a2ee434180db0d6e17f432c81ad0dca02cc146517b8e7a352209bc9a70b1621945dc81370d061ba28bcc88310fe1cf48bbc153033145ce1a39173173945d60d585a701fa45342f7914f054145ce08480fd054207a4006516f9bde05348b7516b868e157c08685ef032206ac2d08def029a45aa8b8c6d109ed45be0db90869f3711542528f9aa2db33540f1877ea2d706c4843409b8b5637240d9809b21e545a6231845f1531459e2f990f31b9145961a38e8ea2c711845aa4fd186061c646718ceb1b1a373475682870d7e3f4479742a19c1608ec3be847b0056071c15051618bf217dc289915f894a116a8aecb9d0bdd456e3dd8629141a308a8acc00d04ca078a8abc1e70ec545565aa83010511454e2c3858502a1454645485b105e934ee07e8d3aa29f078c16e800d021206428a6c151035613f407e810920f5452e0a982f4a293382c11d877d0fba1d8a8a3c2a703ca391238cc7190e4a02828a2c6290dc9450e086856b055945066d68c8d015a02dc3e085fd119a373c35b51398b0604fc168486b8aea160c43591389bff37fc409880f1cdd37fe1548dff1546206c7374fd190fa1ed44624f0f859e0b2c43e80ab1b5125566d289671e1d0efe4aa86971fa20efa89fc127177144f65858b0d128944ee7bf82f0a27337bc76151359b121ea45175125a24a44d47298417226f103c66951358a9605542238b9ca24b15641f4878d088e055269ac977120d2ed66e985f0871b44941a9838c924b05447298ec3082a25941e9892501820bd45da8196871b44941c6866d087e44d22c7cd351382163a89ac5a702a20cd4899849d093e3b0c20a84fd12ca2492638caf518e144ce2d383350bed44c64b986aca25f079c1188e1711e944b60ab800ca2570ce414a82f4a253067410d50d591524352892c38d087e0faa849c45908ae002c0ab83cd21260f8c20a50c58c86003283cc7ad03f119ae37f866b0e0539ce030806b1b59103620a83e319850fae2d38151066a17bc7558b1307d636742068e7309f9103626b84ef1b3a0cd40a885a7081a39ce29083a5082910360a882f512fa2d0c739804b176a06621f5c5a7066a3aac5898b230bde))) (q (q (ReplayFast.packedGroup 6 0x2ff46744d4793ce41946a3521387c2484648c8416969b17c47d683671a6a449c5008317004a070a098d1dd10e2374c4e38b4d1176105c44a8d9d081e07ac5da8131120d2d366e989c71176105c6ce840f176a241c5408b4d1739483e07180e523a6478a70cc2bb039626c44188e18950b270c5428b62a41b223c0e78acf214a0b4a905c83104ee210c4d882caa41326c411043f5a0860fd2903c0e523d5480e676884d1406338c7429043209626c4165920302e2481625e8218a40733b44268ce31d0a0b2c1698277111e2762900c369075d47fe0d08218a3fb073c3c151fb8c361b3a32dc73f0cb547e612685bd18ce1d6c3499106a3ef213469951f5878238828f9c9c703d547be4bb8de282f30394050844502f147965cc8a3e91431b4445d417981c6228406980e503ae09d48f781cb00c204a413e852901420bfc2198179157225dc69a838923e6388489383c3078219a46ce8cd30fa22bec10d8bb117563b5479889d105960b342ba8ac523c947ce6b08987138e1b445748891059a47c66bc8bd2a3df14a4050834b088a10cc8f68e211a6a0f0c8f34bfd9e220b2a450c52903ae039405080e301a622845fe834b23d6388422291ed89de0d9c7d685eea3d710cc0504bfd81ca028421980d501be36b406980e501c614a4450887123ae07342a1824d18ce028417f8e211a6a474c1c48d61130e271c3688ae922fa1c344488e4d17a63c443338d3f0ae22b344038a5d0d29228607280e301aa037c6d68eff189209f405082ff10e2475c4bb8d3507ca47ac0e68433078611140509127114219a4669872915f612f43e8821917fa2ec44f28d47155e3e8a8f5c0a108660f9469a80a1078611148f351e9909a33b28f3ce5b224d479658f85f0a3af14cc2a18fe483af038c07281d710e1472e29585351fc9381e1d786ad1c0e0da44a0800d1236367a0ebd1d323960394050872b01c60bfc580883d119232c474281d723ae2a644f291e2a3af03548e980e501421cac8e58b0105fe20f44648cbb140605d4071844717aa05cc2198cb50cce213406f852904ea14cc2a182d1059a476c6d9857510ca30cc2f78bb90b2e0d3c01a8043238e1b448eb41d781ca028421981d701ca028439591cb16020bfc41e88c9196a3b540508b010e5627428f1c97719a5478648c8d3497ab12c46ce84ef09e214043e78fc88c7318e45ea41d7a3a6038c072898703ae39e46e98d351fc20e246b08f43224e0f0c1f48e5b069e17ba8efcec323bb0e2469a51db85a2124c16651d9921e34d20ebc0e501421cac8e58b0105fe20f44648ead01be038c06a8989131e240c5a58bf30b7a0eec6748447025200d407280a1132a261c39591cb16020bfc41e88c9197621346588e8523a6038c0eb91d703960b4c1668abd04ea2a528ebc4ef23ae152c0ad8e5b001a0da48938d34a3af02842ac85f11a6a2ccc49a41d78aea3eb4169845d03ae21928eac9371a69474e07291cf888a02828e6cb191ba617c42948b9d144a362452c8a5b13c62a4a2aac55508b504b6097812d1395472e4408883137e039405080e3239647343e58445086602842238cb8a39b05d48e64cb99106374c65c51cd81ca038c06f80d5239e472c441887d10f221cc050872b05fe111c2228433055e374c8e688cd196232d46598e85155e2b7c65c866523a61dbc51e8a0903d62b8c5898a5b151d474e3c18c8d189a2ee468286170c6624246b24cb9910621cc65c51cf81ca038c8e5888310e6028417f8447088a10cc1578dd3239a473c65ccd1d069e32e28e8c53d10e1473e050872b205e1f2c65a8aaf02ea198a8e6c0a1160221c28e5c88110e602848e584451a6d472e44086411a6947266e98eaaa38f265444886ea8e2f1dc400f8ee28e1b1c5c38680a0a2af228c47a4db58c5636d2833c427087240e2767c7cd00ee1c642688b0704463b3c4654837906e007c00d828f050a20ac535c2430c0920de5aa8a6b106e20ac8334a6b85160a240d18617189239ec77f8e77188e02c45358c868e430c9c17a82f704b2455a27fc0a10e0a1c8438484ff02a64502862c6ff0e021a9486242f98c7e1d8a066c0cd05f13ed600586431f69471641c86bea37f025c7ab4f5399aa303a112c2250f1118860af8f5282b305643105147844a451a449c893109623ca3caca0d0f2a2b3a379c6f30dee0bc425282f4a37b0b74153517786522cfa8aacc8d1a45450619a8198a1fb2efc1294f5782a63d5a87cc17d068e45da876cafd206b2c141ab4fb9865a3ee4479884b0ec53ee6196885711e53b967728c3c8f83212c12c87c09ef30d248694d83903a43e456c8a2e95432a7c483494d90722bac46647e59f721c023e0c32d0551100e29e8de083b305f42208435021207643e08cbb14fe213418787e5153e100c2ec84cd1e05100e00485d50a5214f40d8833b03220a9c0928f7883b31f0465d8a7f140607640be830f099617642148441187210d43e68077021212e42018441086a30e438c8cb5155e028433186650c5617fc4ef8cbb140632c46e680a11caa20e481a440381421cf40aa81971e02065454f8947123a100a3e0c17d061e02844a684411872360c3e041d982fa0c3c57c888303b23cc46578aa11872360e38c87cd11952a860be830f15f2220c0ec8f31195e253405084410f8306c40038cd506761f0441288390562) (ReplayFast.packedGroup 6 0x399c82e8bf11e351e4e39482ff02f62e245c68b911e623844675879313a23c6c90e503b887e05f2747c45508f640ea186c9c30fde17e42fb835908f63eb2185cb231d1d0c165a88cd285ff0bec18682ff061609fc1829185054a487e21f8b30a43b263c6d84a9d824a04bc363430584fe0c2c17f8305061a0bec8648b3113862ca454e8857088a42d62af84ef23da17bc7d68a0121692a76185830d04fe0c1486482fb05fe157c0b281011f4a48742f18fad0366487c72d8387153a0c5a90fc305061609fc1868be9219148768648b31243717bc90cc44509dd05962af90f305623eb40d885ef09de16a40b291f4a42f1fb4907c4ef047a06c4907478f800a36b46298db10c762794506878f1479483e2778a331f5a482c88b837120714836312867aa417157c2f74d9f81a6039c6cf51ff909647fa8c2c445230947fe42b876297d3111459848aba1de1a5a3c9cc1b115647fc44782d105a609043c9879917d122ae60d91ff111e22aa903c63d0cc1480e42081a3050d47fe64688410bfa1afa8fcc7c70cc93c5664687c71e29477e01883aea3a7211454a47678ede1d9c51e427f886610bc0be403d807a09fa8c2c30b02f9434e41286bb10b541de506888f159d4196507848b1489418666290d29d131c348e34e19836a08f26cfc55f055934fe22a81bb1d7531763ae8c5c992f24743294c1b848a22241684c09941a48325fec0d30d752fc67498ce096db1484065826a944f28bc571469394122b8a309c81f04d515c62ba85871382105a098c70d132a04c2071c0e50142111c071427f9dfe2db403d41d79c06105a0b7c5790afe2192098c8910ae1038e0eb80e501a6038c8e9920702de09fc09846119812198213fd1dd069609fc2ef861109de47741d7808f23c222e2308d1dd06960fbc13f43e19daa0f842dbc417064b261c4e8427f89de47b471085b7075d05e64188843191905be0eb8131163e483c07280e323a6037c06a82ff04fe283444787bf039e05bc6d6812900c20c945e882d3059a164c0b88c97175605e46114325984e05e631891d482df09fc90787bf03ae04c458f888f141a039405080e310e22bec0b78bd11e222b7c69f8a4509922d348be906082df09fc0e781d702622c7c44780e501c6474c90382ff02de09dc16682cf024a04bc2ba86d123bd05be13f81cf241e1efc0eb8131163e223c3ac80e50142038c4388afb02f20bfc0b7817104862d3410e8bad17663a1468980af208d09fe07280a101c621c49078afb02f2037c06a827f1086279c30883250396073454c87c903460bfc6998d311796280c60d828904862d5464b8b4d08de242c30943258f92068c42180a105fe0c9403086931a662f2c501918504391a4e4f380a115f62a62192c7c90346279c4218afb064918463e481a313ce210c0508afb05fe36b403081cb064b086c1928bac84ff18440eb8131163e037c06a82ff144e2224122827f1b5a04a40e582cc84ff039407181d710e204c458f8a2714be0914444827f0c2202849078afb02f2037c06a82ff02de072c0e6824d18ce1a4c168858d22fa38644f48bc91a622a4a349ca5f048a2224050812f1b3e0b1469c8acd13121a4c6438d27209505be0eb8131163e483c0bc82ff059e0b342c6917d02de2d340d08e88944f09fc30881d702622c7c907920701ca038c43881790142037c06a82ff136232343c1913f177201848328a271a662f2c50182890432090c5a64a278f062ee46468bf113622bec05783bb17fa2d3410c8a270b262762832c171034245f41654b4d897a13247f24a2797662bec4ec8a99152a283c25e8b7513ca0dec630427f8c22075c0988b1f01ca02840718871241e2bec0bc80df01aa0bfc418827704fe26c46468783227e2ee490582cd00c2164c55f858d22fa2e642648219175a3a14548461183ae04c458f80e50142038c438920f15f6481c8e9817901be035417f8bcf17a23a1415b8a271b3e2d3444489b10f0618445dc8a5d015e0184548827f043628ec10c4d9f9d0a04bc094913f23f21e0c41880ae969b039406a80df02f2038c0eb8871241e289c7888d3f17a20adc5e78e8502622c7c0508afb240e474c17f8b4d13621e0c3088bb9131229740578061158e2a4413f8a350435289e5e78e8501422bec821461380e601845138612992f086c81881cb16a918465e882b705fe26c46468e770f062fc46248bb9077601845fe86111fca13248ff461197c22f4415b8f11089a164c50784bd16ea0dec1ae8fc91b621f444f28611192d2d365e78e85163e02844388afb209504c607280e312ee04c21fbcd9f03ed04c606980e323a6481c7df81311b3a179c1d491f48263481c07181d7219203940698871241e474c06f80d505fe40048328b9d0be22d342ba8fad0eca11741b38d351c42243c1fb840b123a1ab43e88131106209fc4d8821b17563cc40b9920a82630394050872901aa038c06f81d702f221c48e99207241e04c48648afb05fe41dc4e88989132a05cc397870110e6480c4f28a991a662134079521583960b4a901c0a10e52240c6d885bd189e072c30b82d31f462abc5e9507781ca028439480d501c6037c0eb817910e2474c903920f0262432457d82ff19c633949018e851c2204a454c8fa31dfe279483b506581c603948e992070b4238dc48391dd07d248425fec58d0486)) (q (ReplayFast.packedGroup 6 0x49427b407b820a0d2c0be833d168e20f417f872b011e374c6de8cb51daa32c46e68fad0bba00f41158b0709de01ec72d83af082647741c384070822003471086bb13a200ac33e8995062e25043358a0101ea40f203dc105069605f419e8b47107a0bfc395808f1ba636f46598adf195e3a4c65a8ed51976213433a8cb11d0a37347d6845d110615d41158b07015234d435f86bb1e9227444a08995131e059c34b811d18ce05ec1698b6f002e00e403d4167907a1d647c88a5f0a6639745658a8f146a42f208ece670d2e1834877408f807a041419e834b168e05f411584ef011e22e47298b9d0be22ccc0478f9909de023c45c83a71ca62e741c391dd1c4236844c089411f66256c05e811d02ce00ac4528e690fb608e40fd875d08b6280418b48a58ec2229451348b9875e250477a408f8712449c0478919117100f6082833d06962d1c41e817d04562c1c39584ef05fe0d9c7d6803d120a0e2449b902f197619d448c83ab0a96105c45d81250786116c703817a807b0d9c7d68105067a0d2c5a3883d045605f439584ef05fe241c20783a11282105420b8125138e1b445998dbd0be232c465d8cb50a52356c6c686750cce0a2c0bd8e890482004c01e4b4782fa40ec2198b4706ce3eb44ba83e5120e0e249084b47820a0d2c0be82af05fe1cac277903b0ac210cc5a38dbd196a2abc65d867519623734115887112ea1aec483867d121e24dc89387cb00c61d4c48c805f1e463f3a65cc83b10e12e7e368854a968f2c4c5da4a4f920616de507838a8b6b29cc4678d8910362884512845b1c8e149a115c17d087e08aa2c7cb011af908ae2c7875f020a05f42da8433163213bc6e981d1176a2e742ac8e53144a12bc1158fda8b6b334c082827f03a20d2c441858f0ec205f427782ff0b6e3eb42da8529173a2d1c729822b149612ba2dac27f020a163c3b085b71f5a0bfc1a5833d02fa1cac44181d1073232ec4268675196237346c6883d04fe103c48282ff1a6a25644ad86bf0a96105c0928e5302f6116c00b8b9f047e0a1c14587710a8616d22dbc27f081e241417f834b067a05f4395888303a20e6465a8ed509de11542ac83671c4234d44ac895d0b6e17c485b878d03f62de405e811d14aa06dc11c45b7869613bc527458f8b1e40ec0e8458f99a60bfc082834b067a05f4395858f11060e6465a8ed504fe13bc4828cb90a52151420785b71f5a0d9c69a895912ba3884527ca4f09ee0e1c57a872b1db227443a989951abd293e2088b79075d16de13f8105067a32e42a2840f0a5213bc2f885b706ce256471090b70f1a02f40068a4f036e0c5a2dbc105067a0d2c0be858f04fe32e4294854505fe1cac441839915ea16dc4ac854a8b6f103c65a8ed50b6e394c1c3845b1cd20da400680c512b62e7a734ce2112b602f41328b9e99730bfc082834b067a05f4395858f11060e6465d884d0cea32c47428d8d107a09fc57a838509de0a2c147823f168e39a47d6843f04fe103c17f8a951532296c3b9846d173e16d422d80131ca632e2734c19d1532278c21f8316968f0d2c19e872b073232ec33a8cb11d0a363441e8af509de17ac2ee8e69168e2962734c83d051e06743958e6920ff10fc5ce4e6989de394c2568bed0472103c02f8cb9a0fe10522c7c385020a0d2c0be833d09de0bfc58c87dd176a163c66989c11cd210fc65c4e698e560e646588e85107a2c044e0843f2399163e6e9858e8fbb10cc0be4399960220f446443858fba4372082c27f02090c361d780570617247c1c9410589de0bfc81d839915ca05f4186872b23e2017c77a8e5b01520f0c1c28d1d061639a42f791ed1f5a388422e82d7020204146de8cb1197636346e68e850cea0a4435f86bb00c605ec30085fd025e36b42de91a919ee31b412289f70d2e25445474e6982fa1cac17f855f173a177c41e8e531b7a105465d81251f1d0e168f8808f1dea017c277903b073205f4186872b05fe1f2c909855f173a177c2b08385166642040968e68a42747c477a84ef20760e640be830d0f96396c1e1805f0e562b9417f85ef23da374c7108f5d020204140618cbb196a20ec3a98f370cea2abc3688fcea3e30c3481d817d0f26484c81d84ef073205f418687930e560bfc68e830b14aa334c49a8883047a08ec0ce81c91ab617bc8f68575075e368469a895d070e10443a989711abe32ec4268e4c9ab714a42af883d1ab636f23c9ced909de0e641f085ef1ba62ccc1f7c9750d590f865ce8e5307de0eba186c4ef207605f4186879324264754391879309de40ec1cc817d061a484c3f6823d033a08ec90b8b29163e2b9417f884523e217bc2948b9d051e394c5e383e1075d47c60e484ef073205f457282ff0aea16847d68367075e1ab41c38411082625740fd87ab0cd626548f88e4ca427484c90ec3891281484e27783af06ce47b47d6921312811e4e277903b07320c340be8ae505fe017c77a8e5b011e1ca41e187930bde2e747298385082a261c092918582f641765c88ceb13a11e4e72d83c3015205f477a872900be2ca458f8ae505fe15d47d685df06ce3884080810516f2030c3c98b8b18b6338c031817b13a204bc4c38989131e2fc46d885ff0cc2189c37e88db0e052fc662a8dad0c02198433287bb0c791e4e422872905fe36346e682910d7e1aec30085fd0f2604a48d482450582) (ReplayFast.packedGroup 6 0x48a64828940a44f0da4912c4f11fed400e6d086c50e620ecc03f9002a4471f343928b0720d22922910c731022233fa909c15503311ffe54887ff14dd48460e58220a3e3054c2c181549f1b1f4482347459b421cc43a286ff0e023e3400651ed886202823a2cda10e6205243a251e7887a02827fbcb471a691fd605087f5086205523fac73101421fd421e91de8feb1b146d08731076601fc7fb426f8fea09ba8efc1110329218e00d8862a36f0d340cb51ab8e62066c7c0811b022146a63b9828ea34709143ff828aa1c72c5c87151938142110c21c834d0222065a8c4c049009e1b1a8c0c315107a343a5adcb5b19d5456667b89f692a7254c537514b909a0b3a877ca031a8131a61a082b08f0f087415b8b668d8b1cc48778c690f0e1b140ca4787a1de31a43988da10f0e1bf2634cda10e6234643388c68a1f7109c05050f5848a46da877d0ef014205542138976a1df0554050842d0d5920d641a8a9921bb2a3c85ec50914dd42ce6468f9ea11f068410e42b586820ad283dc38b19f12f4e5b48bd2a07b0e2c692482b848a20ac145501b833e43d27e8c7e50dfe190c320881b001a241c4af80d09d4f3a9c5674cf399e61ab2526ca4d1b111e1e3218f81032918de6d88b4b191a340c87d447f9c16421c25483ae87cf05540c843599c9606420f4c47f1fa20d1c1ac8ae502fa270c5918b1909e61e1c2f783e703d2406c4ca8713110640f431b8a551e1118de279835915ca05f44e18b231632220c1a387870bde0f9c389899503d2406c81e812520f6165421390370abe071c1818a330ebe32ec8a4884d0c6d41ee6f78e5323bd40f66428bd89fa30d1c1ac8ae502fa270c5918b1909e61e1c2f783e7132a1c4c4418fd0a03702247258fdf885a37ba0f4c359163205f41f3899513861c4c1a384f30f0e17bc4418b2315ca07a47e8c9d119d63ab45198e698872157a723c3470bde062c7e841e9868e17bc7258191054207a4642ce1d14650f9e1a384f30f0e17bc1ac8b191386220c591817d15ca321438c83e71c96391c4cb89d119d63ab45198e6903223f460f482a09cd30d1c0a781492312423c39887b310724602723ce4b068e17bc29481551c8e064441c80d322e60a840f48303146615cc65884590a2a363420a828f070e37460ce908683d30d1c88b81e919a90f9e1ac89c3190a1c641a384f30f0e17bc58c8b2302fa2b946e881550872220c1a3855f146632d476a89d106da0f9c1e185d50321391e3988f289ba310b40be4c8589e60d1c3f8809719091e1e0be8fad0f0e10b476c4c858e6e464c68d478782fa3eb4216878694670c0c1cc478786b23eb452a89c30e322c640be89970bbe15d44418b2315ca13cc1a38e4b047608f40e484a5033a116c28e8787075e00c41b88a331c5632fc0c8873101a603f408682d7001a274401a8fd094671c6409f8a33060632141cc4a33868e4034086874f126b1b24156478780ae24d41c9435989e60d1c8bf85f91f5a372428985c3094605f41ac87e9094e1e1c213855e940f04fc3744787868e45842fc8573085a392c1d783691fbd129e213856086b345fc7d684f3068e17e42898dc90b86129c8b0835914b21e1c5038fc31f7511fe279834708fe17e470c817c88ff374422a845709e60d1c572817d13862c6470c88830bde170c7348e4b22de06440cc8a551db21c14519823d060620f423f88c9075e32c465a83871b1a373476a8f810e9e391a734c4551632115c1a384f302fa38642f785c31386220c5728dd1087239a404480970baa01f46f7871901fa3dac1e18b7b08fe406c4e88ceb1d5a40f4412883d21e540f646188c90f660c0c75d82b11d2e1b2280dc987132a13dc3988fdb872224144c04e6988aa2c6422b85c31386220c0be8ae51ba21174279834722de06440cc916b01a60b5c08880fd02121c141818399001a32c465d8cb5006a37344268ed50d7639a43f8873721661b6c4e84e699962373435d86bf196a3b546c682910bfa18047a489d1131e36c44bf8dad035a02dc1434e4782aa392c0c8819914aa334c76c80d30e6208f44a58291033a1aec4e882870cd602dc34b898f21dd386622a8347173a10e42138e4b1d1d374622a84f3068e19b459185f8921727e46468cf688d7007c235890b20351da641d8769051e2f1c6c68eaf196246aa3b4c7690ee23742413c709104e468a4cfc681133e1ba212ec25d01f60ab2703c5fd1b6935f622180a095632ac420b4d5d814210f44384b9f912a37ca4b9c973173d356e19a914a973f241c49a8b6f814210e4438459f94ea167c6c447f58ec21d7c3fa4b47923e0eba51ac367144f0ebc48f89408ffb1ff43eb83330fc61d8c11e823b037207948ac8a0184c2116a3fec7d7066609643fe430b86160eba45cc333166213bc73685f68e5337346ae471d8e521c7405048a5924619423fec7e31c321d8a3ebc33303ce1f5c11d4703a3fe0aaa209cce313a10846108870308260eba347c23d047606dc83d466b8ffa2024143422b92b226020b3c8a504ca149a08ecbb90d1e2d2a082c2ff025201840bd40f5a16e105c00683891ca603144838b9d08b6256c293408f86ce3eb45cf407b9b12374c7a18ec3018e25a41e9403d82fa10cc21f8105067a0d2c5a3883d02fa1cac17f803d011e374c6de8cbb0cea01ec1c4912723ce017c1e1891902f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12b64f985c1065e0c2c25685b19ade382a256c385115208a417b85ab085216e2241cb0f1565071e4f985c1065e0f2c02d883b114e22c40e385b1047645247058d7705ee0bc43d987f1104220540ce847b090616ac11f8719063612b406982871b1a32c44668ae5160a2aca256c32f032612b439e45b1865e27cc2e08d6e837706ec11e41c78b62071c17a81e303ca280400648a7879627cc2e0832f114e366e0e38d6f83c6355c00648a78796016c41d89f30b820cbc6b7800d0d1e078c3d983850fe2382c4538719033a43ac17b823f1b42034c6ff831b15f2366c1434dff861601c46d1c42d0b4d368619781909adf27cc2e0832f1aaf03f40c84c9d916216c464e8cb98b62116c28b82f48d4f25743534c19907a32e2176cd8905da36924f9c10903560c2c4f98429181b2cb45fa4b15836e382a4f9c1090fd312b40d5456f851e0a240568252895b10b418543cb867604341858191079617046f7842903d10f2e19d810d03220c2c0d8823d1c160e143f783cb0ad639142a981e5094a157c58284ad088606c419d810d22f627744408dff0b0e07621e5c1b10676470c8de430b8422379a11cc95d0df9071e705823b0fd2071a108c4f51c960c2c6ab830b09ea392c10883af06d2334c6f7840f12b213da108c30b181a36841a48b151ade394c1c3821106d20d9c6f7800d120e116c1e5895912ba1e3428e80d08423368419d834905f613d460c8c0d1c963b64669894b081e388c71087251a6a25644ae8da3042215bc11c80330fd2187a108cdef001a06543c680d10e9e144c133881b0ec2084211cc4f519a6103c6d189591a6a1c947108e2312963b642b78239006607ec3ae861e8adf003c586819d036e15bc28085130f1a44940928881073232c465d8cb51b1a3a144268ed5051e0a2454a8a9913a2036c1228995132229bc68f8ca513e642fa6d0c4f5183230347258da11fda06441f38705024a37bc0a68369168e0ebc23f8ed91ca6104420481b1036e116c71083010a321c9469a8b030e9e1fbc11d81c903f634a42c38995112227448f482d29b4313d47258d5781fa0424006838707e20eba60cce4b065e06ac07e810d021200341c381e3075e382c11d877d2349303627a8e4b03d20d1c8ba430b89ea392c21881e9068e029c1858a5504750c2e0f181e5173a17bc736836706152f0e1a685f8918b0c544624aad8e360a423fac5fd0f8e068c60c4731930e265481584f687db0ebc1b483ed1aad1c964ba89068d8b413c6a988491be519262138dd28c273dc430946338bfe17f485946319ffa1ad22abc5571785184e2b48ab28a7f14fc302c1a1051d02ae1c588650eb619ac343910080b7028402d80ab08720442055c0a100b61cc4055815308862ab2055c0a100b6110c02d80ab16dd120658389728157046c055883d0682120215ac341001206c404481e905620ad45ec87610ebe1fcc78445898f961f340f440ab81561206050805b0e62065c21681548157046c0508b010902003c362872500b60bec1a083470f9a01dc4668cb1197632d47428a031daa2abc80484b90cca198c0558631039618cc10d81a30c2623fc48489d1151e10b454c850921d226ac13d88648157016c36280a10902003c08d8b0105f60d041a387cd00ee1c944668cbb140632cc56f8cb5155e199433186050c4e12e4804884d19623a146c68da10e622d54324878b10fa073c11082cd059e12c409285750fca1c0445b8b190be214a48b180ab000a2ee45c188650b120502324c0a11602192430988fd121218f454c8c5523ad19260d182890a8a475c62a91d90c79184e30b8c49189e39ec73b91d714c62a52302c4d11bb63a2c1108f4d1819120636280a102361c9402d86490c261fd4580883d0c0a1f2c24082fb066a0d1c817807709a232ec65a8cb31d16280c5578adf044241147a686650cc6376c606ca450396185c48a8e988c0b184c71587310c0a2ab619a81968c0b192408d87f5107a028458086131c561b14392805b1b421cc418181e90f9a01dc4668cb5155e198c31386fd0d3a003401a8195009a1cc46d086c50142046c392805b00ee1f34580883d0606233465a8aaf0cc6189c38088730dfa19f43f286651976280c25c9009109a32c46c68ead1f4210b445b91071d8613dc3c58575076230343028db305a22ab45c180ab02813e86050842d1f5d1fd636287f500b528c6216838c8feb02844a489728e8b1f3403b869ba0d2232a324c4810682184e050844300b512067158731032d09be15882a90a2e184a0a4c7c70346088a08dc05b0e62028421681552325016e39887f50292016c1a6922119fe046c7c041498fea1cc4087834119fd016e6d086c50e620284801814900b612040aa8dcb04de03fc2f2d2291f55120605084270291016e02d8cd284df1cc46e583871f01016e3fa84f10292400c8d58335068e36843628731120a1a6c7d0810b1f0205fc3a286fd00b619241d7848106e2115487d8ec31f4e17941378a309f43052480180a10e62179e2138dca82931b143fa900323560d1c3e6833505f602843928da10e6204446e591df024a38ac0a4800f06d2489c91280a10f9a0bec3928d3524562d1c44185ed0bc2179c4678fa11c41489e1b4800f024a21cc913922b81422c1c5248cb315be32d476a8cbb109a34d443889d1168e0ffc25891b101e5) (q (ReplayFast.packedGroup 6 0x356c1308153172524be3d987cb012e37fc73181991e6a17040a5802b125d453648d8a2e846708cc2ce8225066217bc2a6c42d09dd0fae0c88089071d08ce2ce8225023e0cc40a883eb0bde3aac27784f3166608cc21c83c08467167422c83311986105456883e303c60bda112c11f0b3a11641988517173a19b428a854d044a45340f1915b02a2330c20a82f507c608ca8adc22508b2109c5ce514d89fa25b62138150844b145c08f859d0662089427e915b02a1089608f83310b3a08942fb84ef0a2a11645ce81e312da054420650f98e7a43e24b6c331229a17da497c02f125e25b28adc3310b3a08942fb8459173a453621084ee9ab7022411683c6844b116433680a110da2e74077811f0a9a2bf441e85170a5213fc2ce83310bd22c748cb8e4f118632c465a8caf1b9a3a143338e930d7e2a642fd89e3229a456c0a98d5b0e7a13f44568199045e08928adc77b20862c7405080ef134e108471783fd1e7e37a28a6c5150a2e167422c833102a2330c20a84fd136e276c0f183911c9606622a6c11f08ae1534875cb2d21d5153622c8515173a047c2a6842702a61b44661454d88b22e7428b811f0b3a0cc4213843902a2392c5cb819909fa078c7c0874f1db1047e2a68c430b3a0cc422c811f17b245343b4514fa1da40ba89dcdcd1d0a1afc54789e50c291da627785ee823f153421f811e846713bc2ce833117f217bc599851515a2330a08fc83b0632153407384ff0b3a1404198811f001e41d42a2914d09de17bc2fb851515ca2cb458e84250e5221fc4648769196236346e68e85051e0a2c35d8827153202dc12989e9177608cc0d6472982c626f4661411f8a9a047c41d831901ce44ec27f859d0662453427785ef0bee14545728729084a0452394c2f509fa21cc0f188c9001a32c439480d0a29b10dc2a64e319c62094a2a6c54d00e1331615682a7101e3a5c66251499dc231ba6d4c67f0d0636a22a6c59d0662153490d509783ce330484b51479f4a0af289dc3310b3a145c2f784ef086e167419885170bde13bc897c44500e1449621b84eea22b2cc42fb5109887e45720ddc7630fc606ea882c45b04c2098c72d87fca12f07940f18bd9212d44061b18bdd18cd43fe2d385ee876f15445948339076d2a0e559895b150543ee7ac82f7018a09a27b8c9cd12b21e324e4c27f139131fe10e8223007207822b4c1e703ca078c7b8856919aa31fa876c6810d753b7676e8e6ea1d707a4736917e8a47148c71050d79cc6398285dc9a71b8542d6729845a906f0bf441b428d82460a32383c8452209135614381a30516119c26a412382361c1c050411f823e002409148a7826a229a0b3c45902cd3f3e38e8fce924b249422d50a995ce42a23c7cae70f1d2fc608d8bf0a1672bec8f243f595ce0fd241ac7571069424e19e90b49ec346342b14d7b95ce35ea640cafd1ec10c9e4458c8086170c9c1854c0d88b23032845cae911511a6e38c869a8e8b1c643a2506996024602823c32f229d40be57390469ca30c3c7284ccb865e4532024c049199532264188c8881e70bf4079502d868a485a2dacb0f0b69360e3b08d829a8f24246a35023866644ba801d08b1f591cc6193873089db266427647f590821fd2519c5b1146520ae181882a9ffb15148e94165867a05921ccc5b107313a260978e889a7f1d7469f4f178f423c5a031c71d00c515c62c18570815f2ba40574fc39116456a7cdc49b1f353e8e18891149f431c6487f4c718b6231c27c8c33322750f4648283d09edb2bac7c849b3862a26ca79cc71d1f453c262c390229da3046c3324dbd8b6236f275ec719205d393617f8e4c945b1d84516459f9626167a74cc54d23e92a1654288589cb32de48844e078e6e463a6ffc737237d36863a490ba85472c7c816429b85360a8a6cdcb1f1cb1346e4e58f38912f272c76847358e7e225a310c7350c412a8e39b8d1a846f1d0411b44ab841a12aa07ccafd01f11fa62d887e889ff16c427f493d960243b2395c03123491c4e2928aa282371c7408d45b18e561c4a270c5371d790dbe2ff8664861709548a384fc838f3c041b781c700fa175418584e1031e06142d8842d08860f0c0f48bf91632169c84987111986482c2f784150dda15645ce84a9127a435a6b7c9871332355e1e1878c927b432c3ae8fc28e63079412a84fc8e37265c39845b1861616c422189c28e230bdc3c6841503ca0f8a2d8c4e1038e0dbc2d8818f0616110c05344ed930e265427644e18616110c27044ed9c061e32270c1e91e810dbe0e385d500fa0224185893d09e613b4270842906dd046e38c871b0e22046a1e3c5c109f90dbe1e38def181a08341b78f6a981b02541e5c3e30f19071e78081c7079613ca500c34920aa27ce7b68198914f036c34186e90dce1adc4438e068fe3206c13241c78616071c0f4871f88863c02389c7130e3e016a3f4c7190b751c3e2c1813f05a516c60f483cb88860c2a0e3c32f038e1fbc70d81e31a760f2c256c74d03350f2e0e387ef1c36078c69d87e8838f0cbc1e589f30b82366c4f985c1065e16c40e389f30b820cbc25688a70fe236840888de10e9e3d02256c19d038e12b443f89f30b820cbc1e5883d15d6355c34787b30fe21c3c6d088c301a632c465a8d8d1daa22a4606831b0a7a0a3a454c99513a112b64f985c1065e12b4453cd570d1d) (ReplayFast.packedGroup 6 0xcc42f7857308f6089c11e42dd845e295415e811f0b522fda15ec22f038e169c21383568537047c2d48331053639b40d9855b057a1dfc2ea80fb1ef90af60f182df19aa0a9a117c2dd06f20af4131822f023e16a41988b330bed0b761bc83c7012e02242e0822f1c960b7415e811f0b520cc42f784391e8215643a78c9c878f0af408f85a9066217bc1e3822f066210344b68198881b0cc408f85a904c60f1c15e829b0ae611ec11e8e0b08f20b7411783790bee2ccc213843903ce2d1c33b8d730fe61d3c914875f1162272c87b43c785ba0de4117811f0b520cc47a08b9d22e607940c8823b1172054a1bcc2bd023e16a419883790bee17bc1e38f41173a23ac0f28e1a878f098c15e829b023e16a419885f70bde0de42b9847b047a23ac0cc8d5b02a10de61bc81e5045e02242e08e4b00fa175415e840c86f302242e082bd023e16a419882f706f2236c2fb437981120cc415e85d5078e02fc79a42dd936a016c15e811f0b520cc416e909706f2382c11d81b503621a3c2e087630e42432c4574379811215a42ea42dd857a098c117811f0b520cc41bc82dd0112175403e8e4b0b821de40f2840d885a103421c83c28ef313f417b80cb085a44cc6618b3315a10de607f8f8103c6052c74042dd845e047c2d48331032206ac2e08427085a0da47fb42bd8ef21c14198811f0b5239b415e845d0b4e08bc2d589970aea098c57d82dd0322034c8b68aeb108a2c543a4873b0fae06ec3fd89d119c633846728dcd1d261aec35f8aad0d0217f475b8e2f1b6a2b244458c6121d20de448b4b1584c608bc2d585a71666109c5fa4aeb884e044249fcdad23ad1de6198811f0b5239b415e82dd03310bae7fc88fa85bb08bc6d18e4a857b05142ea82bc845f047c2d483310ef216ac73685a705ba1d3479a822f16f20af2117ce6d023e16a45988bc308f61d3479a833122822e4c05f822f1f2239aa117c2eb045e23e23bcc11f0b520cc42fb8b31163a0b7449f87791cc524fe0a8829b0662047c2d485ef04c6450479a8f41172601f47258573018211542064779823e16a419885f7163a2cc416e8151232e13fc05085ef230614a4572829b04c61cf44ed887f19863b0c4618373196232bc742877b0ef207247e183f5134243323bcc4fd2196032c2ea823a85bb047c2d49197014213fc131807105ba0a6c2ba8e6d08ba1de40a9873d23151de641c8aeb10fe269c4618cb1195e37347428e930b16370c566893f141a282c5078a5d0d7e2194874860916950a6e08f85a9066217bc88b829b0ef2079449c83c6927f269c41c8aeb1b86283450783db13b10b7613180a10a8a03bc16e47e38186357a16ec263014220e408f85a9232e2bac27f83310842392c87c9179134e230c6588cb51b9a3a1433390ed230e0ff42c886eb13b218d46bd426385ba2c9c1c6842704c51c464a88a6c8d1f06c412c83c68ad309541e342638fc61c4416e8b27071a2c8c131811f0b520cc42b085ef1cda1a3c2b487fd0efd1a3e7a087fd057a064469d80fd03c61a3c705877d11721cdc45687f311a31d8485648b98e9e19da3fec42d1c951f8e43882dd164e109c1c6471185ba2c9c381c43307190ede41088191eb10b9e0d9877f047a079c16f83850fb6446415542dd866241ca15ec2e7162a1702131c3311652098c33685a30d79098e5948cfa846319ec116c91d1a6906e642286bb0d062ee46d6886523ae24fa08fc1b90b3a0cc408f8bf5224a17da08fc1b9023e167422c8331166208b42779108845b047c5988445037108961e08c0c837306e408f83310462089459888db03323d04113c4391c9508960dc859d0662089415e84fc844b098c08f82311efe0a544518d09037208942ce83311d5645fc2fb852915ce08b4113819903221c14468874d0e86034c845884519c6373474286bb0d5e1afa131c11f076d08c6198859d03720bd408f826308ae09842ea87fd0fc61c0c27782f703c6148421687108373089408f83310462098413185210a2e0b743f188b902a217042ea81b91f8208d439584ef0056108471047038e9a350a08bc11700623882174c4ef22b90af628b8cfa8463047c2ce833105d23dfc7ac82310bee1c0c17482bd08b22e745f48150936b1d0c4da4be98662167408f8f7f1eb208c46ad42e988b20af45ce811f0b3a0cc445c815105d22fa46adc5f7084e2cc2662cb630e8623ca174cd0905d206e25f4c11f066213bc2f488f9125f10b43a648b988b20af45ce811f08ae24bc21b88b8925f116483f82bc8e07047c22c82bd243e2e720dcc1450b8217540dc8234857b047c2ce8331057a17bc7558be909dd0af608f859d066205442f78eab09de08a62168b30844b047c2ce845906622f6412b8225135e0bd40f391ff0e060ab411382291cb10896684889d036a1c0a08fc59d08b20cc408f822517b2095c11985c1078e0bd40f1856919aa331484b4233820e0af2112c11f09fe167428084570662089411980a121d620ec83a85ef1d562bf42588b1d125e356c43f88c3196232bc6598e851902373456f914f21ae433c88e8ccf148e282c5078e2718c22e646438f6d04ea209a8a7c233023e41d422b90eb15fa0cc42ce82250bde24bc27f80a110763aac58e8d5b10fe230c6598adf196237342588e850a8a03bc7b6914e9ab716741988225023e08cc2f7873d21f2))) (q (q (ReplayFast.packedGroup 6 0x9ac15541b7807a392c02481e9068e382c11d81b720da3eb422d87a31dad179601e8e4b009207a41a3835903321d3c08880ff1f020e1c4a0922912323eaa000c3e1009200f48b2817d068e0cc40488b2915ca07a44c38989132a263c0aa83590002043407d8cd509770e1c2f24001807a0d1c0aa835901a6392c909805b009216242d88303107636ac6588d8d1b9a1afc35d8aad0bfa18045a58db112062e6c6358c070892000434b882b234219aa1f0c049007a45940be83470662392c0488b29110616c457284ff07c20c0c41d88c9196a3b544e889950e6e484a1f0c03d0662392c12f83470092158c8e1920f1bde0e1633b819886630124048803d22ca2ca40be8ae504be0d1c1f085ef1f5a1684198809709fe45bc0c881990e6e0e1421c810c870b265444185b1060617ca198c25f007a0d1c1f085ef0b423eb42ba804922ca05f40f480911652220c2d88ae50b120e141988303119632c465d8caf196637344268e9315be1a3c8b781910332034c088883b0e9e3d2455684bb131e3d3a25dcb4b1b622e945c384ba8d1f220c2d88303119632d45578cbb109a017c04485d50d3637bc05480fd032e1c94438868f121e0dbc3a789891b6246ec5f8433184be00f41a385ef1f5a45940d9916b0662175225dc30307ce34ec01a86af039212ec705878b20da08ea357c2cf05a609040a043e1809205f421c8560879715442cd85ee84bf00f42d484ef09b2097c04485d500fa0f842cd8def079a0f2c20a43e189de089e216822684bf0f846f083e109de097c594842d2191097e2778049007a07a40488aef07c2097c2d4850109620d1c2d8830311061abc02d8cbf10761cdc4648589196232cc2168d8d1b9a2b7c1f3911d148e034c5058a0f1e922ab45a5886508d24672357c0490122220c12f8303007a07a457783e1132a1a3e2d888710be7274441d8eb289ff1d0479444f3807a1cec4d1425f89de01240be843909de012401e825f02fa16a42a88347021a064427982331fbd13ce01e83470a3a2a9c35e425f8b52154427284ef007a012412f84f316da0f840868e2118d200c41c744f3807a0d1c8a183e189de0e161bc804884bf16a42778049007a0d1c12f914306f310e40be4091917a00f6024817d0122038c222803c867b259c37c42e784860a1212dc129024e36b2048c04904fe0f84279833d009205f41bc804904b60f8419e817d09e613fc17382a51632220c01e80d301220e1417f85751f5a177c2f944ff96022bd46e984fe8be706cc3478e6b054e32ec0e4823f229513fe2b18b230be50f8619e804902fa0f8427f86af243215a2357c7dd0091167e504859e87c301240be843f07c201240be833d2432482a1f0c04904fe096c0be8091067a3eb42cd84e50ab610fc1f088de8d1f06cc2ad84e5067a096c75c804902fa0bfc6de8f5d104a1ecc8798f731d0d0f8659981b3066209ac1558aa5088a0c5a198caa71ee5024619e825b1d7201240be82ff0ec20cc458383e104fe220c34785751f5a1684272855b03663aec3d9829b1eba32ec21f884d11be2ccc4288f7301220aaa347c049067a1a3c2d4837902f91a3e024825b07c209fc198833d02fa153c3478b33087e237a347c25f04fe29dc293843f07810f861f08049243205f21f0c33d04b601241f08b1309fe157c173803d01a617bc2d28dc90136213c87945699ba6482a27fd03b009111e6092812d1d850f86024817d08f2213c21f83e088f301240be833d088a012401e80e701190cc619884f30ec20cf4024817d06f201240be827f09e60cf42d08fad17b206cc75d85f914a211147bb803c881b2c8c46e4331809205f4222833087c30cf42af811922cd09462c68250878f3b0c0638416869727247ad4331809205f4427803d01a609fc21f816484b7012413f833100920b9c01e80e301a613bc1a582a51bf62cc412d88e121e605947d6911708b2394c914894112322ac212dc34b00920b9c01e80e3054a2ca46fd80d309de483c72d83c70b423eb412d8d3f10b6039c84943c786960124173803d01c60a9459884ef06f310fc905433180920b9c01e80e31dea09fc81642e7888a089e0be8048823f0a1c299825280930124113811f0b520cc4219843f088a0af42d38e5305ce0124113844508660cc408f85a9035a10fc1f042e79cb6055c16fc3c308290b7618c9080857b10fc5ce81ac84c7252c35641ad886643fa024c071044e10dc0508263023e16a416f8bf9166220e427f8b1d0662169c2f78529044e039c1ab80f900920c642b9845d08f60af43d9900f196236346e68e85051e0a2c35f86bb2086412c7fe801f035a02dc5308e30857b21b441c823d1cd6396c77a81c902ae3e846588caf1b1a3734742828b0d7e1aec383823f0d5e3f0c45682f480930b7c2d3811f0b520cc402482bd1cb6055c16e404985be0cc408f85a90b4e17bc5ec8e5320de07945fc8b1d1662432c0ab8e5b00910b7e2128226852736346e68e85051e1afc8218a9908da440a024c11f0b520cc416f877f1c1639b40d885ef001a0a4c02484fc85bf0d5c08f85a90662079422d8bd9222e0b9c14d8de885bb047c2d483310e62445a15ec23d047606cc0f2845a85371d84814422f9b9a3a1435d8291151e25444554227823e16a4198822f057a089c59685f6844f0b7415e822f038e098c14d811f0b52) (ReplayFast.packedGroup 6 0x1d3c0c54053806200f46cd85b1000201240f48afb068e014c69d810d05ae05340cc80b90703274473883528663374c4e5833080a700f41a3819b00a606421a9c30315f628cc75e88810e6d014e029835301720004018803d1b3616c402481e915f605544408c8486a700f40188001068e15a42af810d0b5213bc26c84e507820fac4e383528173014c0188dd3007a366c0008347130e0cc43a780970f2602e42b4810d0b5213640c88353917605347ed40b9807a00c46cd80531ba6261c198874f012e01244408001107216c41a380b91466049436d8cb1032237345fe4331807a0d1c0aa878d07820f0c2d485d50bde45cc1f340b9809200c401e8d9b000228cc6598adf19623a144c380531072374c0f48afb068e26444c580b913ca1dec547852914b617bc25885a909ca28fc1e08527141213b406287f115c502e60248031007a366c0008a3319662b7c65d884d19623a146e683031072374c2d881e915f60d1c5a58d21186a02e4122824314de2a54547852904ea150c4f385ef0d76219471384b10f6e059650a8a44817300c40008049007a07a457d82d123b6165c299822680a700c401e8d9b0b62000402481e915f60d1c02d84ff1102162402980b9197632d4659884d0cce2b7c0b28303031626444c58331096216a42778ddb0a02131c5a582ab23b62192198c03d00b6062c4c58991009200c46cd8303000220f405c8cbb109a32c47428053068e07a44408dd315f617bc8ae8529061b121c11342ab9b6231ac12082450d2a451431b422795322a544f489e516962194121850d05a1062e05c8cb51daa012401e81e90062366c2d8825f0001059601e81110d92059205cc03d0062366c024834709fe162402d8881022216c400081e915f628cc461882502c9014e01e8031068e044409281910baa0f0c7d940318002012401e81e9068e089c05c88df16660a6c3a18049007a07a40008347044e02e446f8b3305361d244728053132a22440188afb13a2338c6708ce51b9a3b847498e1103160aac0698d3b021a00d44228f231cca18ac83b8fc3058a471a155ce851b9a00f4000804903d20d1c0b28191108a04946f786eb0dd2003c31686290d0619fc6d48dfd1cca279c3e2904304fa1dd20c5cdcd00922244000803d03d2017c2ea818b0152059442282a102760aac37186630cc219fc3dd8dfc855704ec4228dcd0daa18a48838dfd0d690a8637586e90c5a18a433f8dfd1cca199407587c51b510a6e5bd8a0101fa175205cc053132a01244488031000200f40f48afb0b2a02e412ecacd1af234f205cc049007a07a4000803100a6265405c8d3d1daa097a05cc001009200f40f48053132a2bec01880b91dc2097205cc049007a07a402989951122000457d90ab141e282c2ca8a5d14c200c4113842d027e1bac37480b9008a2fec12ecce113a102e60008a5f009200f40f48a5d00a626544488afb21563c64505859520ee00c42168e4b09de315c481875b04be338c676884d04ba18ec301890d06aa289a022cb5317e602e42028045070102e605c83bc84bf2bec4e8425d807a01240f4800100a6089c2168e4b09de04fc2ca8891068e00d431680431a760b4c0cd874916661962113c427009200f41a3822716f610e42778e4b033205346f7802d005611fa11ec03d068e2dec8c5814d19a9089e21c803d00020d1c02484ef1c96089c15288bf17da17dc7478e38844f00f472584ef0002014c4ca8031009207a457d8347166623ac3a48743241e08ec07788450a8a07244e88ce319c237347428fc31dee39944ec862b14160dec64c409189de00f40008347047a0122029c001009200f40f48347012213bc7258053044e484c39d8b33047b0a9445f85f71c32144c2b94227884e014e0488001007a00c402481e915f60d1c65f873b00a62ccc65a8fbf1daa07ee4cb89d081230004024803d03d20d1c21c8cbf0e762ccc21688de80a700f402d800100921cdc39d8589110620e44614031807a1c1408d85b1012e1fb40298031087232fa018c705007a046c04b85b10fda014c385842d0061014e01e834709de4652018c03d068e3ca2000c031044e0002018c25f007a0d1c01886bd06a617ba018c2a1053600f4725800104be024402483470062158c70391c30bea014c476823b0fb607ec2e184a3075e19dc1b8900c83f7214412e851d0a3e0ab441186a7021d014e018856304be00f402491c31f76392c0008091068e12942e1830d08ae14741b88aa7228500c6000809100920a840be829b007a392c12f834700a612942e18457061a00c411e908700a20e12018c0310e561d740fd837100a20fc40c840539c96382c11d87e70cee1cac0cc819b075e109c0298d3a854300f4725800104be0d1c0248b2909e62f0c2fb8fbb0aba19b47cd9161206e0a840c8429b807a0244024800104be07a41a3817d0b622c1c4418589132e0a6c2a885ef0a3a27446758ead1196230c1818825084e450a14dc049007a07a40be80010122265c58385b113a20004048804902fa00f42c4888303d22c1c2d88e4b04be0d1c6758ead11960c0c2b185ef2386170c22a84a3075e0dc4806810d10e206443a78e2a8003097c0488049007a07a41a3916515ca05f459485b111060f2c1988e4b07c2162400089d119d63ab446588c3060620942b1920f0bde0a6c7d681b31ee6)) (q (ReplayFast.packedGroup 6 0x10e41f083091a6a274473883bc89cb3bb42168f9489b30d541c244a5888a08e2251c9151ec911563e787cd1e5510163e787cd12661c941f8cf9508723bb21f5c991131636c21f0c5a70656482a1e7c6d1191503d61b483671f5a1b44047840901e90406080855f0786056c0478e2087972c645da43bd90fe25c21d0cdf5221a1f4c8ff4381862240c21bcc14106f2070a186c0ed01ba36b2133c3091b79070e0e182398682381a0e1c09902821cdc02d800101de0c347158199032a0bec19a834d024205f441d85b10186030476c86ad084e1f3c58386d11f66252c86288cd0dfa08e427b878d196232d4659863f074217747d68d8d1b9a3b5456f88b708ba14bc35f89d10ebe099c0e18d5886a7067c335430d8132050439b8de9061a00b42f3430d828237a404c8737061a0d342139212861b000404c8ed90f9e0c5402d883b001e05040778737084e2c1c2d881552426372c4668335005e00ac6588cb5196636346e68ed515be1afc35d867d0caa1ab47a489d10da21bfc11c9067061a3eb422d83cf0f190c36077883b00020c54297845d04ce278c3b78909090a1854294866d189203647a38c650d2d099e3e78a47147a12f4488838b19be240c4d58609116e1fec7c142398bc2420a0a0c73700b6000419882fb066a0d041a6817d107616c41a98b070f9e23346588cbb196a3a144268ed5028208e41338195024a38ac1c08369126e1ab418686f70dea257c4ad89d11c42265c2f585dd119d0c364a5895f0e4a257411589d11c421be44c98529173a21cc186439b8ab20e164af8e2087030cc419a817d085a0502133c42d013108e6198834d00b61cdc19a8353000205fc0c480fd021234ec3218267070226fc32182391f69099e3b0875f0fee48320a0c331069a0bec02d834110761cdc19a817d06a62c1c2d880010f9e233465d884d140632bc0aa81411b9603f40848d3b0c86099c1c086d10fc90e0604e88b70eba1e7c90642679396374c85b840f1f6905060aa87cf00b620ec17d805f0312026468c84d101520f0c7a6822104463f240e5819f0a02090c70080050ff621e45c1826702820344168867d0a1a321a1a9c331066a05f476c842d1bc624cc76c873702aa1b4420784f70f1a16841c8864304710d1e2d08415093a17da198caa30e6e30440848d191c560662181c64303f10ba619a80010b622dfc58088391186233443f83151bb908160be842d009305f42138048834b043c3a0819a8093081404c804902fa26642d883410002157c086851b03361d041748ed90b2a0c24440813f0f9e29246048cb1197632d4657884d0cce3a4c16982d10dd61ba44cf81e9159a42ac0e5850f016e282c7a2893b1b4e20cc4f5860f034a1dd2174c17d1332000418488810b623ba46ee42d7839e32ec5018cb11b9a1f3c1848f4d05c6086c2648fe70d7d0b564f38834840b01240be899900020c2444085b106821f3401e855f0a3606de70e88ca809305f44cc8049027e0d04000842d00fe3f6404583b30132335444885950246109c2af81b703162b9459487d1056a36fc3a188e5055a274411f8ced19c233944268ee115be0b5416881e9133e081481742b5818a031c15682a71c42215c155c367038908f658f865a83d319fc44386e8809301243a6842700921d344cc87490e861c1409f83410002157c0868191206e24bc7ec88910b2a062c57781b71652239415689d1047e33b46708ce5109a3b8456f82d105aa267c37482050cfe3e320dbc55f000231ec7558d9d09c612ac28e8857038a0a9a0c5c4f113862f0a029d1ff10ae216c3e9805311f1024608390370325014e3d3920c80930d040cd810d007b109c0be4001809200040be403195be40ba000c053084e06dc0008053031615140188049007a07a457d83471ba610e404884ef1c962c7c2f785b1107a0c0c4408e19073215cc6588cbb196a32cc22c8e85109a199c76a8adf0ef608f427f85e50b12274409289911316089c15591da847b15146c680d901de0a4c14780351ba106de0c580530062000401e83470092109c21c8dd3139605542778e4b0f1a17bc74785150ae5062e0c5823d0062374c01e8053068e06dc0aa843909de391c1ac429f95f62a3c6b88a5b0d2506de0248031007a062c7068b1f1ba6014c1a3829f09fe043c21c84ef1c96483c1ac85ef1bde153c15a81b70f4a330214fc0310316383458f823d00a61d3c21c803d012e08f41a38677241d062e213805281732e6452384c707360e2c33285fd0eb5026e446829e80a700c401e804900a6026c65f80b9021a462c80c9037031502e601e809b197e01240188d9b110200045198cb51daa014c01e809b197e26640188d9b0b620004024825f03d1026e0298031007a366c2d88001009207a457d809b00b6266405c883d070102e601e809b0e8200c402481e9068e157c05c84ef1c9617bc0d9ca351b9102e621680528137014c01880b90a9a00f4086855f1b3600041a385ef0b4a026a05cc0b9006200f46cd80011072014c2d8804903d22bec1a3830306a632c465d8cb51d0a213476a89d1080226644c68993085a1cdc2778a351b9217bc1748529090e1dec82182271f3e21e46c8418b807a04342af8347018a031c15381b31b920e3c3b440b9807a1ff4029c031007a366c1a38dd30662014c04480970baa37bc07e8d6f16f6) (ReplayFast.packedGroup 6 0x44cc5ec849d068e3b0c4b28f6e8e0f10e4365c5a70002482c6a684db0c8b095c5a18094896702845808001073201dc08d8445087210b402d83350b4e0544259864517620adc76a8aaf1966198c52486dd13a1191626880a1160201dc08d82230442072417b8873149211f43a28cb519661e5c24b862d155e2b7c0f086651bb6433c5d1801f189512ce58080010732046c4968b19132a387463842bd832e066c0138dee83e702840f984470d920af46bf8720857b0af44e38b63113607cc364884710b20284221843d1fda25dc69a88e914510af60f9885b0602016c0508859160614f436586c916c6161c4ca82bd11c6191408d843d1a6a1a2c22184b31ebd1a2e6bc8c408c8b02846be80990cf6191421e8d34857b110c7f641f38d922d8c3c5885910b6209405081f300b60d343958fed032e066c0928def028e017c68c800f0d162ba415e468b8002374c58f90e31e5a3aac5168b9c857b028408d800105fa265444889d119c633846728d8d1d0a3b847088adf238e1ba4315862d057a1b0c3e884d11da23bbc523868b1a8d1b0e4e1892c857b02842a280d9209602bc7e241f390b62d8c42c884710a61b2436181f301c6000418880a1087e111474c89771a6a2a048008cd30d5a246448e8afb0e3a1c1c15e88d311aa3efa15ec6f9153a26548c241f3814234242d38339087e111474c8d9d21f607cc15e472b86721d0c390c151032d1c1e6e98b1f0f511bde145828f1e8e41021f8c95919e6378a1dec72d00b61b3c7ad86190c36248c4e483bc86470fc402d431f863e0c8c00046f59312263c5a546bd9442288c32846af87860e9c27b46a78aca0e1234ac387226e13da2ebd13d00010c661478289015a142c4028ec885bb2c8c84e40df9632427206acaab119900fe41e83191d72035401f8001160a23346588d8d000214f40b9828e81ab20f418c8eb9056e32cc2c788cd05ba40d201fc83d06323ae410d803f058e0ae46c788c4807f0c6410d803f0446123441e8eb90bae037c07280d51b5a0934050800523ae2eec580858f174632c40f08d8d1d0a1d641448ec70add175e18c821b0446123441e8eb90d2a3634658858f119a0b742eb83568d2b00fc143828f016614cc2a191d71d922e9c3ac81e08573038c15c8286880b2c34202448196021202348cfe70ee23c2a347d00909720e2a320c641145d19de44f834d00b61cec47c88f70cee385c78b87a314e2369233bc77700b600041bc886f0ec2204c40887f91b4a1bfc37c8a211f8d0ede7ac83b70a4a43ea32dc5330cb3090c145465585960b3c09d888d1c0113161a685f6897f223438686e885d72c946548e1705d5118e57c85852175117e4488a0685d337bc1ac415982b2130c26082e9089f111c21e81c685d3056425f84c31bcd0566231845f08ba12c400084c9098a113c73686551bce000425288390b622c0454c8d311d5a230c466887305f60c7c18a8ddd05d217bc727815302b20a5c1d981908cab39b42fac9c315c1113e00084c50992118c22f8461089e117425885f50caa270c32c8fad0bee37ec17d834d01ca0a3c5e38bc91cfe3abc6988de70e4645a454b81050d7e1aec5748a5b12a2201c7098a6f025e1a0c690817b002e2ee232cc001098a13246f384b10002132432a89c3098a19641a685f708ba37242fa8ae9132e45a46978ed513a2046c38581c28cab000426484c50bea12940be83090b62195232cc001099213143074655960223346cc91688c1f10cc6f345f5904a20e442289c3068a0a9413f89c3068a0a94024873b209d17ce2ff890c8bd72b344888aca8bcf0cd47148d930cd9179619590c28b8b01bc8d3424b8eae27e46778c471dfe39ec5328691049632421c8cd89216e105c5108a25072116d619482368b5336c450c91ca8b3303847c34589898212d41c545739ca639122b4cdb3186616622a6c28904060b3228fc4431db11476701854a8a370da489644ff9322262c5a544ed8a5a46ca127ce7b049d13961e1908c894b1f3c3e683991db2110c76944558e6e110c21880991b950fc621986d0877b31d445686c687331f3c1cc84f107e208c21a9cc4f191a0d4c30a4231877a1f3c1cc8d4d09b6139c2788eed0b621f343d984a509ca220422a8b01146632d476a84ed046210b44e88fad07930f044c388bb216e3f6a118c7411a9a139c27885c502220f241c78e750c3608c21e4c3c91bc513ce53a89c709dd1156276845489df233c2da87a9116913b677687cf073210e427844e58f9e0e642788eed0f9a1392252c7cf073213c477687cd094a139621c8140894b1f343e78de30f9e0e646a684e71cda129458c8a7b12b22932005c00b028a25f2252ceed0f9e0e6427884e71a9a10ae736842d087205441e08f70877b0e641de87cf14ad0ef63e7839909ce0ef41958e6d1fd11016580838c877b1f343e783bd047208141cb43f1888a3bb21dec7cf07323bb422284f087331f3c7ca83bd16320e641f8855f080a0d042158bb4880b0ef43e78b1907e227fa1ccceed1f2a10e477687cd1f2a129418a83bd1dda10143e78f950f66111441e8b19160227fc19a8881073232c4742842d138e47321dec3bd062a3bb42028b010b6213944ca887f1c3a0e62272c7cd07e23bb47ca84a5888a05021deceed0f9a3e542528eed132a101458087cd0f9e24cc7ca85b109ca)))) (q (q (q (ReplayFast.packedGroup 6 0x32ec53f85d91bb615fc2bc886509fe2742429c4b1099e392c19d82e9000e0da40d8847e8c2f028442787cb1cf2016c0d688811612046c18788cb19662b7c41a8cb5155e3b5465d884d0a5a17442e48a45219e376c4e8898b13220fac5a58c4f10ca125c16981350dc2185c6b580170d35213e050843d0fe120de0e580670c5a2d923eec10f0fb71d0c1a18fec8d933874325c881094a232a041c4e91d6901761c3816100ba1dfc1e0917080bb05840418387075e48a4368890706ce271427b864b0782457c02e42e78f0621940d182e6879b380c3c68ec3079a42d216cc5650fb908461c484f6835b028410887db014200a416c8211106e000402d81ad1332109c83486c8835b028401482d9042220dc4278b0700020e6419a805b035a046c2d3885310b20c5441e884720d232c465a8987132236347428aaf20c603a47c088330352017c768485982a2169c41b83350142043c15287b703522ccc5ec83b31ca609547d78ad105e9214e0a885a7066a04448ee81a9082a0f0c1d9484f80520b6410880a1109e109c2788b7f106e2c0402d899900024604364484f80520b641088837014213c45bf8b0100020e6402d811b0d8244cc18a8b190e0e163a414cbbd19ea20a2423c31521011b262af86c88d8313c48998b19066a43fc0a885a70d96153c2ad89248423357416c8029042220da30bc0a1023636b430b862d0cb90846050821116060b6402d81ad0052046c59d87cb108e0c84218843d0d8220f42c782831d3632c465a857514123a1476a89d1152a261c4ca8a5b1b11211e16c80290142392c218843d022206aa41ac9e9098636122faca9910f62e62108c0a1086200a416c8837014210f458182110642016c25285f518e232d476a8834906f1d0c6bf8adb167e01fc7c045f58b7205444e391370f190b6605084331cf200a416c84050142169c19c843f23ba3a8c20f8b1f0bea48a46a583e9082d20d64ca87a7823627422fad1dd01420c8c64544058b4e13c42fa43cf8dea219216cc0a1086639e4000807307320c7c3d381ad0052028408d838d080a20f42c7843f196232d48ee8d8d1d0a3b545578fa305b23ce41e7874713a220ce050898b153227946dd481d932a097a16cc0291cf21e9c0508001071a10fc8ee84050b4e0e641e7881d1a3a3e9c58c80df138e0b6486c8b9c90533f4c2b7481d932a0c7c08d88179c3a163a402c9cb02c614723fec32b087e34723d3c0a1086639e405087a7087e157a3fbc4f1087e0f8228dc3af0a3610723f9c58912051fc601491e28fcf1b4484d47dd86ce1dc61c28cd2835b02843b881ad0fb70e3421388708f7717bc2588a46835b1eec0d680290ee20cd42a2897b0e860004050805b0a52107c3e6c99920d11eee0d68771005214a4050810f0f761b22170c2ad04aa095c1d98d9d03220b842f747bb8a52109c3dbc3350002169c87f81a91b3a135c1d9825700151dc63b880a1035a14a4014843d0d930ca4087897b0d9206441d9825512691b26360832912f6043c2e0814506d238841c286c921e20f52360c32912f6043c0a88191076609541e186c101a106b60508e79035a0ce43db8b2911b91ede73c80a1035a0ce43db852900521514219841e8ea336b45a6441fa1fe47746ce8fcb02ba055c666800d06d23a620d6ce7901421c0c05087cd1cf200041cc87b7062214a4014811b0b1e151441e8cb5086647745578f390bf61eec3eb87510fba261c45d8d9d035a1f6c20f47dd960e343a3edc5a723ba3ebc20b82d9081e34d45ac88131501107e01489c723ba1f5c2d38faf082e418c16c840f199a1b3c69a841f103a2d623ebc9cb19151eee2d38545000214a459987bb0be2058c04a8d9c8f9b39e429480a10f9a1f3e58c8e3e8f9b02842198e79005200043db80a1071a15148ee83cf0f77265483447b7814214a473c84330f4f0004050832b005243fc6ce84e304ae10fc08c83c1055a0a9c08b88610389193627881ac83c705741c387a7070e078c0ae808300ba1f5c48e864c8f4f13a43bf85b301291e4e2348a468eff1374274845a8ef3271c8314775931a264c48147718a72474234ac6d10d2900a6050844300511dbe54c8a95100e2e62185c15103560c2c2ea47698336065c0128dee8e6342c4859472b8e5e0a5447944b38e5e3922242c3351c510e0e3158b4a805300a45b742bd8bee15446a640c98b3616847d68d4d0cda27f42424029814210b41c180a10966473c21c834d00b61d0c00081110336065c15e8419005207cc367897701921d843af88170ff23312259c3830142473c1a684b28e43091464743b7876e39ba259c4390d850e0e00080a1073212cc390842d07051c8618480a1160201dc08d84d1239e016c7668881196a32cc3a28ecf155e2b7c314862b0cca291c00f8eef1a8e262c4148d0e87070004259830901422c041cc80770236473c02d888111961d146588cbb196a32bc314862b0c5a36347428a0317d62abc25c86650e422c646e9839720121cac21c852902220e0c2f8472b907a02845808dd7106d0e0e00084b11a9a08842808e9907060d541ce47219602232c383ccb51daa22a2259c0a1085a12cc18f8001062a043c17d80a102a2065c0c884190e0e0d1c59984390b4e0004905855f0e4213ec23a86c905611c862d3849f093a0bdc5688fae868f05442d38ba11d56) (ReplayFast.packedGroup 6 0x18ac1918891025e0bfc00089c3213a15d47d68e4d05a22b3c22e82431df90fa600d81ad045a04bc08e800100e60bfc01480a1023604642af8dfb068a3f6442d8afb0fa20ab44ca8891056208fc0ce89d119da280c426822305a209ae25885752415006e0d6822d025e0474000807305fe028408d8b010c9632ec33a817b01c6006a116c029023a4774135822d13960fa47a1432395f6038c03982ff02364612135c503005204748ee8831045b028428187f115f61cbc0d6826b01c603dc014811d23ba000403982ff0236180c303817b00c60494093822d0c2e14441d8832309ed144653082430b1a33a42888bc91a823d1c14290771c01185e09387d115f601cc08d884f0fa2038c03982ff099212f45a6838b04b6067c30b82bf058a2f14142461784b6067c09287d115f6038c03982ff0d561b443ed46078c0602843f88afb02364172301c0a10a061fc457d872f035a09ac07180f7005204748ee82ff0002261c4c4834b024a3b0c27b85751f5a0ec422e822d0c061c041218a6119d214444398bc91e2234547a38285059e08047c6434b93121f4457d80e300e60bfc08d817b17162e245c68d8d1e620adc56f8f4707023e34159858d04860b2c100828484d700a408e91dd000206b408c855f02021fc4281872f068a216c24082ad04d60d2c45d450381421fc457d80f7035a0bfc3038d35121e0abc2818ebd19623a1480a8a9913ca335a303c11d00021f440508afb00e606b417f811b1eba32c474282af0a0637c454c8a95099212f44f28a61079d03de014811d23ba000403981ad05fe028408d852901ee038c2a1853303e6181c097817b17122e447988ee11d2633ac4308afb0c2e2c7c5da8d9d064a22ea30bc9950c2d21860978001023613c41e589c315d2265444891c7213a18ac2ba8e4d1dfa2b3a303c0a1023600a40d6811d000201cc07b81f30a5247743038831963e272c5da88bb1b39181e08e80010142046c01481ad00e603dc0f987f10fa22bec39785330a86038c8ee82ff0c0e185c0bd8125024e023c7e58d9d075e027c42c84bd169a0e2c12d819f1062003c355800d0646013c3ed4831858a20c410d485995f614cc427cfc9106335e45d847db8e021bf444c867d0eca32243ad46ab839e41dc877821a8c2f2bec82e46078142046c01481ad023a000403980f703e61fc439785330a860acc116860285671f4457d80e300e60bfc08d817b05662e342c98ac315be219451e89e50de9180e4c489870fa22bec0398125024e1c0437e88990cfa1d943018fc9175a2ecc8838d131f19180e3e88afb01c60bfc25e8b4d10ca096c37a819f13ca181c6448f391d3a3e0a159c9890fa22bec071807305fe046c0bd8b89171a3cc47088adf18363ce47c684bd10ca1bd44f286031f0507ce29980e30a520bfc00083990b1e0d3c65d8675140621340bd8127007e2f547e482710bde08042ba8dd311060b3a07bc529023a000403981ad05fe00a4050811b023207cc097801b1bf60d147ec885b15f61f4415882ad132a22440ce823f13a233b4501884d044641f4168401b835a04bc014811d23ba000403982ff0142046c1cc88811602232c65d8cb51a6a19d4557817b05c6072c3f88f390a06006c4c3899501ee35847d780a90566449a0f9c1190a5200a408e91dd000206b408087f103e61cbc1a2885b055a1204450826a89031d843af87f9112507ce050848103e6140e0d682ff023a000405082af1a1d07ce0508481023a00041cc85290fe200a408091dd035a0bfc4c388bb1b3a07cc2ba8503138a17c40068b33001e0abc75e8cb519662abc56f8f3908f22914523849513d230948354479800212f42648db3179907ce4c380a109021fc408e8029020247740008073035a0bfc08d81f31ba6271423c800d001e0abc75e8cb1197632d46598e850cea21345578adf02f6274c79c861710e621e46a3829e8c2f047400081ad05a60b440e580ad01ed07ce014811d23ba261c45d8d9d00020e64050852900e606b417f811b11062ccc7ae85f1196232ec6578cb31f5a3a145018e9315be0abc0f98a8f1cba278c111819d062d07ce55b8a891ae10476050843d10e2028421e80a108621f6c29e81ad060239e430b8743022202844278b0900b6046c82a87d1099e34d448781f313a233b46708ce5140629fc7708e1115be41142ec8b45106a29146ed857f0af22194784811d111a3d2a0f9c0291cf2185c69a838912ee213c3a1811120aa133c3e887db0a7a06b418080a11612016c4c3898b132a21642ba857f0af23b0c1e384171bde0f9400781f30d561b3c2fd886113d2068441a8dd91a16345442188311d0a280c548821d14de073c8aa486190ca2f7c27f835d19e1216642784cf0fa214f40d6830101422c2473c805b0236176461d8c3f1e620adc7088adf208a2d1441a8d851bb60fac6278dad20d604d432e86dd01e51f6e73c8617022200a405084310fb5185e73c8111109e06b401480a110b2185c21888528c2f213c05087cb1cf2016c0d688811612046c18788cb196a3b5430b89d09067090c32d80190511185e41e884f10b212dc05081ad061e39e402d861711022c2408d87cb119632d45578cbb109a32c4742898b1322089c3708d6b0d36005c41948598c2e028442787cb1cf2016c0d688811612046c18788cb19662b7c41a8cb51daa)) (q (ReplayFast.packedGroup 6 0x28428184391062042c184c309061e0002085c5030142109c323872f0e5a14340858f811bde0e1c7d3450d8e5a20c4323805b0d56006c04c861b0e8206540928def001e1f34440872f0142011458385b10c9632d43338cbb109a32c47428d8d094a140c2a2883d01aa036454c877b13d203cc2868479109e1ba4375880712a218e2427c83d0a0615140508045160e16c43258cbb109a32c4742888113162644113849508f91cb6418864700b61aac0508045160e16c43258cb51daa016c0508995008a1b3e58386738b62274230dc0a10a0610f40d2461993821ab21f8c6730dd10be600d872d07e21b3c30c861b20561bf47e882f89063191c28180a1087a031a323cc430a05021e0438647070e057486f47db95c62a6c0f547cd803644c23d4c01b0e5a34dc37f863f18ea33048fd472f814210f428146ab8142140c303c43d0001140e05085030d56044228dd09b0b6610544b286ac82af05740ab86690a35140e8f086070142011458385b10f521f6c00083090c9632d476a89d10fb61c0405087cd085a06943d48607132a374c4188def001e30640928871014226544c8898b034a00044408309008a2c1c2d884d108fa192c6598adf19762134501839900361d0464084c709fe240c0798d030a061254397483180361d0405081951ade34623e6c0a1008a2c1c2d886070f521f6c00083090c9632d400d87010e8202640cd87cd0fe326646bc47db8142110c2da47d989721cba3e6c01b0e8202648ef91dd1176367419147a98e020284063844300361d0404c91df23da05423a1c469049d1cbe7a68a1e8e030284355c4450b69188e22180008c2f137472246038c060282303c0a10b6a180e222805a82c3058413f815e87e3028400d83f08b6b006c8ea45a58aca0d9c1c286ac8b3f006c6644597803608142da45519d263cc417e8d0310ca090c53082cf039e05da0d6c59310c901160508045035914462f891cd173a15643ec8a2521b63622281cc37197621346588d8d0002017c032806d032a16f4092824105a20b348ed859703fe14cc14441a580361d041a0919120ae069222fc8bf0bee168433642e78a8214c47f24237a0ae066a022c43900890216199801b0e7e216c04241ad803647ba08ec4451db1031e00d8335046d011600d8ed88053110c04c401b80520284213801a80530474014804505ce011402d8029023a031c00d8001035a028408d83990612140c583864b19662b7c22f89c701ef03dc1f4c4b107d2367207bcdd3162617c47ce855101ed140e063897288bf011402d811d00020e640d68309014231c465a8ed5132a2bd43d343f7868a0a921f4c59f1489031e00d80a1084e04740148045018e0b9e3a1834d1fda3e0403f82df829a0662063c11d0002031c3e880a115f6011402d801b035a00a408d83090c9632c465a8d8d1d0a3b5455789d1168a261c4ca8dd305be0b9c2a2883d01d203643bd83819b5a0faa173c01b023a00a411680a085bf26444c5811b00021f441848afb0c9632d45578b4519662b7c65d884d140622042588d9d08fa433c5238ddb0a0227a427f8865092a073450a82cf043a088400990a2845b0d0488b84591ca603de9148ab0818f0474014804509e2031c3a1818b069a270c7f684c51f023eb403f838711dd031e08e802909e2011402d801b000206b4050811b07320c24580864b196232d46c68e851daa031c6e98b1907960e5c294883d01d2036454c8a9513a2296c41e811b06122c043258cb5155e32ec4268cb11b1a261c4c588cf0f5222d43fd8b451b5a348c1f58a6f13e2090c286852f13623c3a063c0a1023606b4022805b023a03da022cc43003721c400d805b014208b44cc81ad023a00a40248001018e2e7426b80450b4a41a458f84c4808b04740638b9d090e14a400081ad0036016c014822d00920bf40508999027e044408d859515d2224402287d105be0c9c3a1834d0336017c4e88ce319da33847428a031d26410c81890e91599011608e80c7173a121c29481ad0036016c014822d0092044400080a1008a1d0c4e1834d150a46dc0cd88fb00fe188a022c89115d2165417e8999027e046c519883d196232ec65a8caf1d0a21345af86671d2602bc5ab89d308be471c567862b0089031e00d805b045a06b4088811d00520b7c3a1834d236e066c7fd80c70756388216fc11d0002028400d805b035a08b401487cd0091011650e80451a0d08b64388029023a477400d811105ce2e742d084d7045a0e047f683ed0766061416f42e7805204748ee801b045a374c1738d9d0bde0e067d383239bde060c90042e7938e22ea116c22d0036016c08e81ad0142046c07b422d8036044408e80290e860d347f640f7932a2ba400083090d91006e8f58871023a000403981ad05fe028408d80f7045a04bc00d83e901c605ec5c58b8d1b1a0adc7088adf1e8e0c8c5ce84870a0628b41fb8afb0fa21d1c79c90e7168a0e0453586f705ce0a140bc8c4d033e34148358d6487ef00a408e84d70b42477400081ad144a3e9c1fb8ed68a070bfc071811b025e01cc0bd8b9119d6422a191c1ad05fe038c050811b025e0474000807302f62e2c6c68f47171a2b7c70882b700520c8c6e98b1f01be2ed457d87d11e7212c487390451a8e291a191c11b025e0bfc000807301c605ec5c48e931dc23cc45748995238e) (ReplayFast.packedGroup 6 0x1a0b6c16d000d1c2e3a980068e131d3c003470190ce001a378c86f000d1bbe74b80068d7f3bdc00346bb9302001a35cc983000d1ade797800681f303e4003409d813a001a35ace27000d1ace71a8006878b0f1400346b19e4a001a355c6b1000d0396072800681cf039c00346a78d66001a34fc841000d1a7641f80068bfb17f4003467f8cfe001a34cc82f000d1a36416800681bb037400340db81b6001a343c687000d1a0e341800681af035c00346098c12001a2ffc5ff000d1a1634280068d131a2400346818d02001a076c0ed000d03ae07580068c1b183400340e181c2001a300c601000d182e305800681df03bc003465f9bf2001a323c70b000d18e639180068c4b1c24003461f9072001a30dc83b000d180e35a80068b6f1adc00345b58d72001a2d2c845000d167e6b480068b2f1aec003450d9bfa001a281c61f000d12ce312800683cb0ccc17a82f720460794882444d910a202c5664115875e3ccc4b1811488773a4c3ca8fc2885f3ccc3c644258f8a279c6ed8a8f148229740ab441f800e20b441f8a8b0eb616dc56443bd800e276479e8e64874b0d8c5ee8bba861f0114219830f008a1094038436b985a151a19fcb310bc90c3e217804485f30c7c03984a504450b9635f800683c31294111822105ca3f9c0f080430cbd0b9611182211fce1e6432f42df86660baa11ec32d10ba23da107c0070bfe17f466c41d3800e276441f90e9159228dc548414386ce1a9a07fc38503a5011602282df087e379c6cb8007000201cc073871d0fa203fc18f8839201e3c946588cbb196a373433a8aaf238a05ec3009095000e1aec05a824d170a050c3a38f6881ff001c00087d100e6169c38e8b3106720fdc6aa8ae11c76211418884b11b3a145c28a823d05ca049407f817b041e1d1a172cb4308290b7e21d804485570e947cb877e84df36c46238ba719de07842268497148508f614a816305e9045620b84f70b660dac08a417991ca0ac2022c71502f2011211bc3670b660da408a909b082a271c368840f1a9505e600387150e3a05e4000807304562604914840f080a330c18f883907321fdc2c7816301ca3cda0bcc4470e290466003868114ba326a07fc71d01fe05ea085c0070fa217fc6ed8e9d1dbd03fe0038b8b171a373415b8ef71e763c8a050c32d0561016e3318c63155e29fc68885d915862912003c0a1000e10b42da80a1084e001a00dc7c9205d001e085801b000e016c07f834d047903fe050844301fd044627f816e81ff479c2da405b814210fc38040078036042c39f80ff00b6028421e800710e103fe0038ab8808b111c1c640078036042c39f8007008a479c02dc34d00b603fc7c080e39a320b7a02dc01b02161cfc82c40459886001e00d8007008a35f48ea40458222006c085873f069a08dc8db400780b60284003870d02320bfc09780e3112239e400082e519c633b46708ce51b1a19d44268ee11d262b7c082817b1d1204c4035817904de001c7a3805b112202844ca804515de006c66886f710863d145638a87147d05e602d8891000e150c29982ab16aa475c1668dad039e1a340bc84d485cb028402d89950e1a011457789d0857f199c5e342ab80b622440508995008a2bbc0038593141e03cc8528ace84df001c02284c9097a084c1038b55215e0a120abca0b149d04660508e79088a169c085833900361cd402d80a123ba107c2f481570839016e02d91cf0231087e10182ce83fb3d347658cd08383086410d81a5969a1efc6464169857e0b04717411980b6310c2da410f842a084c81740c7859a2b1416540859e8e371c82540078142001c0428445021d021606380850232165c0d24119814211140034085818e042c1a28085000e216c02280a1052a226417282f90d3a1bbc378826f0382250c48f8fad1d8502160508007010a031c08c827f088a069208cc01b0216216c39f80c7068a23cc6c080a1000e096473482ac822f280c10f40c78142110c00340858c06001e0508007021e10fc08c4007814205a4085800703fa09fc3ee843f02d2042c00d8345047a07f4003827f018e3174042885b0abe0ab4158881b16da388408b82aa84ff09fc10240c78036042c0b4834510b61cfc47980a10fba10fc085801b0fa61f7c0b48345010a157c0638ea91f5a367490541fd8216001c42d805b04fe07f2172c27f00b507f62cf82f882d30284218810b1cf21f72081ce03138e07ac4678a7914fa241c515845a818f006c2d24093938e1472003c0a1000e024c21f80c68127479c003c10b065a216c00d873f0232001c2af82ad04b2095c6c08d9d11e60b942f7400782160cb400d873f12f6046408183a1010a216c02280a1061e23cc6c082590f82024c15685650ad60cdc59a8007001205a48a840938036042c196885b0e7e0e8408c830f11e6360412c81fd012619a408a83c30d3e0342187c10b008a02844518b3510e107f608c810b065a021442d801b0e7e01144798d8104b21f0415685651c8a07f419b815f9ca64802081c10b065a216c00d873f0e560a546c08699061e040c321815f0d8d0c3e00d810b10b60cb43958d810d320a541de87a8810b042c42d801b0e7e01140508001221e3bd40428b3522610216042801b02161fb442d873f067e23cc44d88950ec641840da90c7198d021600d810b0fda216c04284b28217))) (q (q (ReplayFast.packedGroup 6 0x4c652e8689151e16f448c412b902a360205dc92f124a23cc433894d02560bfc09780bb01ae0384072815d104a0abc346869d0d4e0d147ec89b102621f7c4488c83047e25820aec17501ca035c09782ff087e18e40ae8bbf0b32072c10a8fd9132a22444e88ced19c221347708e4d059a07a41284215894a3b3444082e282bb0394070812f0c722f84618815d132a27446718ce119ca37347428ee11d262b7c2828e89026207a435582151b622794486877b08ca0d7210ac891141618d44ac8ac682bb34147ec84a51d9a220465a8cb305c63b5456f81cf13a226447f883ea817704ac09782ff125e219c479863902ba169405d899505aa1a0c1d489d11ce63e3c67640bb91e6219c497812b02ba1694188812f05fe10cc21f8639067212fc0bd8e7304821a0c2cb8c7918e62f2c42680bb15be196c14383b9034207fc10a821317de219446a82ca897f0ce462788f310ce24bc095815d0b4a0c4417f8433129a18e45c58b8d1cfe2e446e68e85056e32d467582e50b2e3b344e8867f0d062c7c73984bf09fe1dec3048529191a2ed42588f4c897f16946e682e51b1a196c69084bf033e182c8fe81c08673253447984331ba6219c497812b02ba1694188812f05fe18e419c810502f601ac2a3859718f231cc6e68eaf17962b7c6588ce31a5e196c76689d1169a2c7c4c383eb13ca2a3c8038a3e8a8f3414691867f0d0616f462884bf19c6342c4e889910da61b5c1f589e50a8e1d543e48d648a8f342c5e785bd0eb626c43df8c1d059a291c50a800716a912fe2d28d8d1d0a196c5378491951e279c42043119202262c18843399a4616945c58b911b1a37347428ceb0cb6165c4e887230cfe24d41f54311825e0bfc31c86810b2e31e4637867517963b84082817b03d21b9c25f806b0c76314c0028c15048220c20aec12b025e0bfc4a6892f124a219c479863902ba0abc346869d1fb226544e88ced19c2339433a8ee115be04140bd8e89026221847a2868314c22a1c7398b4d147d0576095812f05fe24bc43388f30c7205744ca82d50d021a0c4e88ce319da33846728dcd0cea3b8456f82e5020a05ec744806b1ce61e3c2de88fd18a2151a16ac639026245242cb415d825604bc17f894d125e249443388f30c723f642528ecd117232c465d867f0d021a0c6e68e850cea0b94082817b00d639cc2de8d2318a20b5430a8841217a375a095c8f3086610fc4a6892f124a219c19c831102560394195815c86230bec188815c867310cc21f82af0b4a0ce40ae412b91e6258c4ca8433087e2534497892510ce18e44e88ce319da33ac6c68dcd0cea3ab41728597128619fc341833902ba0ea45df8e73023e05ec0958dac875323cc31c8867132a27446718dcd0b2e1a0c340867f05ca339456f8ced0cea3a14497849102f601ac03083a889231a0c340867f11e6265431c886713a2339456f8ce11d26338c7428d8d125e04ac36a86d9075218347d1860b1b62475c75b8e2f092232621d4c5bd177231442a386091bae1d9c3c1415d8abe0f84322815d0d5a0ea47d28384823f007c08f886292c7253447984330b4e10fc49789250c72219c4b1831f094a250c65d8a0312ca034c072817520e1259643388f30c7224bc492894d087e258c18f8943196a3b5465d867519623a146e684a50c3e22e433f86810d060b944e889910db605ec03580611ce61cfc69189e521ba375a4b1c339163e02324acca611b5e164c56746458b4e0f846ce84d70c891d9e8eb84bd19a1151e6d8861514161d9a282c9950c72297434080af02322a3c2cb850513d2039c0728546929b111c4794943894a1f3249dc67d0dfd24d65378cda8dcf262c34086e69267187c8cf444d8cfe221452f844d191d24be4798927888e0002492c44511e5248e1c286ba9233314449348f391e637a2181c811102a0c0a48bca5d14be1a5a379c3391d450c0e37f82f10d8e1bcc18148f3886e16ea477c76103f123a64328e7b17722e540e58219223e0882471c0510e95237e252822091ab125452248bd90da107245cc8cd1b9e165a45bc417115f0f043bf48ad9622455a455c56302fa2c9c2d38b3682db2c4c0b648a796520fda450c1a30f92088a44ac4ff10c9219e773844510ce37a2438c3391aa921be1c489068aab159c2aa486d87121c92433c43f07dd2186448812f132a18e47708e931d1207a47a28ac690b717c43688fe10e4905b62b08e371ba62ed46ce8a75138e3f8489a4159813e05b2003c159000d16662cc8006861b0c3400343c98792001a427d1c5000d17ce2f9800685af0b5c00340b98172001a0f4c1e9000d21167ff80068b8b171400342a18542001a318c631000d0dbe1b7800690872ab400346338c66001a3fac7f5000d210689d8006907f36a400340ab8156001a149c293000d20f68768006837306e4003422f845e001a41dc8a7000d20e64c28006845708ac0034827904e001a418d203000d20be78a8006905b267c003480b9ffa001a3fbcbf1000d1f7e6cf80068fbb3c5c00347cda01e001a3e0c94d000d0a4614880068f5325c40034137826e001a146c28d000d1e6688d80068f2b3cdc00347539f9a001a3a7ce65000d1d066ca80068e7f3da400347359e7e001a397cf23000d1cb680b800685e70bcc00346a98d52001a395ce3d000d048609080068e473c6c003470d9e92) (ReplayFast.packedGroup 6 0x2bec030871d0866058c223800102262ccc2f485e30bda06940b489d1130e2654222843f1b3a271407a416980c21f4403982ff0e3a33b467281691406384456f91ff11a6176a0d2c06115f612c422381130bda178c2f48b330002058c219871d11ae2384475816913a2261c4ca8445087e32b46ce80f591763e9407a8e9882d301843e8807305fe1c746768ce50cea280c7088adf044617148678a47033a27a415881af01a62e6c89f817a8227111c0b1843302d2261c4ca8445087e0a946ce8101078222ec2f0825f0f1a03d4089817482d3018400082ff15f61c744e88ceb1d5a250c22283f682c712c457d806102c6057c3e8892682c701842198afb0e3a27444c38447088a10fc0008d9d078214042cd878d024a058615985430695057e2d280e505fe018438e8ce319da33946c68dcd0cea2b7c32d859705ca018c66790cf148e291430086b713d2283c14380ab214104c617a88e31eb104762418add13f63f52087c2cd1e420b4a07cc3c3042102562d9886d012903462d988bc80d70f0c068406180c201ac76940c78a52037a05dce1d1b7901ae08e806190ce018457f80f915f605f2030c8f3124a02ec223843f08660184069825080c323cc219843f088e058c17f80bb125e2494433863902be0b540d28dcd00c2040433486ad1296103c035867d021e031c34686871b7a32ec65a86751daa04144e88215001e097a035c55f0b2e16d430f85fb0e660d1406386a11b0201ac33d410f91e610fc219892510ce02ec22382d500c21ab4207894b020219a40d2815f02c60bfc49786390cfa031c30f8dbd197632d46598675109a3b5456f810513a2097c104800f0429031e2af8733068a39f4449806b0dfa1be433d81610c3a2262035c63f0c8647fc3b18fa518be0032030c1a51d0a37346c6815f02c60bfc497886711e618e42d2859705ca01ac4c7898900c21d643ab8a5f151e27941a98db080c323cc0af806b1312263c31c8867034a37342d282e50b2e058c17f8d8d0cb602ec49780c70d2e319c6358ca5169a183430482151e0a01840fe40c785fe169432d81270482043c5c48f31018e073c0e684d4821f169417f8241050e049c087817b1a2a07fc42680c680d723cc31c8867034a37342d282e50b2e058c17f8d8d0cb63a140af892f038223fc52e8685151e279c1318105026201ac0cf817b02d20a1a0e0c8f30c72219c0d28dcd0b4a165c6c6815f02c60bfc05d892f13a233b4672867514062b7c08281c10d0e19ac0cf82148383058c4798639125e041405d82ff034a36344338dcd0b4a165c172865b02be043c34b821518ce01ac0cf860b182e073c0e0410f8b4a0bfc093824102f6043c14341a582be23cc219843f088e02ec492863919c606942af81010d5a2744207825f06d2044c1c2425f801a0e1c38d420985fe049c05b8208834b338c0af88f30c7206944c489d0834b219c2d2815f11e6058c497863904be165c63c8eaf179634bc19c898f034a222452f8720834b0bfc2d2865b1a160c441ae89e5151e2adc51e8a3f0f9206921aec2ff0b4a196c5c58105175a36c44818dad1ce6067c7d1817b0a860ae4902838a867318e4209425f90ce16940b188f30c7224bc5c581051a72057c17f83390eb21d5c4448a5f010a14cc2a1825f035a27945478d33179602ac2c990a6835b263c37a81ad2151097e671825e867319f443385a5017623cc31c892f02c60bfc65889430e662e2c0828bad05aa057c219843f0826263c188869718ce31b4652824d17e61834007806b033e0eec172816102f631e463b86ff179633a444c82b90eca0702188cd0b179e2e2c17f8127048208260bd80c70412081c81742d591e610cc05d86d0842b16f46288c6d042a1a5a0b4c2b902d243bc0e04263972233ac391415f91e610cc21f844702c60bfc05d892f124a219c31c8dd31396271418885a502b619a40068369224e059c5ce8263094a250c45c815f1961098e58f889f06ba233c2f88a7b1b39059e26b903882bf219c4798639124a24bc05d816305fe111c21f843305aa04144e58dd3138a056c006800f04c6057c343867d062209043348369224e16946c6828b0a52059c3998b1f113e1be471b901f03d5059e0b182ff10ce23cc49280bb088e10fc21983110b4a18e449782d5020a272c6e989c502b60034007826302be09046c6828b0a52049c0bd828703fe20c43348369224e250c1a78cbb0bde21346ce82cd078221f40b3878314b6313419c415b82b6355a0afc3110b4a272c6e98dad0b7a33746288c6d02be165c63c8c731b9a3abc5e58adf1962338c697865b128627445a68733163e227c4d588cf03d6243c4888a5b148a2a543d9852911e238dc40986f10eba28ba0afc3110b4a272c6e989c50cfa1a5c40383391962338c4a189d10e662c7c44f89ab0df207ac37f890f0c7e056c5178669001a135c0af4263924a098a1aec733163e227c46785f103d636745178a7d0c7e167a19cce8509210c464e58dd3138a157c0808fa5001a1ab41b4838485ab272c6e98b8b1cfe37347428cb512861ccc58f8fd9113e233c2d281eb14b6165c54a867d0a521be471b863f0c810946072855f0d5a2d441c280f51ac108563ab868d14be21020b0c15b02c200320bace53081239147104163817624944798447087e10cc0b186d10b4e3b0c1c48f991985)) (q (ReplayFast.packedGroup 6 0x2e7410d909d033a3eb418b89e315322a3c1388a5d14be399c16541058042270c2788c7b040607042d2892d080a2d3c0728061000201cc38e810502f6049409781270412021410a85751f5a177412880e5010a079469c8bcf175a001c2d2806100e6223c0e7821b059e06740cf831716aa096c4f1848f153230745658d2f0c5e297475788431b6108560dd909c8413008420280610e3a270c2788c7b169e000403980e502f6049c08282030382001c2d2892d0a5214cc84e85751f5a098c0e6848f045e082410a821a84c739ec60f84d2845f073c447812f024a1694072806100e61c74117821b175a2eac6e68e931846165c56786270cfa261c459422f8eb214a4093812f0b4a0394030871d033a09c418b82cf13c62f3c5e8822f0c5e309a101c02103a107060108405138613c463d8de7004213c40e08bb5173a334c72989c1081e3d0a0e0c00100c22d3c0e087bd0f8e169407280210e3a080c5c58b911b1a37347428ceb1086165c172872313a2263c37a8c61041e33d45478fd30cd5080e0008061169e07043de85a501ca01cc38e810502f6049c101808504a31bdc2868bc71d5e0b92101c0610e3a2d3c000807301ca05ec0e087bd0f8e169401084f10a5214cc2a1909d0aea3eb412881cd04060b1c1c590e90572341c84c8bc084a3018438e807301ca05ec09381050b4a082410c8215975a08466c68dcd050e1adc17242098a5216940ce8e0104e20c5c4448a5f13c60b3c8fb8a8e83830394030800100e61c740f3817b038203d20f3c5a501ca0184039871d17162e346c68dcd056e196c2cb8223029208840d081cd0396073c05541c181ca01840398127038202140f28bad208a052490441e58b4a0394030871d1b1a37347428fa30b2e02bc73341c1824e1694072806100e6008438e85330a863f245d68dcd1d0a210c2cb82e50c0217f489f8cf513ee2a3c52e8a5f1ccd06ee2ac83050a9506962c58acd1c5e2b3c52e81a702ad039e43b824a8043039c21b802082270cb458d88a30e723b146fa88f723fe1e8c3d089551cad00860738441004201c2073c0e7022505a67218a9282c72b2c5448a4082c3083c332415f901a34c20aecdd3137617dc7558bd90ab6157c250849d1df236244b4902682b315e429685d881cf00840f6817c808b219441e8b4a8043111c2198445008a0e3403080010fa201cc01080e501ce038406b871d114e05b45838ff5110632d476a8aaf1da217fc4e88173131e26246ba82e28043111c010412d9622228c19982f703ca079c8118db914e606ea080cda515b24532010c04500421c0a04fcb2910e100860228445086610fc0b68aef00c200043e880630042229a031c06100e6027c17f871d0e163d7415788b9197632d40af8d0e804301840008073008a1114219843f02da2bbc04f8b290042018c22e8fac813f0bfc030871d02c500860228b2911ba1114219843f02da2bbc2b082ff00c200043e880730e3a018c2cd8fad0bc20d9c43683af2452027c0ac86d11c4225041d8840b121e247445989cf0cfa1e643548ab30ff6278c080810502f604b4010898913a2338c6728ed512ae2b7c3fa8a671f0504b603080730e3a17fc76f8e910b690086093843f088a01840398db11206096c3fb8be30c02067c631835f0041040657780610fa21c745c58b8d1cfe2e446e68adf0fea33ac2da8a3d13a217fc4c48eb680c7158442d404580c201144938061088e04b417f816101ce157c069806315f611142198fd91ba6187c687815d130e04044e2800d06d2248a0b0c0610fa201cc0318afb0e3a11147ec870b1286187c68788b9197632d43ca815f930e19f433a8aaf1f9d04b603084470fa201cc17f806315f61c7407285a50d62111421f843301ea05ec5c58b8d172237347088ceb0b2e1c8c33189d10da6244c66b40f59ba60494096851d1956138c2ac834f163e2ed2031c44500c20c3c21f8161166a2ccc000815f068a1114030843305fe01cc07a8afb0e3a157c9058fad06ce05a40318163932a04bc8c2406381ea058459a8001088a10cc0af855f16660d149058fad06ce05a422e857502c6018a0b4c0d31245058e0b08b350002057c17f80610fa201cc57d871d171a2e4415b8e1119d63ce42e2866313a217fc2fe8989131e1bd464a8b9b18a606bc10d81cb039e18f2031c2ff00c2058459a80010fa201cc57d871d00c605ec09381631312263c0b485ff13ca1ac476f868d0d3a316c5578dcd1a2216d451e8a0d1e0905a609380610fa201cc38e8ca51b62319c12d87f70c02316c3968dcd0d1a1a5c2da416382c22cd40008afb00c21c744e88ce119ca3a4c70890771e7217fc2fe850d111238ba0b0c927088a0184187815f00c2111c21982ff0fa201cc07a8afb0e3a0a941fb8d45087e187c6878883197632d42af89951312263c911884d155e17c479c85c50aea17fc37a8c951b622e6c629825b05ae485431e415f85fe01843e8807315f61c7407285a50e5a18040af816113a2338c6768d8d1b9a19d432d859700c605ec5a680b51b5905860af84bd000e018438e80730fa203942d2872d0c021ac44c4898f0dea36c4432825b0a660d2a0afc0610e3a01cc3e880e50b4a1cb430086b105fe2bec0fe815f13a226244c78db1041e096c042853302c1044e187806081eb03d40308045888a10cc02240f58962) (ReplayFast.packedGroup 6 0x2ac294800101ea07b40be80e50612187c1188dbd166616c46588cbb196a3a145018aaf03e6050403b8d0f097219941b786f50bfa33d4101800719cd080e1b589f714c22a3a0f9c61f061236f465a8ed50b6222a2072c0ab01ca37ea0f6c021068204342fc8eab1f5a166c255847508e60a9c7b591c081cb01c401080ab021a0d040f38891000203d40f280770fa2134408d810b132a422c6708ce51d262b7c07290cf1c5d079e01081550e76065a0f2c0210e92416207ac02101560d0408685291fda05f407a8ed903161c240b940f5804202ac1a08fbf02fa04347f6870500022ccc06b80e1112226543e889d119c233947498adf01ca2b345678a5d14be29845078f8d09920daa072c02101560d042ba858d0b26482c1b584b1236102ae010852901ca0cd40a885a70bde3aac07a80ab09ce353459683c11f960894661804d00ae0fcc17b842b0dd902ae01080e5066a14a42d385ef01ea12c475585330a86169400081e5062a08c459990d71d7a1c6403b8cb1197632d46598e8b1b1a280c5578adf11be088c3318cd1148a125c021827d015622e20f2c0210b4e054419a800116620414323899513a233846728adf02f61f446ed8a4502ae252c08c83b1139905ee01087491cc103d60108151066a36747e58387074634ec0d440e5804214cc2a185a500020bf407280f502f6049c0be82311b7a16c465a8ed5025e07062d282fd1b7a32d45578cbb140632bc4418077025212e42a8417b8042000417e85a509a205ec0be82311b7a220c2d88cb508fa006c5578a0f028204a4432417b80e200841a6800109a20bf42d2801b0282055439d87d1023601dc0cb819903fa3a2c0698d3b006a013c0bd89d1130e069e3f283c482f70bf46718ced1b1a37345018597097202aa00dc8910c8e26544e88ce119ca3b547498adf089a2b3c5669077141e297400d90e8820b00844a4814081eb000417e85a50a5204140be8dbd0b6232d476a80f5115205ce01084f102aa023c7b583b3075e334c1c38d3b070903d6010810502fa14a45998fbf01ea3eb42f083671ed60ecc1d78387080e34ec71040f5804204140be8b330b4a000417e8dbd19662b7c6578e93110608c407285330a8614a42f884b102c6283c07a41058042039400082fd024e0d347df80d701c22cc44488647132a1f444e88ced19c233944268e931c22414c5678b450b8a283c49f40e58042000417e85330a8616942c9886502fa04140728127046236f42d88cb51daa2abc094812f91520de2094c5b100ee0dbc37a9068824f00841a686c2820b00842c980f59cf62ffc22440e58042000426885930a66169407283791122191c4ca89d119c633846728e851d262b7c668873114162aec54789e513ce2e6435a910681cb13442a185330b2621948be82fd0fa2046c03b8e8b021607f464686f513a221646718687220d038601080990e9227cc0cd40d78042055439d8dbe81931eb445240738d0636b2031c69d0d1a1d6a010c1ed004100fe41e8a6e804300841ab843f007d018623081ae807f01c401f80630e0500fe031802100e62c64030803f0656157c3fe842d239101860108356807f000407a84a5063e018438e803f0b1d01ce031802100e603245968e4081931114039855f00c60cac010864c80e7018438e800101ea129418f87c1225e00846f3803f80c2000403180f5094a01cc38e831f197619d4072817b007e067c65a8aaf1962373430f84330b2e02d484a87950ed9018e010817d020a157c0318b231c7e018c082855f02fa008421980c901a6111416e82d91f59032607a817d15ea000425280610e3a3d7465d86750042018c5918433125a04142af831f00e605ec2228125025e0b7404780c9053a1dc2031c0f50252018c0b980e101ae049c0038883063e05f4030800100e6111430f84a50e3a2c044668caf1d26008417187c306ea1634131412982fa04142af80210f9d049e000806100e60c7c30f84a50e3a05f458088cd1976280c11081cf03960be46578e9319623a14010888300c6035c07085991772049c8be8374824f069c2338f6d0f05018e00084a502fa2c04031410581ea05f40008021069e103400080f5069e03940be84a5063e018403980210e3a163c2228433196232ec0f98d1d1b1a19d441581e502f503d60108357088a03d4010860e81eb00844e184f118f61014101810502522ba409380f4825300846f340f5820a00844e184f118f6080c2d28405169e0394030800100e61c7457480f5176a374c063817b173a2e2c0f38e53144a28b46c687bd095e1bdc01a81f6820b00844e184f118f6080c20281c1024e04146f341278406001c2d28b4f01ca00842788061000201cc38e80f5176a05ec5ce8b8b090e363432d8262820b00844e184f118f6080c0e085a5080a2d3c0728061000201cc08287c70f7a082c10b8211091e122c244821502520824093421581ca018438e817b17162e346e6820905ca195c5b04211800e134c1318c210a66021460a420981ca018438e8210824f049c07280610e3a2f3c1048287059e2f1c4448eaf0a1a0b92104cd3918b604bc030871d048a0b0435b8c15159e314c4c79206820b00844e184f118f6080c0e080070b4a10145a780e500c20004039871d020a2e2c5c48b8d1b1a37347428f31056e196c2cb82e504c6180424381cd0912))))) (q (q (q (ReplayFast.packedGroup 6 0x6c3a6804901720d2414d8d490022014202ac5d910d230fc56f90ce8023161c09f89a702460c9c44883010b4a14f402a8d331a5e349c4268a7f1d5e199c5578e9320a61c3c89c85d90dd6417c150848d0086130c35f801116a901562d2853d0ef6410c4ec84b710d1014601083490e9a025c3f684ad033234ec084805500a219ec11a8785096502e602483010a7a161c26785d9187a30fc56f805301571f4474285a519a2024610889d880a716ec00dc049086200840248b35003602ac029811b068604342c380ff112226544e88ce319c233947428e930876384456f8acd159e297452f8a61141e3c640488e2f191a43a42f984ed106a0d6c3bd87b305d2209447a8009036224e440d90b88123008408687c5219e02e4429405380420d0c3a48b8f01c2025c6d0809100a502ae00d8049099e0c1c055811b0fa203d421880ff80420d0c08681e681eb161c448899513a233b46708ce514fe3a4c56f85d9159a2a2452340ab80420d0c21880e08037008402485870602006c050834901561cec6a440ab8236169429e8587112226544e88ce319c23a14749843b0ef6410c54a905f18c102862d2853d099e176461e8c3f1d0a2b7c057904b1f19006e01080490e92006c04b84311401006e01080490a7a16942c38301099e176461e8e85153227a461f8adf1b1a334400d816b08a90126050855f01ea01240538b2d01fe00841a081510d95012601080f500020124118861f01560c240be8dbd0b6232ec65a80d514063b545578a5d14be29844e88997132a263c0a0812f00ee12e41b786650dea083c43281cf000e237a07ac0a1009204a407a80a78abe2e8405385a6825302842af80490c3e02ac184817d1b7a220c5998cb1195e07b47428e930b2a265c80840a18042000402482310c3e02ac18a80a1066a05cc7b38b2d0b6203542c78a5f14c232c465a8d8d1d0a3b545578a9913a2265c4ca8141025e01dc094836f1051075600391b083833f0c873820719a106ee1fa8d7b03aa3f0a0b9c0710042028419a804900020c54118861f015616c4599858f01aa3a8c05eccb314ba297c26880308143012400083150c3e05f405e80a1132e343a050c021017a0284000804904620c5430f80ab02fa16c406a8dbd1976280c8348995157a04bc0e08077201104be010817302aa2e742d081ba817b0084024817d0c3e000418a8dbd0b6232d476a812e81430084024817d0156187c00083151b7a32c47428a99046216c406a8a6114be29746598adf195e3a4c65a8ed51d5a220c821877b13d23c644e8898f035a2af46bd81cf097a41945ba4049817a157c10480a1014e08a4024420980e2008405e810d0abe0d340008215024e03840f3811b0fa222444ca89d119c233947498adf04121a74346822508762b347178c8d14c22d346ed4225804202f42af8215021a0d340f3889104121a344ca812701c2046c4e88ce515be00043e885750b1a164c90584b119a232da104c021017a04341a681e7132a049c070811b13a2339456f8ce11d26338c74280ab00021dec54c80af152a279c52f8e2f04d63e32102c7610de102f605e807082d7008417e85a501a634ec01a86f6820b2f045e48f311a6237ac16940bd80420d340558001017a05ec10480e302a61cec14a81991822065c69d804b231242b4072c81f05e1038e3e8811b0b4a26544e88ce319c233947428e1115be1dec54c8a95015e412c8218a611f1a3c646da84bd1b5e198c1038fc2817b02f4093842d004202f40f9811b069a270c65e81270b2a265c00082fd0b4a02ac0c58117173a1564448813f090e27446718ced19c23b54742884d1dc23a4c2268a9905a62d5c04d91c7200618ac77e89f5094502f605e842d004202f4000834d01560384072810481c300843a481e501fa038c69d40bd8042000417e85a5069a02ac08b8647132a03943a480e1013236fc2ca813f033602f40b58c0901a600d437b8d79178d03964ca86470b4a1f444e88ce319c233946e68e851dc2384456f877b152a02bc8258b450b8a298441d87511f1902ae038822501ca02ac2948205014e2ccc07fc42d00420d0408684f10bde0b6473640a780420d0408680a71d5639b42ce847508e603fa102c0210156265c112800101ca187c10283091a1e0502112c22500e108be01080d31a7600d43974225804203940008315046202ac4cb85b1102d039603885290156039410ac42d00930084086834d022e0124379897b11ca0b82072c071015610b4072420980420d344e18f6681cb00841a680e502f6046c05589970a5200040c581170fa227446718ce51b9a3a147088adf168a17141048211897a3f8a104c53323ae06e4101c0db1b5903960388021015614cc2a1852901ca10b40c541f38042270c1a683790fd61d2447d88f9101e317437840e5885a265c2ca800101ca1f4408d89d119da33944268e110b8a045c09f889101e5045e010834d0e7636fc8058cfe81cb00844cb859500020bf42d2834d06f202643a4813f0c8e066c60480d31a7600d400d89d1097a338c6708ed5071637347428e93089a1d6c172860b037102ae010852901560d0407281510b4e1b2c5d080a101eb2ccc03840a180420d0408681510322017c607870507c212c42d38ba10d9600040bd81e7014a236c47287d121160bdc0508ced0392067408b40e58042) (q (ReplayFast.packedGroup 6 0x4340a88c0f0e7a21fc4618cb315be32ec5018cb11d0a064402f85750b020c2c267832111be088c0e4819d05de1bbc1588529014100a60248431004200440188329021a00ec02481510322021c014832100ab0c2c1ac85d5011216cc1e182550aca0152014c0210c3e00a43e585b11d7a32d46578cb308863b547498adf1c96274441a84cf05063a6c4c48ac1014b14b40b14029804200a2043c02100620434008832902a2064402f803b0b62187c02485750b0215ec18584cf064212944a18cb1197632d47428a03155e088411181c909c213f473d8db304aa2e545d181e11a3100c601080490076187c008853d063600c43f485bb1d7a32c465d8caf1d0a29fc749877b010e161414185d908520cbc2618e4b22f645e423189a7025e162c0ab4087804200ec024831b0c3e004429e80310b763af465d8a7f0fd2021c14185d9096213347258b971a760e1c08a4087804200440a8803b00920c6c30f853d006216ec75e8cb315be32c474285750b02021c7a080a1099a275c21740a1999e2762043c03b009200c42c0853d0c3e0c6c2dd8ebd19623a146598adf099e33444ec4053923e2a82018c03b00920c6c29e861f0b6210c401887cb1d7a03546588cb51966297452f8a611d0a3b5456f902f0ef6274441a84b7079d00c6010803b0b62012429e861f002205440188283012e06ac69d8c39070e020c28d4031804200440a8803b009215d4018832f012e37fc0d58ccb01fa34ec8238c39010e0bba018c5b1063614f430f84cf094a211c06a8cb314ba297c018403b804200440248d7f0076014c02484310077008401d810d002235fc024815103ca03fc05281910c8e265402f89d119c633846728e851d262b7c05080b90876174c07a8021132a191c4e88ce10876339456f8e111d26017c8678443172e0ecc3e88b45021602a47688e2f110a143205cc021021a004402485750b9616042bd85cf0616333c3e889d9106a0e2c03140a18c8e26544e88ce11d2633b453f8ce31d0a012405080b90876176407ac4b70986074a05cc0210c8e26544e88ce515be38446768a0319c2043400880490aea0c2c26787d103822d1411088351c6502860108647132a27446728adf1c2233847498ced14063b540868011009214dc29680a10876107c22680b908862e5a05cc4cf0fa22d141108211219e3bea050c021021a15d42e3830b199e1f445a28f7a80770084024803b002235fc21880538e9a10a44bd403b8042012429e80530b4a004401d80a106263d04382874d0e7626544e88ce319c23b546e68e851d2610ec22690430ef602bc4ec83f51d6e36d464c837706f62e5c069874e8143008401d801102a21694024853d1afe02843a683f312f6065c01b84cd01a634ec68485d900963b9417840a1804200ec024853d00a6169400880a102363d0439d899513a2338c6768ce11d0a29fc21d85d9096e276201dc049002200ec02dc02102a235fc3a683f3032e00dc69d8d09009638b201dc021009215ec2c0853d00a61694008811b00b63d0439d899513a2338c6708ce51b1a37347428ee11c222b7c82590430ef602bc54c8a951af627646678eb71b6a27a451d8abf0e8e197464c803b0c020a3202dc021009214f402980111afe038c22180d680a700840088d7f02f5004601080490b0e004430f83091106014c02d8ebd196232ec6578e8514fe3a4c05c80f5025e05cc00d877b0bb20cec261816922f629840ab846282e701242c3801111060c2430f805300b63af46578e9301ea04bc6598adf0f9614dc29685d102c7376c0ab8162825f26747d840f580420044184861f0092014c02d8ebd197629fc086858701ea1764266885281eb008405c80f500a60cec8bd80110612187c024805b1d7a32cc56f8caf1d2632ec42687cb0e32220c2c385290a6e14b409484cd1902058c8678157133638ba094c021067604341ac82e9029a37b411f914681eb008405c80110612187c024805300b63af46598adf195e3a4c65a8aaf197629fc5018cb11d0a1f2c38c88830b0e133c14181591bb614dc0b18157141a283c52e84ed10ca2b342128c8d180a253c22585c5190e01dc12388e88173008400883090c3e0124029805b1d7a32cc56f8caf1d2632d476a8cbb14fe1f2c38c810d110610c4221883510a6433c66789d102b2376c4c481ac80b716ec010810d0042187c1848dbd196a3b542d8881d08a9014e00888830612012430f85870a7a014c75e8cb1197632bc7428a7f1d261dec2ec8169099a12dc2618a5d14c221940ab8acf0dea1c52029c04900a610c42dd40538042012429e801111060c2430f85870fd223246588cbb195e3a1453f8e930ef617640b48c39096e130c52e8a6102ae21945678c050dea112a00dc4cf094a3ac2008c0210092006c3a68011021a0d0c2568053209a0a6a02ac021021a42441c740538042014c008834300360434256805f014a1d340248587099e0c1c3e8805500b6224409189a71ff640dc0858419056a14a42ec8869187a30ec2fe869d1d260694400405b80420d0c60884290765015601080530fa2012418384cf00220d0c00d810d095a017c05281250e9a161c07f87691bde2244091800f004e042c0fe80510a52176402a8c3b187e266c4d0805b1e622b7c31682d1219e428a028c0210686043471082a70562212c5b640118042) (ReplayFast.packedGroup 6 0x12d426080291fca21945c08d0f0b8a1bd42ff88430c0602c40784089809210c40aa8087021a022411b82b301ea263c024852d0a6e14a400c84310b0e021c0868011038e129419085b10f8232d45578cbb140632bc65885d10b8a03fc5448ab706fe17cc26c86ba86ff263c4c486f5120621945a981cd16d6237c033837e81ff006444180490b0e00440e384a5064216c43e08caf1d2632ec4268a0319623a146e6861f151e2b2c77e88df1ca20874169806702e202cc3b98dad1086456207ac049003200440e384a5064216c470e87c0810f00440e38019094a012419085b10f8232d476a8443115200440e3804900320c842d8861f094a14f406a87c1196210c465a8ed5197629fc6e6803113a22af44c785d90052021c07a80db1085006600c80111e0100660248431003102be15c8099017100660088f01009200641718151015e043407f81730886111e0a8822b022a16cc1b384458aca074a010c02110a506a601081a8845b0084116444180421eda191c021064510fe01086c0886f008433b437980420de20a0c021028110ce01085e6838700840e1442f80421da2005c0210015062e010818a8537008414d442b804212121a3c021068d08e6010823886db00841b6442580421312174c02105d10cc60108330883f0084422440d8042484a203c02110d50fd60108d3a838f00840e343ed80420fb21f9c02121ad08ce010823287cf00845e1435980420d621f0c02107cd0f1601091f08777008467f43b9804231a21d9c02122ed0ea60108f78873f00847a94397804246421c7c0211a310dde0108c0e86eb00848e1436b80423d5a1afc02123690d76010914286b700848194353804244ca1a7c02122250d360109046869700848a943498042332a1a2c02122f50d0e0108e2a868300847f6433b8042408219cc02120910cd6010905486670084608432f80423522196c02116f50cae0108396865300841f9431f8042302a18bc0211f750c460109004861f00847a0430b804236fa182c02112f502060108080829f00840a7414d8042053217fc021069105fe010817e82a700840a9414b8042052a17cc0210b810b8e0108d7e85c300841a1407d804201f2083c021020d0b6601085d4821b0084086407f804201fa04bc021012d02660108098830700840c141898042062216ac02119a90b1e0108ec08583008439d42b980421d2215ac0211aa10ace0108736855f00843a642a18042398a14ec0210e7906160108184831b00840c6418f8042063a146c0211c4909ae0108d6684c70084197425b80422cfa128c021172d08de0108dca84630084725422b80420eca0c9c0210325065e0108196845300841a6422580420cd210ac0211bdd0826010833a83db008419441e180420d020e9c0211ed506b60108f5e82ab00840aa4151804205420d5c021035506960108d4e8337008470a40f1804203c203cc02100f10666010844a828f00840a34145804205120c0c021030103f601080fc81f7008407d4195804236aa0c3c021030d06460108dec811700840454173804206420b4c0210331058e010844882130084084412f8042065205cc021033502be02484430042012400880190a7a071c18980af132a16946bf80e10236054405c805f076602a408a85750b66117409784b513a2338c6708ce51daa36347428e931c22113454a90e714c225bc874412f8042012400881c7062614f408d8054822b00841d983c31ee102e60108151035234ec1c38237075e107427585b2815f00846bf81e7088600c200cc0210022071c024858700320d0c07f80e11122191c4ca80b9099612d4260803b00be27446708ce51d2638440578acc81eb297453087f2817301242218021132a191c0868011038e012418385871fda00ec0c28055011300841d983c30a5238841cf822b09ed00ee010810d032237bc1b48175075e361c6698553070900660108011038e012418385870a7a006401d8089096a13044ca8891023616944e88ce319da3394742884d1c222a548298a611fca0284057d0e721d202962fe91f8814301bc0338dac811300844ca811b009214f400881c7060e161c02ac68b0bb100ee010801900760124221873b1b96017c1d9808b01520f0c02a808719c61e9c38d836d1ca60e7c2df85131ed5021e0108011038e0124260811b0b4a14f46e68e85209602bc54a8a9914c216246368cf90d2e180c2ff85fd13ed0156010811b0b4a012429e8011038e0c1c2c385d9187a30fc6208dcd1d0a0adc76a904b015e2a540a48a611f921ef478287830c0617fc37a89d0807700840248011038e161c29e8443023616940188891132a27446718ce11b1a3734749816b045e285c5674031804234ec0a686948053008422a40198022147c024401180420124008803b0c3e00c408683290052435c3f487cb00aa1614043917b10fe269c4618cb1195e32cc7428e9308762b7c231812f1672162c5078bb7153221fc82f8a5f041e37343e58b2f0c3e14dc0b190e90d7e006440040878042161430f83211d7a10a465791771d261cf443f812f01110156010803b002200c4194802921ae1f2c02487e9021a187c0a88191181e1cf443f88c3195e3a4c04390d100aa022630f87cb118632cc56f8caf1d26133c14185370149021e010803b009200a43f4861f002200c419490d70f96))) (q (q (ReplayFast.packedGroup 6 0x3bc2a285a51c7637a46f3893104da048c3e882f3129604146e68e852096410c0488169024a0be40a5802d07260ebc2588f8d1a22199c5578735168a222c3a740918022011c042833f0a8a000403180ef0b4a00f46f48de7020a3a14825812305e609b44a590431b6a1f444d3822900be0eb4331911518b22abc2ba8d1108760242082c7d1007a048c62d8c7d1a1634e45a285c50422075409b888b077902160428063808e08a40008151080a169c0648063055e2cc488a81691c76367403f822b04c225f2031c7d1007a0044323899513a2338c6708ce51f0a37347428e1115be2d140e085c50422075406189d90d3a018c8748be30b7a0e2c87080dd076a0d8c1ef40c38a62030a064c2b9013205a2023c229000200f444880c9008e09fc0be8dfb0162191c4ca87d113a2338c6708ce51d0a3b847088adf168a07042e2821113b21a74031883f0b7a038e09a86e8808f032401e88910452000400880ef0b4a0bf402389a70b2a04fc04282af1bd2107c0918de700be1f4419381051e3a18b437b4085884e0042023c17d002203bc064800105fa02142d2803d112208a4323899503ca038c27889c30bee15d47d68e9508ba297453084131b1a373474280d9051e03a44218a990ee63f4c6da89b119de33dc77f8e7b1cee311c050813b0f7a286c614837b008d079601e89950c8e004407780c900020bf404285a504520ae404c81f302d2049410a800f03ca36346e68e85051e0b948218a990ef611b430a8c49189e39dc8be8c0883cb00f44ca8647082503261148001007a004429485450a6215040c5827f02fa191c4ca80b10fa227446718ce119ca37347088adf168a070410880c385ce0e2c18680630e9d02c615c81e5072e041c10a403d802200f421a80b1018616c438c8705007a004411c837902a608940cb81690ea603042108728818700f40088435016200f400880c9023605f406182f0819300f4008823906f2032421680c2816300f40088435016102f6104829d065a0dac07d82d8816302c414e80bd007a00440be822502a6053c1cf804d084241ba178c2f1052a054c17082c1000208e4240814f073e1064027809c85e30b841608b2b1fe502f601e8011086a02c417885a50022151401e800107320d5c18a88cd017a0352178c011007a02c4178843501870a541718153058200046a1819702d21d4c06184190cde1b1a178c0b1002200f421a817c81930b8c0a982c10b4e44ac0cb8169017e1d4a058c03d011310e4008403d811200f407f8705016100f604480ff0192022401e80ff8e3216c46f4403d8022022401e842301fd00f60448705007a055407f82f11bd2379c05582ff046205a2178c089016603fe0e1811b02f902de14e82f08113004404484230022022405b80ff03da0d5421e829c81ff02dc07f861f011200f40088587084610f414e835504120a0c6f343a5870e0b521aac355068102de0448011084610fc07f808906360044077861f007a111c2068263094a233445c80d51962297c5308d8d1f0a373474283bf051e0a2c074884f1bae0f7c27080b7074a094a206c9bd053a054c1a0840d0ea601fc3f18098887f03fc044831b002203bc30f803d1106021421187a9196236347c28dcd1d0a0a3c06c852f109e165c40584e1003e375c1df891722020f7a07fc089002203fc21f42f182a6053c03f839e81ff03fc064c153052a0b8c160801104b605a43a9807f013202fc0618fbd05e203243634447802210f404440b185c202c20a7c0b902d2053c16a40ff8022022407f843f88460eee17082c103ce0d56206826780fe0b5207fc0890022108c04482c1007a02cc6f48de701560bfc118840c81570c042c384cf0bb230f461f8adf015502ce21e8010811300441dd80f505820a7407f83bb01ea0a74008842700220eec07a82c10c3e00f4000829d04ce32c41cc830901aa298452f8cb5155e32ec4268a031b9a3e1444181e103860a940aa8b3309e210fc1aa805f088e261c224844b1f5a177c22e80b301123f92225c1e1210a445a224c0010732078424381cd17b202ca223c3091a1d0d560aa817301a60b5445c8387077e0ebc1aa83de887f000430f8309157a343a1ddc1c3000200f400880ef0b4a0eec1cc831501aa233445c8a5d14be29846588cb31b1a37347428adf13660a2c1478291153202dc0d0869718ce3284229821113ed0eee000801104520b041dd837f052a054c0b4875300fe02fc061912b05e21b1c2d1907886ff05f41bbc839002100f6008853b0a8a03d438280110a76151407a82c1053a00f407fc5e51666109c21f403d802214ec01e80110a7600042a280f5053a0b0430f8267195e3a4c65d884d140632c46e688830732078411c85410a6214a445f8155166613c42f78575016607340e581cf05ce0e2c1868d0705ca05dc2fe90e881670c2416782d3047e02cc07f8173054e017c89440ff81a60b5445c82e5006a20243008db681eb0784058c3bb01f60b54115814f02d1006608683768023004400c8f008113073c41740878162180a024c44703da06a200cc0190b6200440e384a500920c843e08cb51daa22a402480110862021c0868155011207b40b98443045613943528cd2811301242218087021a00440e38019094a012419085b10f8232d45578cbb14fe32c46e6861f0b0e022406a85d914c2) (ReplayFast.packedGroup 6 0x2b3c09e87910f8e06ec47e8efd034a0b4a0ddc5350a5622440dd89010c5616a4371867f191906ee77e86b3034b0b3c09d827904ea1d3a09ec891168a41146d691cb039a286c09e8bcf17a2373415b8221043a019c140827d0e9d04f616982cf027609e413882750e9e08745018c7882533a9c52240d182a20342082c0910022011c13985d10ba602ac4ca8529001627446718ced19c237344268ee11d2610ec08282ff025208c409e812502a206448e3827904ea18b43a7413d932a0044023800b02e6034406983f5112200d4567874f141e1a6434f8dc4820b26544e88ced109a280c29480110fa2041408682e110ba0d74158823f033a0644111805f02e504164ca89d1020a10ec670411585fe0a6a082c99513a2339456f8e1119da280c6718dcd0a6a14ac00887d1208a36145228211168a282c8e5838b1b5a33e406d86830d7e16d42ff876a8123024476c40f986d20852048c0ab132a27440088047018614d429580911122038417f82b9001633b4670884d1dc23a4c83b8acd159e3d4450791cb0716315469280f9024a085400780f281f3026409783f50d5a00d44a5863b14da19fc37140ab80220b0405980ab006102ce0aa86d1046e25d411580f9120d02ae00880470052174406b82ff05c60eec29a852b00161f4405589d119c233947498e1115be41dc6c28a450422282c8e5838b18aa33e46b185fd0bfe27e2055c0d705fe004402382c100521f4413985d105c60eec29a852b02aa002c4c3898f0156472c4328c550dea17fc0598dcd020a034c07e83f5021216d412f867d081e3e2c37e4105846e25d4115808b120e0f0c1c4871a8167316c6858ccf1ac502ae24381cd141e084422d8d150782416c24c402982aa00a402dc3f5070e1ab42078b5109ed011e1148b2900b6117c10688be801700442ba804700b60d2c2c380ab05c60abc175825b02d2379411589b707ae02fc00540ab8aea004402d843d008d016e1148b290bee00f426b866c808f15d402385610079011e2ba834b0b0e0b8c02d80d7022a06a41fa8387083900f611491228023004402384230022011c21a80b3007a0ddc6f3403d807a02ac43f861f020a048c00880470a761f2c4618cb1195e37347428e93152a2a643bd90d120be279c6bd8db118c23f0c0ee830d0e5d02ce05980470aea0d2c2c3858104c60ddc6f3803d015621fc30f810502460044023853b0f96230c6588caf1d0a27643c58fc303920bba059c011008e14ec082803d024602ac190861f094a035452e8a5f10fe1ea46598adf027a02cc6f3413d894a133c8174137829a0ce2060c1510f1a105427e84a907c502ae0238011086a00f408281230022011c29d8377055e042c07785a501560bfc118833502d204940a8834b042a05344488301001e00ac0168c2b08fe090c12084b109ea176461e8c3b1b1a3a141498f31051e410c78684e1214102ae1bb8de7008e0ddc157810b0626169400880ef007a0414091853b0fa2133c05582f305c6054412d816900be01fc11580bf018204dc2ba85d9187a30ec61f8e851c221d1c0dd413782a225f408cce530829042e1708107868203ec16a822b029a05a2031c61f153203bc0318dd7109d04160238011086a0ddc6f440c385c202c2048c2e302a20322044c4b11f120ae417f87ed066a396406440478112011c210801081130244044817d044a00f443f861f00020e6431288c319623a146e68d8d0022041c0a885a701862cb4082832a818700f4048887f0c3e00041cc8625118632cc56f8cb5155e32c47428dcd195e011c00881c10422131c5a280c313b1041e01e809110fe187c00083990c4a230c6588e851b9a3634008817d054208940a885a7010a04162a2904b10162a6453080e881230044023842101122cc41578229008e000401e8011020a0d5c04888250b4a23dc47d879f0ff231743be81a5068d02460008047002202240828077007a048c04882af045213443e8810b1bb2279c0838a951a5e349c6968aaf15be2d141bf81c104220ef40a880d3032d041e0918a5d14be40bc6da8e9e820b2cc4114800102fa02c41ab85a71e5902460448b31045214a4755817d0b4d02260448046810b0e5c0a282f9071e041c05c4047800200f4023861f10fe18941cc88c3196232d46578dcd1d0a199c74980851bd2024408c8de70022187c54a8a5d15323db401e89a70c4a21fc3bd89e9026e279c0768db51c5e04143754119812200f4023887f0c4a187c0008399118632d4333808502fa08946f48caf1d2632c46e680110a5215046aa8b2d026e0f7408c89e50be5046601e89a7002221fc30f8625118632bc6588dcd196a199c7498541026e0f6408c858b19662b7c0ab8ac7151228f209bc03d134e189443f861f109e0a4430085fd1c5e1cd4082c591027a04da048c03d008e21fc312861f00020e644618cb5010a05f41128de9155e32c47428dcd1b1a32cc657801102a2169c0488f6d152a2a6453080e9054a2cb408280d30e56110402f87471ec1041656f803d168a07043a740e98c4a03bc18a80e9051e0a2c2cb846d047e1a0c7648253090e2eec746897c8123169c0a882250a5215146aa844101f60b54115906313b605a2042c03d008e21fc30f80010732189438388c280c703bc7e9828e808f000401e80110452011c03189a7010a0abc19f8b3104b6)) (q (ReplayFast.packedGroup 6 0x38e00580e304fe03d41608883132e0c24382810580020e640db40fb8272485207cc0032331038e07180010732002c441899705fa16c40db40e38016109c0088b2900020bf400589970b2a158408b818b07ce191c448813f096236740e0850107de1f440dd8d2313a233840828eea80c307b42d981511ca6116c12b8b4280b7082411882e906e2016a005c00b005300446cb400b802200a40718029087a01844ca800b061216c43648000816b072c10e4061805210f40058883061202d401485b1002200041cc81c303c20a944658b23197632d45018ed5155e17144e889871312263c05d805f04563b4491180a90bfa17fc6958db1172a36b40e5821b00c2237a05dc1e1038605540b982d501f612ea05ac0290022038c05a89950016186c2d88309017502d60148011016a038e21e838c816b002c30d802901de16c40088309087a36f40008399038632c465a8cb3117236347c28dcd1daa2b7c29782e51086034407184f1164602d42f885290cda20ac1478487077e11ac1ef40b58b6210f400083990c360c246de8cb51daa03bc6588d8d1b9a210c06882e50c0232ec42688b9110615d407980b513a21c344c78db1014236b4020869a81c7274410883ce81a303bc29f4091843a05c4167408f86a201743848ed880bb0c2c1a0814d07e900a601481c48093158427882dd1f5a0d9c07140298022023c014810d00ba01240058029002204344ba808f00ba02cc2d883090b0e008432580911de502ce0868209065a1c2435640918052023c2c3800b0612004402e887f132a16c43258caf1d262b346e18509141e093c2348ca680bb04344ba8907071205543688ec309ee0f0c1e0822b07c207b42df849b07ca06b2014c08f001600a418d861b0b6221fc38388c88053023c0088155005209cc3f3402982aa00a4005861b011e0c6c00885871b7a32ec53f85d909621b443928389035a0f9427b4029811e004402e802904e60342014c05d02a2023c0088029130e09cc84d40298016186c047831b0b6200a470e8ebc80bb023c29a852b0016186c18d85b10022220c2c38dbd196232d46578dcd0cce3a4c02e899500aa370c82f9077159a283c8e5838b18aa349404886e3237218b46d6860101d616da048c67f0e21017665a8ed5011e002c2d8801102aa00a44e889871312024402e8975120e0e2427b83c3078200343bf8369035902463e58cb315be32d455784cf04223a6c6688156811f0044047810d03c225d44838389012236749058fb70359024674c80f91f95023e0598011011e002c1c68883000216c41848a49195e3a4c65a8667197621346588d8d0c36069483b8acd012201540f281f3848629a416790130511079600585b100220e34441808f00020c245248cb50cce32c46c680b3195e3a4c0d28acf01220154507861b1976280c1cc81e51802058a0f2cdb30992068410e828f039603ac00240918c360c2404841a58016186c0598011071a220c00085b10612292465d8a03196236341cc858d0b2606444328c0502c5064626481a1043a0aec14440b3802202cc047c561132a06440aa8fad011e138c071c1d310da08ac1d740b38016038c008838d110600042d88309149232cc56f8caf1d260e645678acd141e142405981628323261c4ca836d02b60554207822b011e449c48340e3801600441c68883000216c41848a4919662b7c1cc81630b261634059cc011b6613243c940918002343c0e1400b8022365c0058011087a011a02dc3a5075d015634180e2801700446f0800b0e0a191c32f811b0132016c11b400b8022015405981c70122011c005827301a20c1c76c8191034a12d426089950022034444881c1038e27446718ced19c233946c68dcd109a3b847498e11159e2b340f2862b142e1b8c375867f0276083480d824305121a9c14241e5912207941218a6914ce0b3c0e7820b040e05820f2c38b1fca341c05090e71439077631487bd039e309a0d2c30703e617620c8c0b30ad60692059c2c1006202ca02ac011008e09cc02a4089968e1c9202ac1dd132a024400880470016034402a810d05c221742b58021056204f44e883071de233b202ac011008e07740688301001602440448891132a015417f823103e6176425b84c313a2338c6768ce119ca36346e6884d1d2610ec7088f51159e2b3451c81e5041a14041218a6708b60644167820f1ca605cc0e4865d1e4e0fd2106cfe508a6323468f85fd0d3e1c4430141f3932a1a2a0f2c24523460644069817280ab265426780548113077400889950122011c00580e101120bec02a41e381a604ba0eec011008e035c17d800b01220b0408a84cf0bb2310476a8c3f15be384415b8c3d18760b8c1dd815504e600a43e88cd1148a36141089045141627444c38989156e2b040ee81570a02090c22d8b771ca643020eec9890fa227b481889ef0dea36c403380a10f06428c34c86871921055e5058fe502ae31542ff8d62838b00440e8413d83620ba2082c89119c23b84676884d18361c4437440ab83c60fd41284091815614a400880470016174c2e882730122034408281c7027a06920e0c68320a604d41f841bb81423f245d88aaf168a17146d641a59642071c08682e110ba00ec158808b038a0cdc62e88f4827b22444ca852b0a6a27446718ced19c233946e68a03109a3b847498e1120a6) (ReplayFast.packedGroup 6 0x1f444e88ce319c233946e68ee11c2217145a2803d04fe04fc2d2804783d2026c3a780db0b7a380428688010eb500f6005802f006e2c7c1148dd31d56001473483f6800b002c00087d115f6191c4e88ce515be374c2fb84b1148a282452389e91bb63aac2948e11168a17146708ee119da280c6718e851f0a36342d282fd152a296c737887300aa00146d68cfd1a462f8401e80770972106a01ec00b00020bf40468d9d06c603bc28083df1e8e254a017c037045200bc13f80b0805f00dc017842d00162c7c11480011ba63cb4070402f801600f458f8229011a026405780c9083e08540a68dd3117e00bc016842502ce367428c804711f219ec44d8c96808f002c72f87d31cde233c4908a2e807b002c58f82290e4d00de0058b1f0452227c16088f711f200dc42e88491c2e1e9401e800b0b56054c81f90fa807b002c58f803704520b0444f88f710ba10dc00589be806f002c11482c1163e227c47b88f9006e1ddc000803d0ff21d843d086f1051a10b40be8112807b002c1148b1f0582227c47c88f700020de46c087d302a60c0a01bc00b0eee00040e180f50ff208143d8400b8246002c01e8aed006e2bdc4a2403d806e0d5c01b8047085a00f2023c00b03e62ba41ab403d806e002c01e8af71bcd00f601b800b031600f41ab8ae9094d00f60058047080a2ba40be403783fa00dc21081fa806f07f40058af315de2b9c773820d006e169c2b1803c841b002c5778af302f907f60058af304522bbc5738ae502fa304a0fdc00b15de2b9c6f0412380162be40058af115ea0d5a021c83f0c05004631286290f6a198a005c01100862514091804300222c8c0058432820b08947b340418d3219fc2cb400b8082002c0be89951122189418481048017004402181f3001610b41ab41f384522c8c0f98fad0aba3faa0f9c22916460af401e40418082002c21a804100861c7c00541e58a6a18120bbc3010a561962020c04300160d5c21c804082532c8c11482c10d890106094804306ae000400881fb0732002c00080110ac2010c591842b11060c243a28077023610b40f2832b196232ec65a861b1b1a280c4268aaf097240242e286650bfa05dc25885f10aea03cc0208b55059e08041448287028a036c3558509192226c20bbc11b0016000403b80110ac2010c591842b0612079465a8aaf0cca17f41b785c5085a0cac65d8a03201212e46578e931daa21346588dcd1b1a186c44188df0446073c0e586b703fa05dc14580db0d563f244d881f3192105de0218011028a09f428487230bd643940bb41fd80020c2446f81cf0b1a45f47e48145191a036c41541fb8ac22c8c11482c107ce354c5298d4c8253010c1ab81290281079e33881e387ea04ba0e2ccbb140632c46c681a120620a3c02f81e2829704340d541238886002a04ec2e11b02235c12c82f4806f0abc16f82e302a205a40cb8221006e10641fa8d09009623443dc40438086002c21a809c81cf1f1434f91a9148d027604e81c481cb048c29581bb2395027600584430085013e0a882e3052a0b0419981e706520fd4027804b2312039404e40e38c8e20f2021c00b0022038c0a58043084222aa021c1fd029605f4000839901c6002c26880110c360c54106871900ee3af40fd8cb1197632d46598a03155e2b7c82288df1142198c1b78ccf148e084452280431df62454073420d8296004477341fd8002002c0088b290452052c15781fd0ac6217418b803d11ee126c27d845708ea11dc7ee8a8283fb052c157822901c6002c000801103fa0834110842102a108860cb816908321d4a106c2af04522ca410687d3113a350a106c2af1c2e1ee488588fa83fb052c0be41fba0123a0c068414b81c604a621c800a81c700446f0800b002228c4000801101c6052c1cc85b1021a002c2b084d10612220c524847d196232ec65a8cb3141e282c5068a031daa2abc56f8a47025201dc2e2836f11be088c0e5819d08da1dcc1dc890b104a092a094c011029616c4094414b821a07842b08b29007a2174255831681c7002c0088a310016000426880e307320c542d8861b119a32cc56f8a45141608445238cd1196a2abc65d8a0319620044441814b00ee41141b7900911be228448581cb0495052e071800107320c542d8861b119a32d476a812991520502071c00b002228c411480110ac22ca42fc8001001600f424d84fb08ba115c2ba84d105fa170c070811b00ee1f440fe80e30296265444881c10252282c0d3825d023629a4533820f0cca2d6c4e841a783763f920a5c15503ce0b041fa81690da2013c0aa81a6828b30b42a440e38016084476584b8816f07b41d9816902960b52042c1ed05420212014c1ed016d002e0088d970016109c014409f8cf624dc32940298016045c005843101c600a40058011044a15847518305013e1c2404c81fb021a05cc0a282f906d20e147108aa707aa095c1ae41fb805200442b0809f094a0c5407180290022158404f8c71196a3b5432381fb0015038e00580e3022f10c400040e38016109c00584310052054c00882251d46038c086817304560954553835c81c7070c08b800b132e0c5430d8d0e8053038c01441e591061c6446541c58022378205cc10d041202e2071c0e30862002a0dbc9151479069617f82c1065d04ce099905082af190c1fa40e381c605f209ccaaf1761)))) (q (q (q (ReplayFast.packedGroup 6 0x115c1b3856703a609a20e0c00b05c61d843af88490ff222b204ac30502a208f404a81a908b607bc1fa409f8156001404f8e548227002c1ad884910aa3f541a7409f800a110c04f40c59b061aa204fc0ab1b2e0014218809e811308c4106836709d2022204fc00b013e046c0028b09015609cc21e80c505f60b8417f84cf0fa2044c092817f02aa08540c1814d001e0da41d7825d09f2121c2508e0510e63f543b2824f1882092c0e080e50bb1092e08d857904a5035e08d8bb1043a274416282c904950316002843d015609cc02e823d041a035c42e856b021a0d740b982b1018a28143898ab2841b002c02e823d1c06096c10a818106d2053412e88b7075d035e0058005060202ac139843d00ba08f406b809f02362c2426787d1041a096c09282150302003c1b4814d075e13e424384a104ba38144398fd503821d94072824f1882176212ec00b138d096e0058092841b002c04f87d1000a133c0558273087a017411e80d702362c242bc820d022621cc7ea8125042a1d94007825384962742127c667155e026c3748b45107d092e6768ce114063b8407c809b107e1ba211ec00b045606144e383cc841b002c002843d00ba02ac1398e03022608540c08369029a0ebc27c84a123e5053610a83691ca610242aa8e208227002c00280ab04e610f4049410386022f1c5d8828b03ca41145aa409f800a10c400280ab0226002c04c82b904e610f407a812b042a0534081889b1faa236430e809e8207002c70182b9020623c44e38e0513aa233a081c00b02063602095c00b0c321472089c2b9000a10f402e40ab800a044c0558127085202fe00582e311460abc47b85b902a226ec17a819702d216b440a80bf05321d4c2928a9f1501049e2218004816f002c45182e3057223e409588f68157002c08988a305c602ac15788f911ee096c3bb8de9024e1bc413380b6824f002c3bb89310ec2204c3fc823102d209b44d68ab5145e0bb2055c005087a044c171800515fe0c140bd870513a2339456f8431015503c61268b7d01e102ae00582e3060a0b044518aff0b72054405582f5099e1f445228a0903d639bc4e0852510422a02089c0050226049c10682218852002c15784cd1376251c4828741123e247448d8bd7022a0a3403b81e90aea380c108856505c204348ff842f056108463e8830715fe14f42d28e8b0bb207f461e8c3f01d6036c74282b7152a3f245318b4883d3002c20b8d8903d60f04686413180d207a2093c131041a049c38a420d8226081691486ba8263002c089800515fe04c415789bb12621c54085853b0b4a03bc136895b12be257418881fb03fa00b611882ff026e0cd40b48215005600b423f877f0b5e0aaa0fec301099e1f442ec8c3d187e36346e682b715be05dc07c81e983d229120fdc00b0aea15c472991348263001421e813083173a3c2b64131800a2bfc089811b13a2339456f8e1119da29fc5018ce31d0a373409882c1024600860868021039a0c1c0c541cd821a0b841188359027a0ba40a6836900a2185c23f418b95fe046c4e88ced14fe05646728adf219e38446708ee1109a280c6718dcd0fa22d1441a85c5148a291c6ed818b0372176450a8a8d039a1d3a0dcc865177204d40dc41cd839a28545098091043a1ad444386910c0507a63978a110e9d062e2bf816f1fca2ee44bf8055035e0b2410e4123800a2bfc08d89d119ca38446708ee119da29fc4268a0319c63a146e68d8d0a7a1694180904315322a544f4812305fe062c2ec84b703d2090c0bb8a63051203ac06d8ee3111a217a0f4c9e90b4a046c1c58d2502ae034c1ac81250373026c0f48b9883170c0408d85790afe05bc1c58d2502ae034c07580db06b242845dc8125051218b416186ea82af002c8d180e314dd048e57f853d0b4a2a644f483010236133c3e885d902b203e42e2857f024504c6005811b15fe042c08a853d0b4a0c0426787d1152a17640ac80f9106a171452d85750afe384c091c1a701b606e2089c0051872048c089412788460012091c005086237a2089c0051bd200f621e8005007a0bfc26782b902160c042d2853d01322bfc07a864713a2338c6768ce119d636346e68e8514fe3b8454c877b152a17640ac89e90afe044c44688871731044e005838b1a4a044c097812503d21ba43408a6e82271694069816b008a28443df81cf0c6a1e7207ac00b01320ae41468157046d00f6002843d01c10016005800504522c7c01e80f50842002c65e87e113fd03d601e8005024e032621c8356807b002c0028229163e347427883570c921092002c00b04522c7c01e88a3006e001402380b1085a0aba058c00b0b56228c58f8229054608f447c8e170f4a1e8c1db40af8016472201ec17d007a0014114842d008f002c3d8403d8016001458f82291ba63aac2fb85610cda128424e8e09138e409a002c00b163e08a400288a3005e0abc01b842d001616ac4518b1f045200042128d9d09ae355428b85191dba0b1a01bc00b0b560d4c0a88eab05ee11c424f8cb8805f002c2d588a3163e08a400082a311f21ddc01786f10ec61e943d189af1d4100be0058815102604c4737400582fa002c01b8b1f045200bc15c800504fe0fdc6e98e691d55001600087d10c8e2bec4e88ce51c222d142e28ce11dc2338c6e685a5000a04fc023402f806e191c57d8001005e) (ReplayFast.packedGroup 6 0x180c63c8bcb14fe0a2408585d8824f002c4c382fd0b4a14f4093806700de060c2ec8575119e07ac52d8a09152a34bc6968eaf02f6083c30186d3107e1f1c32e41838016019c03785a5187a30fc6e68e850e5e2a6454a80db14b602845dc8da51b6228244f8817b0f05057e033806f05fa130425a85cd0426081c5aa809d051202845e08bc71b623cc475785ff059e1b5c3014021801600144cc8ed90a7a2c0c32389911316169417e8b17130e057c25885cd0042060c5e78c5b000e221c122867f0246414c16780eb041605820c1c00b00ba024c6e68e85045e2a5452d88cf19a60e1415a83ed082205ca0afc00b0a7a2c0c32389911316169417e8987024e001c44382450cfe048c07580db02c205c42ba88cf14b6057c54a417185fa176461e8c3b1b1a3cc410f828882c3191c3188b450bfe0e02091c0411db63d1a003c00b21ce02942d282fd000e083c33086d30dba1b843018c791d5e2f2c4268d2f203a1532010c0051db214f458186470b4a0bf426084b50b9a00844438033848a19fc01985ff0c62180c105914b18f100ce33f875709fe33d443289f714c6057c54c4021801600144cc8093096206b425a84c102c23b6429e86471322262c2d282fd162e261c019806b000e008462d8c63031e063447381871b1a280c1d7851d0136394c1c38aa9033a07d43278d8b0ec61e242fd872d01b605c4091406b85fa1f1c3de8217041e1d6c04e85890486048c0c14033801612c404982fd162e00144c3875f00d6063c0c688e7030e0ebc28e8cd3070e29e41c2850308f600cc4ae800d104602a411f8123000e439c10b820f03070a243308bc70da63abc301412385fa316c6318d8d109a03f4144406b801600144c388f1102a204c40888cf024608ac0c4818300d505860058005162e261c6f98b9f0016334c5258a791b49049e0058c5b18c63a1453f8a9511821762010c00b096a1304258853d1606191c2d282fd000e316c6318d8d1b9a3a14501884d01362a5452d88cf024608ac05480fd048605c44218094800f439c0b040058042049c7808005086a001a08ec00b162e0472093c127000d07be00582c1162e0b847f9410b834205ba003c0211bce042c0108005000e10c400581dd8b72054466981a9801627048cd40078042001c6f3411d85c2370442b91ff1faa1f52003c0070862001208ccfe510ca02846d68be70276072c316837d1681001e010800701ae042e21e800481af002c58b809300aa137c6c385550b5e0f0453a8527023a074c6948e0f102a09943094055812606b43924007800a10f400580210126001c170810b007608ac0c283c303a615947228e030231001e2d280050a7a008476c811b038e0c1c58180550582001c4e88ce31b1a035c06d911081af14f45818307023627446768a7f0bb215fc0ac85a519c63a1454c8ce51c22280c6c68ed5035201bc03380a117723f944fa81a10512035c12287bd0f0506a62bf85a50a7a0c1c0c984e1033e02540b785ff0c21064e14482bb043105ee44681dc813b000c06d828f1db61cba04ac5a50a7a2a64270907b1fa5001e02a82c10b4a001429e80211db2046c0e383071606173400384b513a2338c6768ce51b1a3a144268e11152a334c4a58095042601bc0338f62812b002c87380a521ea0a2410b82010cc60b2c36f82ce8127002c1b48367042a024a02ac00500423b6408d8b03012a1a2c02a4095801601742d280050a7a008476c811b16062c5c25885cd13a2338c6768ce51d0a21347088a99152a278c52d8095024601fc04e889f051a272c35e8da48247002c7018367075e0e1c20881e2813b002c0e38b1700be08ac0c180a90786027452c83a715aa13da04ed0e70f6637cc5a286650ff6143204ac00b14b612c40108ed9000a071c1838b17012a02744398b9f1faa29643b28cd314122b4c4a5840f03ba43d43c6812505a103f610086548137086c1478289039603ac5aa405580ba1694002853d00423b6408d81c7060e2c0c0ac85d90aea15fc4e88ce319c236347428ee1152a296c02a822b03060f0c1d3841480ab002c01080951db2071c58b8005013a21cc7ea80550eca03f40978125042a026c37586e9001e18b441f40fd8b4a14f418380d302d607943de81a6813b002c7524095801605544e5815b006208ac097401d8016228c17085b902a2007417a8255071d007600582b90742228c170819305ee027416a81f11f71005600a801d044500860058095163600841028b10815703f41a6403d84aa08ac0d440218016008417180951636001421e817a8043002c04a8b1b000a10c4005809516360014221800b012a2c6c002843d001600f41dd80c3012a2c6c5888021000900f6005809516360014218800b000a025458885a516362b9401e811b13a2338c6728dcd1c2210f42218123113e0b040aa828d13961bfc0d286270cfa1f44331859700be034c11b403d8016001404a8b11163600f40058095024e2c6a04ac0050156025472a41c180160eda04fcc9313f1025600284310016001404f88a305c616e40a882f5012a095412b8443016f002c0a885b9045606a416a810d070e418c20a89c107a5025600580ab013e16e445182e302a20bd405b800508860252096c4cd06261f444dc4095801605442dc8095046204b204ac00b11460b8c2dc815105ee0bd40e0843d012a)) (q (ReplayFast.packedGroup 6 0x17dc2af8bd90a9e1274250807a800f110c2188006802b00541b1405192fe03b418681af0169001e005800305c200144c380070a5210f408680931c4201440e98385078208ac0b9821502ea102c0df81bd075e3f5422d84a10d761f6a003c43d0016001c00180c30fa20eec32380051322262c2678b09060e0b844c3810d012601fc6918d051b6217fc0628c3f18e634b42ec85750af215fc7f2845d13da147452381751a22105c557865d0da6180c41280950016026c87040c5801617fc323800513222c247088adf0cba36145228ddb0c52278c588885d04e6287c2ab908880ff002c0498003021a001c06187d10776133c584830705c200144c3807f187e34b42ec8575011621742b58d6d06ba2db4710408b8c8e262c584808b1a222abc05684ff0bfe1dec32e868d0d3a18a464640ad801615e4690816f13d21ffc54c409b8d1a29ba03fc0930006043400380c30fa20eec32380051322262c2678b09060e0b8415b8e1115be2d142e28a451b5a02a409a8683045605cc0ba809b0bb201fc61e823f015a091c6e690d306ba0aa48678ddb033a1e6c10e409b80160b8400289870aea105c045885d012b35b45b6835c81172c246ed8835022101fe18385d918763cc416582d1039e221c36e820f0cb9000e0058007000a261c001807f04522c7c21680af1ba617dc23884fb08b212742508f43078e36244b483d303d2158203fc443000501be0aa86ff02b632b40d48ec307ea1aa449582370ec219441c7403b81d6080a001c00b000a261c001803b163e10da01dc431000e000c17e843d0016227c1608005130e055437f867d051a189c04980f50a3a00842ba803b0a5214f40e98b1124522474062403b8fa2046c2678b090bb230f461f8dcd1c22198c02f823701a6165c2d28272804327140ad83f5045608da001c00b000e00144c38999000610f41148b1f1ba622fc2128d9d09ae14646178515226a24a47a14003801600144cc800304522c7c7df400380420fbc00580211622001c0028999130e000c2e482730016024c29481d304561f4426782fd0a3a049410a8109029a388c1d78725076213e448d84871c0a039443980db04821a0c5e990528007002c00387d100422c442678b09000a2664049864705fa261c1398e030a3a049410a800f011604240a681d7075e0ec427c8487094207ac4398fd50eca00ec00185d9187630fc7988adf01e627b46c240038bfe1f4426782fd0af2000c34c806f00fe06844f68a471a1634546c68a03050a0904048407f8716069c3ad82410d062d9c3148e110cb901be34c82fd01b609dc04889b1175d000e2bc87d1099e01bc0d3800301b609043418b69020501be17e89ed148e342c68a8d8d1406064201dc7d1099e2c2432389911316266417e83eb09fe32545f2837d00761a6464681cf1e260bf42bc816f0376068406d82410d061e1a01dc7d1099e0bf401d81fd0bb2036c62088371b5900ee17e857902de06ec0d0809c8043002c00384cf161200144c882fd0b4a14f401082b9007627943bd8dd91a6634b43df87c9179629fc56f85d9147e15fc7848a1f034233f41448245182900ee01080990a7a16942678b091332191c4c8898b05fa0fac27f8c47189e34845ed803b02de176461e8c3b1b1a37347428f3120862a54037817702ad01be06980eb025e185409286030dae03ca01dc53d0b4a133c22e89e9034204ac54c82151a66003c1b0846e804314f42d284cf16121f446ec89e513d20fac27f816f042207f406d80a0800f002c0108b17000e00140f7899908860caa010c00b162e001c00281ef13320cac08e82e1130e10f40058093007608ac0c284450799001e003806f0252110c010406f8042001c0028999088607ca035c2450d32010476d828a8067052409c80a48043001c01081d1087a04a2010c007000a26640f9843d01ad001e0058b17000a261c00384370886002c58b8005130e001c21b843100162c5c0028987086e10f4005889f058200144c381550dfe0a3458b8ed9006208dc03f822b0d7a1a8c3528fd6800f002c58b8005130e266400384430452374c05785f71a9a146428a8390800f002c0028999162e001c6e984f10849001e21e800b000a3b6401088731faa1d94003806700de14f458186471322262c2d282fd02be042c005806700de14f42d2806b0af215fc0198dcd1d0a1cbc54a80db072900ce033806f175a2f3c04a85bd0066024204ac2fd048204d404e81ff0599024617e89b1211e069a035c2fd0bb230f461d8c3f1b9a3cc415b872f20a626c42de809100671ef43ad40078a7a2c0c3238991131626642d282fd130e00cc00382450cfe048c07580db00d615e42bf8095175a026c7e440958a7a16946c68dcd1d0a0a2430185ff0129026e00582fd175a31f408c845d034214740c98125178e1b9475786570c0501ae17e86470a7a262c4c88b03000e048c06d80eb0cfe09142d285d902e230fc7088160800f002c29e85a505fa001c62d8c631b1a3a145018a7f152a17640ac857f032629bc0d0903c806714f458186471322262c2d282fd098212d42e68033096a130429e85a505fa001c0358c5b18c63634501884d0136414c0cf80fd01e604ec5aa40218016001476c853d1606191c4c8898b0b4a0bf458b802100de019c0af81270217091433f812301b602845dc8db10bfe) (ReplayFast.packedGroup 6 0xc6598adf0c361294264879303890016001800b000a00840e8817d0092070c02381e10c3616c418484a5160e23346598adf196a2abc76a8cbb109a280c0188561162627444c38993131a10041ff83e900e217c402f81b280ab1b3c001404980060c24010817d000a011c0f0861b03a200c44cc85b1094a2c1c6804031801605b4024402b88623782010c021000a10c46cb4021801600144e3802102aa00aa010c003000a00c42b5810d12ea024c0e9822b120e1ab44878e21078237842d88021099e2c2c18484a51102192c3848ca708fa32ec65a812f04e6280c4268a7f0cce3b54557812508b627442e28487131601542bc807b039e1e5c10e82cd0dca11b43418df680f7002c7848a1f13da439202ac0030612176416885070e8500c60058003000a0d4402e83ef1bc21c240aa89cb005709cc28e40218006002c0498b0f00aa137c6c384eb0aaa16bc53a83c11c42271c2778030800b000c18484a50c3e001457e8021005601fc13f817d047216c47d08d0f197632d465983ff13262634200884d155e2b7c4e985c500f631546b185fd0bfe083c43c80fb21460b4203fc02108621c5203dc0030016264c57e8d051fe23e7a038c00313a616c425285c5061240c403d8ed08057000c1848005004200ac0be85b1094a163c65a8ed500e22664102837880f7083c43c80f280e3000c0be85b115fa2742015c0030c3e0d4429e85830506189438c83308043002c010802b00af26ec00e826c8057000c010800515fa187c18484a50b62233465a8ed5000e007435d4007800e000a010c0030016001418484a5005605f42d8858f196232d46598e851daa2b7c010825d00ae1c240aa921d1f5d015e0058dd3012602643568167081e06a45ce81811c410086001800b0b62374c57e861f13a2261c0b180211802300c4c58991193e328c65289e50ef62a3c6b285090eb229ba015c0030016001457e861f061212941a8853d099e01743828195050632c465d8cb50aea36345018ed5032205bc60281991676035452d83251b12233c504887308f90016002802b005a10c4780404f8016000c30f8d8903d6296c40c80d5150214a4291402d801607846ee402b8006002c0028309094a00b4382805702fa3474580858f031a32d476a802b19a601c41b38dc9009e037a038c00b07360e146e4804f973a289402740578862379a016c0030016001418484a51e0216c4580858f196232ec65a8d8d109a3b5421889d1133210041ff89d3005a0da41b383ab0686372409780c702d500b60058003000a3c0418484a50b62163c65a8ed5160232c465d84310056274430f83ff109a10044e989991db22abc2e28cd31b9a00b40278dc908ba0e6c07980d310f218cc172404f8016000c58c861f1b12031c52d80d4805b002c0018b191a3a3c042d88a25173a42741c28ad701a605fc49d88b88057000c58080078b620c92002c005000e334c00ec00b021a024c2078385028615cc0eb40078016270466940058006002c049861f061212940028ed91ba605f458c80c709e21c6406f8b01173a035451281671eaa3b5c52d8e6f0f5607da002cde70016000c1a8800502aa272c01883e10d5e08aa002c08f0007002c002898700062c6c157800705c6228c47b88f9003a32a41a787ef1026040200ec02d00060abc003801d084600aa016c00b00062c6c157800705c6228c47b88f90eee00144c385bb1e021c544a387f917ae3782015c00b000e228c1718003055e2c6c00289870b72054405f82f703d61ebc3dc400780ae00ac21180068057002c00182af1636013c08981150e8200b401587ef128e1fb2015c00b0006013c1578335026e0b5408a8b1b022600144c386b9005a0f44090802b05b20bfc47c889b075100b6005804f00060abc08a8b1b022600144c3802d0d71013e02b80070846013a02bc00302f9013e001817d1caa002c0018005130e0abc00387410d72257402b804f113e055437f405780060abc1708107023a251c061404f800e000c0be84350016169400380ef000a261c0018b1b0d72256c4af874102fa14ec6f38de91bbe07ec0fe40078016000c58d85bb1e021c546f0822100e1000e0038003022d001e00380030c0d001e00580071146000c17f85b902a20bdc17a8005009e35bc16c834c800f000c00084310006000421e8006806f2c244c584ff015900be118818b0001001e0018001000e110c0e640078006188c00182ff0112002c0018231012600041808005034a26444c581c705fe038408d81151612261c2d2853d000e12c426e877f09d216bc1e0825b03ae049410a81810712003c7108519226a236c4758ae3141228bc3c587af046a067404e802f0f8a00dc4f2877b1baa28fa01bcdb10d6a36b4646862d110e091437282bf051100be4c8898b1612376452289e51a1634546d88e8514fe022c2ec40078126071c0d689408007002c002800305c6228c0038b1f006e2664160801d805e02c2003c4310006001c21e800b1146054417185b905ea095c12a801d05ee00144c3810d003205cc76180b70096028c254874b004a39140bc81ea800f10f4005800311460b8c2dc815105ee0bd40028987009e35bc3c68ec3078212a402b88ef04d1000e0058005130e000c1708007163e01ec4cc889f05823fbc47b91ff0f461e843ee833d1b4901ee0058dd3015e))) (q (q (ReplayFast.packedGroup 6 0x5c0be8d970a76187c0188b0b06121c6475e8283196215e42bf8e8500e900560058003000a005c0be80331b2e14ec30f8ec500622c2c2678309094a231c00d8cb1197615d42bc857f0b060f147c28e8514061e343bd8a99076227a44f3816f1fca2f7c024801507bd00ce01980030016189400b817d00622c2c184864b197629fc5018cb11d0a37342678005094a187c29d80d51532056414189e913ce15fc2298fe51a3e0124413803e8093000c00b817d0062133c0028309094a03bc0284033802e365a018c031002e05f421a80048063379c00bc005084e001421c800b000600c402481e11ba600cc58380050b620c2425280470c3e250c6588cb519663a1476a8adf13a2261c03181c3002e1dec4f285290f75005e00580030b6200cc1848943196a3b5458389d1094a187c02a88b90db632c46e68827109e26444c5888119662b7c1f58637189e25fc3aa82d7002e185202ac0030b6200cc184894319623a1430f8b07000a0f6c3bd8a9907d6279c02a40638006002c0f081071ba61c24116815501760e8c7d7405580062efc62788810b6200cc1848943197621346588dcd0c3e001406e80ed061a185409d81cb0c06200c0874049800a10e40058003000a03bc30d85b100662c1c18484a5119a32c46e682e51b1a14bc0688cb315be32d476a8cbb109a22e40188049038622044e886db00aa005c079847908fa291c24a890911290156001800b006201240e184a5000a16c40198b070c360c2407788b9119a32d476a8cb11b9a038c34189d10db6264444082e51b1a14bc0688cbb109a280c7e4897908f20e2c079860d12050126001800b000a03bc30d85b100662c1c18484a5119a32c46e682e51b1a14bc0688cb315be32d476a8cbb14063a1401886011a1e1c8c4c380f70a8a202c41580d914de347c229824d097a03e2021c1a30eb500ce00284391db2000c0198b01000a00c42788043084e002c0aa89cb1f3a3eba021c003001600cc5808005006200b4077861b09e216c418484a5110223146588cbb1b1a373442680d105ca180402182dd079615d403d40438006186c00285b101de129444088c5196237342cb868305ca18042fe8827061236342978cb5155e32ec5018b01006214a43368487168a458c04840339db2001401984270006002c0028309006200b4077861b0b6212944668cb11b1a14bc7428dcd117213c41e58155139614a47d7882b1f3a202c031895119de345c537403380060014018802d01de186c2d88309094a23346588dcd05ca17f442188b91102038c41386831b6a000c252869b1a1e02841f54031887a00160248de1001600c400280871ba50016005800300e22c1c252800509a216c41848049006201fc30d88cd19662b7c52380330282220423e8a091976280c0328cb51daa32c46e68b13011201b402a898703d6362453988b50f16022c48489eb0085022e00189910c360fac01d873e8113000c00585b1000a01c42688b07061200c4024807f00660504440847d1412129430d88cd1976280c0328cb51daa32c458990090972088c7a688a1033e20fc5aa8089130e26446c48a1f14b633f46488c14811319cc001407f80161584589810d03c20c5c7558dc9095611cc23a88511c422db415340338006001403b8071160e16c426880490612129430d8033119a32ec65a8cb314062abc56f90090cc60dbc5228a47122a027c04440719e020124002803100e20504216807e810f10b4002407f8006002c2b08b0f1ba6448422b84f280e300c4024800500e210b400585611ba605544e58c45224101c6001800b000a01dc018802d0c3616c418484a5110223146588cbb196a3634501884d155e402425c85c500d22d5403885751ba601ee09f80f280e3002c0018309000a129425c802d2012186c0248561161e44842f88501096205147e480db0515012600180050612129430f804902fa16c458088cd196232ec65a8cb31b9a280c76a8adf00fe13446ed8a45148e01944e8891113ce01c403d837907d613fc6278d03011201b439f8dad0c2a021a044c0030016134418484a50fb101ee0058003094a187c18488cd19662b7c26384d1148e32d45578cbb140632bc03b807b0b8a19947a684b904462cf43488f1f10f21a1c5318c8680e3000c0be861f16020c2425285b1119a32d476a89d119662b7c2688a45122232ec50180651bb632c46e68d8d00e20de41f5898b0076240c32d82e50e7e005c34740718006002c4888cbb140613440328cb5155e16c418484a500ee3d3425c8071204a198a03fc04902fa0014216800300160124002817d0c3e2c0418484a50b62233403f8cb51daa32c47428dd313a2261c04484db07923532044c0030016374c58c861f0a2101960018309094a0194908407f8006002c0168b19196a2abc6588e85160216c430f84a500ee41a4331836f085a261c4898dd300e2055466b878d202a0f042948fa880e3000c2d88cb5155e0dbc034879500760faa024c003000a0c2458284cb006201c43f48943197629fc0ac80490b7601ee0018309128632cc56f8cb5155e32ec50184a500ee12e411190cf0b8a131c78340498006132c1848b05128632ec53f8159140632c46c6861f094a14f41418191187215fc09680f91fca073c024407180623c02024c0030c3e0c2429e803b0ded00c622180048043) (ReplayFast.packedGroup 6 0x134403b80110e8e2d1446f836f04dd00ae001800b0c4a129430d8005001a16ac0108225163a17dc00a801b1d5611c427d84a1093e070443988c5196a2abc65d8a03090e0c5426883f30ac201dc0088747168a2bf446f847d1752287a010c015085a10e400580030042006c58384a5002a134431283150c3623346598adf148e003465a8ed5196237346c680050b5608940a8838d1bb6279c4e884ff1ade0fac5de838f189e05cc06988b905ca0104341811f0c290086001800d0c4a006c5838015062a186c25288cd196a2abc6588dcd000a089403b8709002210b43a380a506de054435a819701a6165a00dc00b000a003400a8b1901920412006c015086a0054214800b00360434002800d02a622c40f685b913960f846bb81a902b60bd4761804d095209640fc87ad04d5003600a8435002a10a4001800b003604340108b0b0c4a00140f68321002a12942dc8151035200a400c8173088610644dd8ec3009a00340138de113c22a84494804e8053002c00285b9021a00140f6801502a205cc1c7808107860954060401b805214f429c801b1bc100a60018029002a006c0158719086a002c002862102a622c414e81e71f2500ae0058003000a00a40a9861b003622c414e8f931d8a008400a8283086a10a42ba806e8053005421a801b0806000c005801b0c360c8431284a500422c2c4668cb315be32d45578cbb17d6280c00a84cb000a0a0c214857502a226ec0d48ec306e61e0403b812d208a0e743a3900906de0d945f184931a0e1bea010c0150852006c00580050b72054400a843503523c0a00dc443002b002c0028015044a16ac00d88b102a600a40108b1d1aaa38ec2fb8471197100a60058b1909e217da010c0030016001400a801b1162054c0158315007e089402384a50b1e32cc56f8cb11d0a2c0401085ab05ee072417a81c30c3e343c0ea898707fe0fec14f89e50eea00a429485330bde0e2c2588d9d16e6149434940298006002c0028015044a011c30f801b03862c04458815300560c5468780210b5600fc252858f19623a146598adf130e0a7c4f28f9f1b1a0bd411f82f701aa0a2c52d803b15c600d43a540218016001400a801b1162054c01585ab044a0bdc17a87d71396394c1c3878d03f21484065876104d1006e0058005002a089400d8021235e109c014402b801616ac11282f504aa095c1158d9d02e60a5c2f740298016000c2528005002a08940238021005a2bf430f8625005233ac75688c310e616ac086855f0bde367426b8257006100a60058003000a00541128047004246bc00d8999005a2bf431289d08043002c001801b0c4a001400a8225008e16ac25280210a52031c6aa8afd108e2c743f88cb48043000c00583150c4a001400a8225008e187c2d584a500422c7404685f701de13c46ce8afd108e140445c80d519621a0c340867f1b1a29bc14590fd1a4500860018315003618940028015044a011c25289991602205a00dc00b002a00142d5822502a2006c00b86cd15a23b0c22584e300c1006e0028015044a011c01085450016000c18a8625000a00541128047094a006c3e68cb11d0a37346c68afd02a2187c2d580d515320084077828b0082143c0744021801608940a885ab04ba32aa00dc00b163213c41a940158042108c00d8005002a07b44ef8304803710c40104015802a008429c853d005500560108005003600fc00a8431005100fe07f8002802b000c005861b000a006c0a98021002a2c2c19084a5050623342ba85770afa32c46578dcd084610c41fe83f9053a07147f2803f0c4202640f1403f8006002c002829d1d8a0cec33e815311623e4c313861b0b2e002c00281531162034c06d803b025e02845ae822b0392033200dc0210846000c1908015004210c43128b0b000a129400d8de1010a187c4a18283196232d465985770afa3a143338adf07fa0ffc0ea803e8037000c00a80210862189430d82830aee15f41fe83ff1bd2000c3128b0b0642129430d88cd196a199c65d8a031962363414184cf000a411400d81a12062079403380db17722e945de8c7f0eb215ba00dc0030c3600141c58fe5008621d443d801a8087000c31286eb0dd218b4039403f80061dec432803d10ea17d201ec0030c4a1bac41683828043008401e853b05b500f60058021000a05442dc803d1396418c3c68ec3071210f414e8d1b112e25ac06786a91bd21d84328403d801600140a885b9007e26ec8318ec31ca6010c0f682d5007a25f2021c00b000618940108005002a2c2c19084a50c3603bc14188cd19623634068828b0a1615a424a8e9a807f10f4010c003001600140a885b9035200fc02180210e12272c4378ec28043002c04980210a52074c115800502a216e4097877907e900860058003002a00fc00280430e3216e401088b11396201400b861b1d3628240f58b3b04e5010e00585b902a206a41364021800600140a880210e12006201fc00b000a00ce2dc815103521ab2010c003001618945858321094a186c4668cb315be32d45578cb11b1a0a0c0028151099e1c245a28e9b004212542b4850b0516034c01d812f1a0a017c20d4015802a379a018c2ad0dde0b1a00ac4310029006e0218318802f002c0a885b903da0bd412a8257016d005633c800b03ba0016002801702fa10d400b8de90006005443e8879000a)) (q (ReplayFast.packedGroup 6 0x26ec0128309001e1f2c58580170c4a00844618cb315be32d43338cbb109a32c474282310412002400a862900222a54013801f0a0215e4287877f005e0b3c1ba81c911da016a013c0010006003c58586250d0240543714025801600142dc825120c60b5200fc003001600043ac87cb16162a6454a89e914de347c22984b702c900560018001000a003c3e58b0b002e189401088c3197621346588dcd0462004c104801504a20d6409e8309024a007c28085790efe0b4c0e48e0a802b004c00a40218006001c30f8d96803f00040018017001e1f2c58580090c4a230c00f8cb1196a19fc6e68e850cce1b9430186e90b2e18b431585ff061a36c480a8010802f000c00988731102005a00fc0050006000400787cb161618944618cb50cce32ec4268cb11d0a004c00f80350c5a0b54372825106123c343b78010803f00040018005001e1f2c5858625118632ec4268cb11b9a004c004874f01a6037407682511b6e2ee418491db235a0b32009c0010012108c0008009086a000c002800b0002001c00982a1001e2c2c00480ef0a720c6c30d86251b2e0034499888100d632c465d8d8d1b9a3a14426828f01b205dc41e884f10161384149801f14de04ec85f8d1e80270004004801d0846004a00ec4350001004e0018001001203bc29c831b0c36003c5858ebd196236341458e850026143c40580108027000c000861b001203bc18d800f16163af465885391b1a0a3c6598adf0f96004c261846d148d004e001800100160c6c30d80090a72003c5858ebd196232cc56f8cbb14fe1f2c00e85d9002623542b4401380060004002800f1616186c18d8ebd197629fc00485390bb203bc6588d8d051e32cc56f857f1b6633f4073802b0026428200ec0030002002c00480ef0c3618946e6883d1d0a003c58584b707163494008880b008229ba008c0071b2d003e0008009000e0c72004c003000e11440048007000a277c1874009800200140e38007004204340048429046202e41508de10002001400187cb1616004465d884d0612220489c823f0e1e04fc1048cb315be32d45578667001e14a42968537054e0ab401381b51bb61c0401287fb10ca125c0ed909f1481003e000800500062c2c0088cbb14fe10a4118884d11020c2438781c92272160c09f8cb5155e199c6588e850ef6176401284b1004e066c11d850f049241b4549878b213d00260038de10016000c0008005038e001c0108029099a0824086832d05421f2c585801119662b7c5228a090c4a32d45578069137632c46e68881001e14a40988009003a017c16c8665015218040784009800a000c00589dd0412002411981d90e263dd2015c0010006002c3e58cb315be32d45578b0b0c4a106a007c0050006000400581c7000e0084104810d065a0a843e589bb161600446598adf196a2abc3338cbb14fe32c474288810612189400d801d001e00a42668069098e07640ac8a45148e15fc0b781b904f6405448889a88053002c02b40278006000400287cb0c4a130c25b88651fca2e9c01285ff0cca197401c862903bd00960018625105a269401e40218002001c72a80050002001c0e3871518720004001853d1616004465d8a7f061213342ec857f02b232c4742877b19662b7c65a8aaf1b9a363431287cb00d2131c8678a451fca00ec41580451422323200dc003000a00040e38b0b04620b6426681470786387c2ec4007800210f400280010006001c30d82090c3e209400d80970ad6043415881b10862007610a8172800f000421e800700360fbc00cc4430001001e00080050036025c00c80070862052a003c001000a000c00c8b0d002232d476a84310886001c00e80b28033006401040238016001413185b902a206ac1a480ab05ed0086000801b088610c400580328033000c0008b0d0c4a004465a8ed513a200040018019161a14f40088cb11d0a2a644f4877b197629fc6c6831b167626444c580371206176425b88330715006e00180050002006c1048709087a0434218832c8037000c00080050e1210f418780010862006c00180010016001400c8625161a1f2c18d861b119a32d476a843d1962373438489d1088609cc4c3899100ba1474117814d03ae22bc191401b8006001400088810032189458687cb0636186c4668cb51daa10f465d8a7f109a32c47428dcd0e12110c29e82310ef627444c8898b006e08bc2ec812f096e0494113401980020014227401581a60b5401a874e8023000c3128309233d0036002823104c605440b44001800200160058005002a003411285ab002222c40a982f700320a747c9819702d2016433880230145006600a84390016000c00280111162003411285ab02a60bdc00a814100ee006408680a70abe05cc58985ef0096028c24f802503f21bbc1dc40198016000c00d8b070b6200542688005002222c400682250b56054c17b81c9094a186c18a8ebe8023002c008800d000a16ac1128019163a2e8400a842102b9006600a84390006005400880190e1210b40144019801a157c0868005044a0064194831f05f2009c1c240118016006c002800d0b56089400a8021163a00ac7968ee70016000c31284a50c36001400685ab0042089458e85f7002a006c755847109f6128424f81c110e623146588dcd005603bc41e8f2d19662b7c65a8aaf1976280c86a8765062a) (ReplayFast.packedGroup 5 0x2013400c800a80030014001800700020024016800f021a15ac033803f056100260068009000a001c0868072801f00b40028007021a05ca006c007000a277c040400b800a000400780111b2d001e002804a8003009c0004005804a0002001c82500030004009800280030004002800b001a0024003400d80020014005805100b6018402f82f5047e01dc019802f01de0a2c6c68cb1003a018c02a800c8017017c12e8061004601fc02b400580560004028802d00d1000603b80050002002400c825d00920134049800b00ba01f40d6838707ea013c4a08054800300140188077002a003c0008063003a37a2007c9df0092012c0b4805900c900066588e851b1a00540188077005e03bc297801d00de0a3c6cb880b000237a46598adf19623a146e6800f00f6165c0368951003d005600289df04ba012401880771bc216ec0358063197629fc00d8715025e00a4084801700a601e2002c02b00ee00c40418cbb14fe004465a802d009a2abc4268cb11d0a3634657801513be37a46f0800500421dec00b8037007609b44a58035026601147f2838b16e2240c01c8075004200c412280411e8d00e6021800f0c5e284432e86631846180401c803c808b008401882430cb6010614480eb008d00d603b802119623a143bd8043001e32cc56f8cb5155e363401a804100e201142fe89e7036e1972022c041006a0084018875b0716090c32d828901d60112041c03100ee018c016802b0b7501de03b8009003a379a02cc05905a9001600280b8800f001400380bc8103001c0a7407f800e056a03ec0050105000e00180050bad01ee42780028017002c28e400189c2000203cc407000101de00281c680e7001c1f04071801618da037c82b000501b6002871680d7001c002835f000101a600280070689019e003834280cb001419640639d7a000a030c00b000e22c202fc00b0b71017600284e880b7001c0a94059800a01f202bc00505b1015600382b280a30014131404f800e08da026c0050461012e00282088093001c0aa4047800a217a022c0051dc5010e3e58002808321f4001403f800a06c201ec00500f100ee2618000806f12dc000403590f2000a019c00306360002018c309000500be29c8000805b108c000402b88620002014c4cd0001009e30f8002804b186c00140218a7a000200bc5d9000100562c18000802724f4001401188520002007c7190005002621e8000800f00040048423000a001c00782a10026082400a8106801f0004008800e802b0004008c4350011003e000800908460004004800f0a760042007c00b000600040028013000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700452 : (runProg 6 (evenMask 217) (s700452,get4 s700452 0) p700452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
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
  intro h24 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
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
  have good : Claims4 f s700452 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u41 Z2283 41),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z568,(R (R Z2993 u114 114) u121 121),Z568,Z568⟩,⟨(R u24 Z1158 24),Z3546,(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z1725⟩,⟨⟨Z174,Z2391,Z174,Z174⟩,⟨Z690,(R Z3156 u121 121),Z690,Z690⟩,⟨(R u89 Z1323 89),Z3686,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1874⟩,⟨⟨Z281,(R u49 Z2495 49),Z281,Z281⟩,⟨Z780,Z3278,Z780,Z780⟩,⟨Z1447,Z3854,Z1447,Z1447⟩,Z2028⟩,⟨⟨Z383,(R u118 (R Z2781 u114 114) 118),Z383,Z383⟩,⟨(R Z960 u17 17),Z3378,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1560,(R u105 Z2149 105)⟩⟩,⟨⟨⟨Z61,(R u105 Z2321 105),Z61,Z61⟩,⟨Z590,Z3030,Z590,Z590⟩,⟨(R u24 Z1202 24),Z3582,(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R (R Z1761 u97 97) u114 114)⟩,⟨⟨Z190,Z2417,Z190,Z190⟩,⟨Z714,Z3194,Z714,Z714⟩,⟨(R u89 Z1371 89),Z3724,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z1911⟩,⟨⟨Z298,(R u113 Z2612 113),Z298,Z298⟩,⟨Z796,Z3302,Z796,Z796⟩,⟨(R u89 Z1490 89),Z3870,(R u89 Z1490 89),(R u89 Z1490 89)⟩,Z2045⟩,⟨⟨Z471,Z2804,Z471,Z471⟩,⟨(R u116 Z1019 116),Z3422,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1584,(R u105 Z2198 105)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2347,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z620,Z3075,Z620,Z620⟩,⟨(R u24 Z1218 24),Z3617,(R u24 Z1218 24),(R u24 Z1218 24)⟩,Z1797⟩,⟨⟨(R u65 Z226 65),Z2440,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z739,Z3228,Z739,Z739⟩,⟨Z1406,Z3769,Z1406,Z1406⟩,(R u118 Z1953 118)⟩,⟨⟨Z323,(R u116 (R Z2675 u114 114) 116),Z323,Z323⟩,⟨Z817,Z3319,Z817,Z817⟩,⟨Z1518,Z3886,Z1518,Z1518⟩,Z2069⟩,⟨⟨Z504,Z2828,Z504,Z504⟩,⟨Z1070,Z3451,Z1070,Z1070⟩,Z1603,Z2234⟩⟩,⟨⟨⟨Z146,Z2373,Z146,Z146⟩,⟨Z658,Z3109,Z658,Z658⟩,⟨(R u25 Z1291 25),Z3658,(R u25 Z1291 25),(R u25 Z1291 25)⟩,(R Z1841 u52 52)⟩,⟨⟨Z260,Z2473,Z260,Z260⟩,⟨Z764,Z3262,Z764,Z764⟩,⟨Z1430,Z3826,Z1430,Z1430⟩,Z1996⟩,⟨⟨Z345,(R u113 Z2718 113),Z345,Z345⟩,⟨(R Z906 u17 17),Z3340,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1541,Z3916,Z1541,Z1541⟩,(R u105 Z2106 105)⟩,⟨⟨(R Z538 u9 9),(R u118 Z2880 118),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1126,Z3495,Z1126,Z1126⟩,Z1638,Z2261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u41 Z2294 41),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z574,Z2999,Z574,Z574⟩,⟨Z1186,Z3553,Z1186,Z1186⟩,Z1729⟩,⟨⟨Z178,Z2398,Z178,Z178⟩,⟨Z694,Z3165,Z694,Z694⟩,⟨(R u25 Z1342 25),Z3701,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z1881⟩,⟨⟨Z285,(R u49 Z2530 49),Z285,Z285⟩,⟨Z784,Z3282,Z784,Z784⟩,⟨(R u25 Z1454 25),Z3858,(R u25 Z1454 25),(R u25 Z1454 25)⟩,Z2032⟩,⟨⟨Z390,Z2789,Z390,Z390⟩,⟨Z969,Z3392,Z969,Z969⟩,Z1567,Z2169⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2332,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z595,Z3042,Z595,Z595⟩,⟨(R u24 Z1206 24),Z3596,(R u24 Z1206 24),(R u24 Z1206 24)⟩,Z1770⟩,⟨⟨Z194,Z2424,Z194,Z194⟩,⟨Z719,(R u118 Z3199 118),Z719,Z719⟩,⟨(R u89 Z1381 89),Z3739,(R u89 Z1381 89),(R u89 Z1381 89)⟩,(R Z1922 u97 97)⟩,⟨⟨Z305,(R u113 Z2616 113),Z305,Z305⟩,⟨Z805,Z3306,Z805,Z805⟩,⟨Z1500,Z3874,Z1500,Z1500⟩,Z2049⟩,⟨⟨(R Z480 u9 9),Z2809,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u116 Z1030 116),Z3430,(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z1588,(R u105 Z2208 105)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2358,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z634,Z3082,Z634,Z634⟩,⟨(R u24 Z1222 24),Z3632,(R u24 Z1222 24),(R u24 Z1222 24)⟩,Z1809⟩,⟨⟨(R u65 Z233 65),Z2459,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z743,Z3233,Z743,Z743⟩,⟨Z1410,Z3776,Z1410,Z1410⟩,(R u118 Z1964 118)⟩,⟨⟨Z330,(R u116 (R Z2680 u114 114) 116),Z330,Z330⟩,⟨Z821,Z3323,Z821,Z821⟩,⟨Z1522,Z3898,Z1522,Z1522⟩,Z2074⟩,⟨⟨Z512,Z2832,Z512,Z512⟩,⟨Z1077,Z3456,Z1077,Z1077⟩,(R u24 Z1608 24),Z2239⟩⟩,⟨⟨⟨Z151,Z2377,Z151,Z151⟩,⟨(R Z669 u73 73),Z3121,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u25 Z1295 25),Z3666,(R u25 Z1295 25),(R u25 Z1295 25)⟩,Z1848⟩,⟨⟨Z264,Z2477,Z264,Z264⟩,⟨Z768,Z3266,Z768,Z768⟩,⟨Z1434,Z3830,Z1434,Z1434⟩,Z2001⟩,⟨⟨Z349,(R u113 Z2725 113),Z349,Z349⟩,⟨Z921,Z3345,Z921,Z921⟩,Z1545,(R u41 Z2121 41)⟩,⟨⟨Z546,Z2959,Z546,Z546⟩,⟨(R u118 Z1130 118),Z3506,(R u118 Z1130 118),(R u118 Z1130 118)⟩,Z1645,Z2265⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u105 Z2307 105),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z578,Z3007,Z578,Z578⟩,⟨Z1191,Z3560,Z1191,Z1191⟩,(R Z1734 u33 33)⟩,⟨⟨Z182,Z2402,Z182,Z182⟩,⟨Z698,(R Z3180 u54 54),Z698,Z698⟩,⟨(R u25 Z1352 25),Z3708,(R u25 Z1352 25),(R u25 Z1352 25)⟩,Z1891⟩,⟨⟨Z289,(R u49 Z2586 49),Z289,Z289⟩,⟨Z788,Z3293,Z788,Z788⟩,⟨Z1471,Z3862,Z1471,Z1471⟩,Z2036⟩,⟨⟨(R Z400 u88 88),Z2793,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z986 u81 81),Z3397,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1571,(R u41 Z2173 41)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2339,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z601,(R Z3051 u121 121),Z601,Z601⟩,⟨(R u24 Z1210 24),Z3603,(R u24 Z1210 24),(R u24 Z1210 24)⟩,Z1774⟩,⟨⟨(R u1 Z201 1),Z2428,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z723,(R u118 Z3204 118),Z723,Z723⟩,⟨Z1394,Z3759,Z1394,Z1394⟩,Z1931⟩,⟨⟨Z310,(R u116 Z2661 116),Z310,Z310⟩,⟨Z809,Z3310,Z809,Z809⟩,⟨Z1509,Z3878,Z1509,Z1509⟩,Z2060⟩,⟨⟨Z496,Z2817,Z496,Z496⟩,⟨Z1042,Z3436,Z1042,Z1042⟩,Z1595,Z2221⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2365,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z643 u9 9),Z3090,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u25 Z1261 25),Z3641,(R u25 Z1261 25),(R u25 Z1261 25)⟩,(R Z1815 u97 97)⟩,⟨⟨Z244,Z2463,Z244,Z244⟩,⟨Z748,Z3245,Z748,Z748⟩,⟨Z1414,Z3801,Z1414,Z1414⟩,Z1977⟩,⟨⟨Z334,(R u49 Z2698 49),Z334,Z334⟩,⟨Z826,Z3327,Z826,Z826⟩,⟨Z1530,Z3904,Z1530,Z1530⟩,Z2081⟩,⟨⟨Z520,(R (R Z2861 u52 52) u54 54),Z520,Z520⟩,⟨Z1084,Z3463,Z1084,Z1084⟩,(R u24 Z1617 24),Z2243⟩⟩,⟨⟨⟨Z158,Z2381,Z158,Z158⟩,⟨Z677,Z3133,Z677,Z677⟩,⟨(R u89 Z1315 89),Z3672,(R u89 Z1315 89),(R u89 Z1315 89)⟩,(R u116 Z1854 116)⟩,⟨⟨Z268,Z2482,Z268,Z268⟩,⟨Z772,Z3270,Z772,Z772⟩,⟨Z1438,Z3843,Z1438,Z1438⟩,Z2018⟩,⟨⟨Z355,(R u118 Z2764 118),Z355,Z355⟩,⟨(R (R Z934 u81 81) u114 114),Z3357,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,Z1550,(R u41 Z2126 41)⟩,⟨⟨Z556,Z2963,Z556,Z556⟩,⟨(R u118 Z1140 118),Z3524,(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R Z1654 u88 88),Z2269⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u105 Z2314 105),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z586,Z3017,Z586,Z586⟩,⟨(R Z1197 u88 88),Z3575,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z1749⟩,⟨⟨Z186,Z2413,Z186,Z186⟩,⟨Z706,(R Z3184 u54 54),Z706,Z706⟩,⟨Z1366,Z3718,Z1366,Z1366⟩,Z1899⟩,⟨⟨Z293,(R u116 (R u113 Z2602 113) 116),Z293,Z293⟩,⟨Z792,Z3297,Z792,Z792⟩,⟨(R u89 Z1480 89),Z3866,(R u89 Z1480 89),(R u89 Z1480 89)⟩,Z2041⟩,⟨⟨(R Z404 u88 88),Z2797,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u24 Z1000 24),Z3415,(R u24 Z1000 24),(R u24 Z1000 24)⟩,Z1579,(R u41 Z2185 41)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2343,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z615,Z3062,Z615,Z615⟩,⟨(R u24 Z1214 24),Z3613,(R u24 Z1214 24),(R u24 Z1214 24)⟩,Z1784⟩,⟨⟨(R u1 Z213 1),Z2432,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z735,Z3223,Z735,Z735⟩,⟨Z1402,Z3763,Z1402,Z1402⟩,(R Z1947 u54 54)⟩,⟨⟨Z317,(R u116 Z2671 116),Z317,Z317⟩,⟨Z813,Z3315,Z813,Z813⟩,⟨Z1514,Z3882,Z1514,Z1514⟩,Z2064⟩,⟨⟨Z500,Z2821,Z500,Z500⟩,⟨(R Z1064 u17 17),Z3443,(R Z1064 u17 17),(R Z1064 u17 17)⟩,Z1599,Z2230⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2369,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z648,Z3101,Z648,Z648⟩,⟨(R u89 Z1277 89),Z3652,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1822⟩,⟨⟨Z255,Z2468,Z255,Z255⟩,⟨Z759,Z3258,Z759,Z759⟩,⟨Z1426,Z3822,Z1426,Z1426⟩,Z1992⟩,⟨⟨Z341,(R u118 (R u113 Z2708 113) 118),Z341,Z341⟩,⟨Z896,Z3335,Z896,Z896⟩,⟨Z1537,Z3910,Z1537,Z1537⟩,(R u41 Z2090 41)⟩,⟨⟨Z530,(R u116 Z2871 116),Z530,Z530⟩,⟨Z1103,Z3469,Z1103,Z1103⟩,Z1629,Z2257⟩⟩,⟨⟨⟨Z162,Z2386,Z162,Z162⟩,⟨Z681,Z3145,Z681,Z681⟩,⟨(R u89 Z1319 89),Z3679,(R u89 Z1319 89),(R u89 Z1319 89)⟩,Z1862⟩,⟨⟨Z273,Z2486,Z273,Z273⟩,⟨Z776,Z3274,Z776,Z776⟩,⟨Z1443,Z3849,Z1443,Z1443⟩,Z2024⟩,⟨⟨(R u24 Z369 24),(R u118 Z2774 118),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z954,Z3372,Z954,Z954⟩,Z1556,(R u105 Z2145 105)⟩,⟨⟨(R Z562 u73 73),(R Z2971 u57 57),(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u24 Z1153 24),Z3534,(R u24 Z1153 24),(R u24 Z1153 24)⟩,(R Z1658 u88 88),Z2273⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u41 Z2287 41),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z569,(R (R Z2994 u114 114) u121 121),Z569,Z569⟩,⟨Z1166,Z3547,Z1166,Z1166⟩,Z1726⟩,⟨⟨Z175,Z2392,Z175,Z175⟩,⟨Z691,(R Z3157 u121 121),Z691,Z691⟩,⟨(R u89 Z1324 89),Z3688,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z1875⟩,⟨⟨Z282,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),Z282,Z282⟩,⟨Z781,Z3279,Z781,Z781⟩,⟨(R u25 Z1448 25),Z3855,(R u25 Z1448 25),(R u25 Z1448 25)⟩,Z2029⟩,⟨⟨Z384,(R u118 (R Z2785 u114 114) 118),Z384,Z384⟩,⟨(R Z962 u17 17),Z3384,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1561,(R u105 Z2150 105)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2326,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z591,Z3031,Z591,Z591⟩,⟨(R u24 Z1203 24),Z3589,(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R (R Z1762 u97 97) u114 114)⟩,⟨⟨Z191,Z2418,Z191,Z191⟩,⟨Z716,(R u118 Z3195 118),Z716,Z716⟩,⟨(R u89 Z1378 89),Z3733,(R u89 Z1378 89),(R u89 Z1378 89)⟩,Z1912⟩,⟨⟨Z299,(R u113 Z2613 113),Z299,Z299⟩,⟨Z797,Z3303,Z797,Z797⟩,⟨(R u89 Z1491 89),Z3871,(R u89 Z1491 89),(R u89 Z1491 89)⟩,Z2046⟩,⟨⟨Z472,Z2805,Z472,Z472⟩,⟨Z1023,Z3424,Z1023,Z1023⟩,Z1585,(R u105 Z2199 105)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2348,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z621,(R Z3076 u52 52),Z621,Z621⟩,⟨(R u24 Z1219 24),Z3618,(R u24 Z1219 24),(R u24 Z1219 24)⟩,Z1798⟩,⟨⟨(R u65 Z227 65),Z2456,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z740,Z3229,Z740,Z740⟩,⟨Z1407,Z3771,Z1407,Z1407⟩,(R u118 Z1958 118)⟩,⟨⟨Z326,(R u116 (R Z2676 u114 114) 116),Z326,Z326⟩,⟨Z818,Z3320,Z818,Z818⟩,⟨Z1519,Z3893,Z1519,Z1519⟩,Z2071⟩,⟨⟨(R Z507 u73 73),Z2829,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1071,Z3452,Z1071,Z1071⟩,Z1605,Z2236⟩⟩,⟨⟨⟨Z148,Z2374,Z148,Z148⟩,⟨Z660,Z3115,Z660,Z660⟩,⟨(R u25 Z1292 25),Z3660,(R u25 Z1292 25),(R u25 Z1292 25)⟩,(R Z1843 u52 52)⟩,⟨⟨Z261,Z2474,Z261,Z261⟩,⟨Z765,Z3263,Z765,Z765⟩,⟨Z1431,Z3827,Z1431,Z1431⟩,Z1998⟩,⟨⟨Z346,(R u113 Z2719 113),Z346,Z346⟩,⟨(R Z907 u17 17),Z3341,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1542,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z543,Z2946,Z543,Z543⟩,⟨Z1127,Z3496,Z1127,Z1127⟩,Z1639,Z2262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u41 Z2295 41),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z575,Z3004,Z575,Z575⟩,⟨Z1188,Z3555,Z1188,Z1188⟩,Z1730⟩,⟨⟨Z179,Z2399,Z179,Z179⟩,⟨Z695,Z3168,Z695,Z695⟩,⟨(R u25 Z1343 25),Z3703,(R u25 Z1343 25),(R u25 Z1343 25)⟩,Z1885⟩,⟨⟨Z286,(R u49 Z2532 49),Z286,Z286⟩,⟨Z785,Z3283,Z785,Z785⟩,⟨(R u25 Z1459 25),Z3859,(R u25 Z1459 25),(R u25 Z1459 25)⟩,Z2033⟩,⟨⟨Z392,Z2790,Z392,Z392⟩,⟨Z971,Z3393,Z971,Z971⟩,Z1568,Z2170⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2333,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z598,Z3043,Z598,Z598⟩,⟨(R u24 Z1207 24),Z3598,(R u24 Z1207 24),(R u24 Z1207 24)⟩,Z1771⟩,⟨⟨(R u1 Z195 1),Z2425,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z720,Z3200,Z720,Z720⟩,⟨(R u89 Z1382 89),Z3741,(R u89 Z1382 89),(R u89 Z1382 89)⟩,(R Z1923 u97 97)⟩,⟨⟨Z307,(R u113 Z2617 113),Z307,Z307⟩,⟨Z806,Z3307,Z806,Z806⟩,⟨Z1503,Z3875,Z1503,Z1503⟩,Z2050⟩,⟨⟨(R Z481 u9 9),Z2813,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u116 Z1031 116),Z3432,(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z1589,(R u105 Z2209 105)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2359,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z638,(R u116 Z3086 116),Z638,Z638⟩,⟨(R u24 Z1224 24),Z3633,(R u24 Z1224 24),(R u24 Z1224 24)⟩,Z1810⟩,⟨⟨(R u65 Z237 65),Z2460,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z745,Z3234,Z745,Z745⟩,⟨Z1411,Z3782,Z1411,Z1411⟩,(R u118 Z1967 118)⟩,⟨⟨Z331,Z2681,Z331,Z331⟩,⟨Z822,Z3324,Z822,Z822⟩,⟨Z1525,Z3901,Z1525,Z1525⟩,Z2075⟩,⟨⟨Z517,Z2833,Z517,Z517⟩,⟨Z1078,Z3458,Z1078,Z1078⟩,Z1609,Z2240⟩⟩,⟨⟨⟨Z152,Z2378,Z152,Z152⟩,⟨(R Z670 u73 73),Z3125,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u25 Z1296 25),Z3668,(R u25 Z1296 25),(R u25 Z1296 25)⟩,(R u116 Z1850 116)⟩,⟨⟨Z265,Z2478,Z265,Z265⟩,⟨Z769,Z3267,Z769,Z769⟩,⟨Z1435,Z3831,Z1435,Z1435⟩,Z2002⟩,⟨⟨Z352,(R u113 Z2726 113),Z352,Z352⟩,⟨Z923,Z3349,Z923,Z923⟩,Z1546,(R u41 Z2123 41)⟩,⟨⟨Z547,Z2960,Z547,Z547⟩,⟨(R u118 Z1131 118),Z3515,(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z1648,Z2266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u105 Z2308 105),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z579,Z3008,Z579,Z579⟩,⟨Z1192,Z3561,Z1192,Z1192⟩,(R Z1735 u33 33)⟩,⟨⟨Z183,Z2410,Z183,Z183⟩,⟨Z703,Z3181,Z703,Z703⟩,⟨(R u25 Z1353 25),Z3712,(R u25 Z1353 25),(R u25 Z1353 25)⟩,(R Z1894 u33 33)⟩,⟨⟨Z290,(R u49 Z2587 49),Z290,Z290⟩,⟨Z789,Z3294,Z789,Z789⟩,⟨(R u89 Z1474 89),Z3863,(R u89 Z1474 89),(R u89 Z1474 89)⟩,Z2038⟩,⟨⟨Z401,Z2794,Z401,Z401⟩,⟨(R Z988 u81 81),Z3399,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1572,(R u41 Z2174 41)⟩⟩,⟨⟨⟨Z87,Z2340,Z87,Z87⟩,⟨Z612,Z3052,Z612,Z612⟩,⟨(R u24 Z1211 24),Z3608,(R u24 Z1211 24),(R u24 Z1211 24)⟩,Z1775⟩,⟨⟨(R u1 Z205 1),Z2429,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z724,Z3207,Z724,Z724⟩,⟨Z1399,Z3760,Z1399,Z1399⟩,Z1933⟩,⟨⟨Z314,(R u116 Z2662 116),Z314,Z314⟩,⟨Z810,Z3311,Z810,Z810⟩,⟨Z1510,Z3879,Z1510,Z1510⟩,Z2061⟩,⟨⟨Z497,Z2818,Z497,Z497⟩,⟨Z1044,Z3437,Z1044,Z1044⟩,Z1596,Z2223⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2366,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z644 u9 9),Z3094,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3644,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,(R Z1817 u97 97)⟩,⟨⟨Z247,Z2464,Z247,Z247⟩,⟨Z749,Z3254,Z749,Z749⟩,⟨Z1416,Z3803,Z1416,Z1416⟩,Z1989⟩,⟨⟨Z335,(R u49 Z2699 49),Z335,Z335⟩,⟨Z828,Z3328,Z828,Z828⟩,⟨Z1534,Z3907,Z1534,Z1534⟩,Z2082⟩,⟨⟨Z521,(R u118 (R u116 Z2867 116) 118),Z521,Z521⟩,⟨(R Z1093 u81 81),Z3464,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R u24 Z1620 24),Z2254⟩⟩,⟨⟨⟨Z159,Z2382,Z159,Z159⟩,⟨Z678,Z3134,Z678,Z678⟩,⟨(R u89 Z1316 89),Z3674,(R u89 Z1316 89),(R u89 Z1316 89)⟩,(R u116 Z1858 116)⟩,⟨⟨Z269,Z2483,Z269,Z269⟩,⟨Z773,Z3271,Z773,Z773⟩,⟨Z1439,Z3845,Z1439,Z1439⟩,Z2020⟩,⟨⟨(R u24 Z356 24),(R u118 Z2768 118),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z936,Z3365,Z936,Z936⟩,Z1551,(R u41 Z2127 41)⟩,⟨⟨Z557,Z2964,Z557,Z557⟩,⟨(R u118 Z1141 118),Z3525,(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z1655,Z2270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u105 Z2315 105),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z587,Z3018,Z587,Z587⟩,⟨(R Z1198 u88 88),Z3578,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z1751⟩,⟨⟨Z187,Z2414,Z187,Z187⟩,⟨Z707,(R u118 Z3186 118),Z707,Z707⟩,⟨(R u89 Z1368 89),Z3719,(R u89 Z1368 89),(R u89 Z1368 89)⟩,Z1900⟩,⟨⟨Z294,(R u116 (R u113 Z2603 113) 116),Z294,Z294⟩,⟨Z793,Z3298,Z793,Z793⟩,⟨(R u89 Z1484 89),Z3867,(R u89 Z1484 89),(R u89 Z1484 89)⟩,Z2042⟩,⟨⟨(R Z405 u88 88),Z2801,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u24 Z1006 24),Z3417,(R u24 Z1006 24),(R u24 Z1006 24)⟩,Z1581,(R u41 Z2186 41)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2344,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z616,Z3068,Z616,Z616⟩,⟨(R u24 Z1215 24),Z3614,(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R Z1789 u33 33)⟩,⟨⟨Z218,Z2433,Z218,Z218⟩,⟨Z736,Z3224,Z736,Z736⟩,⟨Z1403,Z3764,Z1403,Z1403⟩,(R Z1948 u54 54)⟩,⟨⟨Z318,(R u116 Z2672 116),Z318,Z318⟩,⟨Z814,Z3316,Z814,Z814⟩,⟨Z1515,Z3883,Z1515,Z1515⟩,Z2065⟩,⟨⟨Z501,Z2822,Z501,Z501⟩,⟨(R Z1065 u17 17),Z3445,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1600,Z2231⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2370,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z652,Z3105,Z652,Z652⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3653,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1831⟩,⟨⟨Z256,Z2469,Z256,Z256⟩,⟨Z760,Z3259,Z760,Z760⟩,⟨Z1427,Z3823,Z1427,Z1427⟩,Z1993⟩,⟨⟨Z342,(R u118 (R u113 Z2712 113) 118),Z342,Z342⟩,⟨Z898,Z3337,Z898,Z898⟩,⟨Z1538,Z3911,Z1538,Z1538⟩,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z531,Z2874,Z531,Z531⟩,⟨(R u24 Z1109 24),Z3488,(R u24 Z1109 24),(R u24 Z1109 24)⟩,Z1633,Z2258⟩⟩,⟨⟨⟨Z165,Z2387,Z165,Z165⟩,⟨Z682,Z3146,Z682,Z682⟩,⟨(R u89 Z1320 89),Z3680,(R u89 Z1320 89),(R u89 Z1320 89)⟩,Z1866⟩,⟨⟨Z275,Z2487,Z275,Z275⟩,⟨Z777,Z3275,Z777,Z777⟩,⟨Z1444,Z3850,Z1444,Z1444⟩,Z2025⟩,⟨⟨Z375,(R u118 Z2775 118),Z375,Z375⟩,⟨Z956,Z3373,Z956,Z956⟩,Z1557,(R u105 Z2146 105)⟩,⟨⟨(R Z564 u73 73),Z2984,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u24 Z1155 24),Z3536,(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z1712,Z2276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u41 Z2289 41),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z571,(R (R Z2996 u114 114) u121 121),Z571,Z571⟩,⟨Z1174,Z3548,Z1174,Z1174⟩,Z1727⟩,⟨⟨Z176,Z2396,Z176,Z176⟩,⟨Z692,Z3158,Z692,Z692⟩,⟨Z1340,Z3697,Z1340,Z1340⟩,Z1879⟩,⟨⟨Z283,(R u113 Z2511 113),Z283,Z283⟩,⟨Z782,Z3280,Z782,Z782⟩,⟨(R u25 Z1452 25),Z3856,(R u25 Z1452 25),(R u25 Z1452 25)⟩,Z2030⟩,⟨⟨Z386,(R u118 (R Z2786 u114 114) 118),Z386,Z386⟩,⟨Z967,Z3385,Z967,Z967⟩,Z1562,(R u105 Z2152 105)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2329,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z593,Z3032,Z593,Z593⟩,⟨(R u24 Z1204 24),Z3591,(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R (R Z1763 u97 97) u114 114)⟩,⟨⟨Z192,Z2422,Z192,Z192⟩,⟨Z717,Z3196,Z717,Z717⟩,⟨(R u89 Z1379 89),Z3735,(R u89 Z1379 89),(R u89 Z1379 89)⟩,Z1913⟩,⟨⟨Z300,(R u113 Z2614 113),Z300,Z300⟩,⟨Z799,Z3304,Z799,Z799⟩,⟨(R u89 Z1492 89),Z3872,(R u89 Z1492 89),(R u89 Z1492 89)⟩,Z2047⟩,⟨⟨Z474,Z2806,Z474,Z474⟩,⟨(R u116 Z1024 116),Z3427,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z1586,(R u105 Z2200 105)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2349,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z622,(R Z3077 u52 52),Z622,Z622⟩,⟨(R u24 Z1220 24),Z3619,(R u24 Z1220 24),(R u24 Z1220 24)⟩,Z1799⟩,⟨⟨(R u65 Z231 65),Z2457,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z741,Z3231,Z741,Z741⟩,⟨Z1408,Z3773,Z1408,Z1408⟩,(R u118 Z1960 118)⟩,⟨⟨Z328,(R u116 (R Z2677 u114 114) 116),Z328,Z328⟩,⟨Z819,Z3321,Z819,Z819⟩,⟨Z1520,Z3896,Z1520,Z1520⟩,Z2072⟩,⟨⟨(R Z509 u73 73),Z2830,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1072,Z3454,Z1072,Z1072⟩,Z1606,Z2237⟩⟩,⟨⟨⟨Z149,Z2375,Z149,Z149⟩,⟨(R Z666 u73 73),Z3119,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u25 Z1293 25),Z3661,(R u25 Z1293 25),(R u25 Z1293 25)⟩,(R Z1844 u52 52)⟩,⟨⟨Z262,Z2475,Z262,Z262⟩,⟨Z766,Z3264,Z766,Z766⟩,⟨Z1432,Z3828,Z1432,Z1432⟩,Z1999⟩,⟨⟨Z347,(R u113 Z2720 113),Z347,Z347⟩,⟨(R Z908 u17 17),Z3342,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1543,Z2117⟩,⟨⟨Z544,Z2957,Z544,Z544⟩,⟨(R u118 Z1128 118),Z3500,(R u118 Z1128 118),(R u118 Z1128 118)⟩,Z1642,Z2263⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2300,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z576,Z3005,Z576,Z576⟩,⟨Z1189,Z3557,Z1189,Z1189⟩,Z1731⟩,⟨⟨Z180,Z2400,Z180,Z180⟩,⟨Z696,Z3177,Z696,Z696⟩,⟨(R u25 Z1344 25),Z3704,(R u25 Z1344 25),(R u25 Z1344 25)⟩,Z1886⟩,⟨⟨Z287,(R (R Z2548 u52 52) u54 54),Z287,Z287⟩,⟨Z786,Z3284,Z786,Z786⟩,⟨(R u25 Z1460 25),Z3860,(R u25 Z1460 25),(R u25 Z1460 25)⟩,Z2034⟩,⟨⟨Z394,Z2791,Z394,Z394⟩,⟨Z980,Z3394,Z980,Z980⟩,Z1569,(R u41 Z2171 41)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2337,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z599,Z3044,Z599,Z599⟩,⟨(R u24 Z1208 24),Z3601,(R u24 Z1208 24),(R u24 Z1208 24)⟩,Z1772⟩,⟨⟨(R u1 Z199 1),Z2426,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z721,(R u118 Z3202 118),Z721,Z721⟩,⟨(R u89 Z1383 89),Z3756,(R u89 Z1383 89),(R u89 Z1383 89)⟩,Z1924⟩,⟨⟨Z308,(R u116 Z2659 116),Z308,Z308⟩,⟨Z807,Z3308,Z807,Z807⟩,⟨Z1504,Z3876,Z1504,Z1504⟩,Z2057⟩,⟨⟨(R Z483 u9 9),Z2815,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u116 Z1035 116),Z3433,(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z1593,(R u105 Z2211 105)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2363,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z639 u9 9),(R u116 Z3087 116),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u25 Z1256 25),Z3637,(R u25 Z1256 25),(R u25 Z1256 25)⟩,(R Z1812 u97 97)⟩,⟨⟨(R u65 Z238 65),Z2461,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z746,Z3235,Z746,Z746⟩,⟨Z1412,Z3784,Z1412,Z1412⟩,(R u118 Z1970 118)⟩,⟨⟨Z332,(R u49 Z2692 49),Z332,Z332⟩,⟨Z823,Z3325,Z823,Z823⟩,⟨Z1528,Z3902,Z1528,Z1528⟩,Z2076⟩,⟨⟨Z518,Z2834,Z518,Z518⟩,⟨Z1082,Z3460,Z1082,Z1082⟩,(R u24 Z1611 24),Z2241⟩⟩,⟨⟨⟨Z155,Z2379,Z155,Z155⟩,⟨Z671,(R Z3130 u57 57),Z671,Z671⟩,⟨(R u25 Z1298 25),Z3670,(R u25 Z1298 25),(R u25 Z1298 25)⟩,(R u116 Z1852 116)⟩,⟨⟨Z266,Z2479,Z266,Z266⟩,⟨Z770,Z3268,Z770,Z770⟩,⟨Z1436,Z3832,Z1436,Z1436⟩,Z2011⟩,⟨⟨Z353,(R u118 Z2762 118),Z353,Z353⟩,⟨(R (R Z932 u81 81) u114 114),Z3351,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,Z1548,(R u41 Z2124 41)⟩,⟨⟨Z548,Z2961,Z548,Z548⟩,⟨Z1138,Z3521,Z1138,Z1138⟩,Z1651,Z2267⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u105 Z2309 105),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z580,Z3009,Z580,Z580⟩,⟨(R Z1195 u88 88),Z3570,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R Z1736 u33 33)⟩,⟨⟨Z184,Z2411,Z184,Z184⟩,⟨Z704,(R Z3182 u54 54),Z704,Z704⟩,⟨(R u25 Z1354 25),Z3713,(R u25 Z1354 25),(R u25 Z1354 25)⟩,(R Z1896 u33 33)⟩,⟨⟨Z291,(R u49 Z2589 49),Z291,Z291⟩,⟨Z790,Z3295,Z790,Z790⟩,⟨(R u89 Z1478 89),Z3864,(R u89 Z1478 89),(R u89 Z1478 89)⟩,Z2039⟩,⟨⟨(R Z402 u88 88),Z2795,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z989,Z3412,Z989,Z989⟩,Z1573,(R u41 Z2183 41)⟩⟩,⟨⟨⟨Z88,Z2341,Z88,Z88⟩,⟨Z613,Z3055,Z613,Z613⟩,⟨(R u24 Z1212 24),Z3610,(R u24 Z1212 24),(R u24 Z1212 24)⟩,Z1782⟩,⟨⟨(R u1 Z207 1),Z2430,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z727,Z3211,Z727,Z727⟩,⟨Z1400,Z3761,Z1400,Z1400⟩,(R Z1945 u54 54)⟩,⟨⟨Z315,(R u116 Z2663 116),Z315,Z315⟩,⟨Z811,Z3312,Z811,Z811⟩,⟨Z1512,Z3880,Z1512,Z1512⟩,Z2062⟩,⟨⟨Z498,Z2819,Z498,Z498⟩,⟨Z1050,Z3439,Z1050,Z1050⟩,Z1597,Z2228⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2367,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z646,(R u116 Z3095 116),Z646,Z646⟩,⟨(R u89 Z1272 89),Z3649,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1818⟩,⟨⟨Z249,Z2465,Z249,Z249⟩,⟨Z750,Z3255,Z750,Z750⟩,⟨Z1418,Z3818,Z1418,Z1418⟩,Z1990⟩,⟨⟨Z336,(R u49 Z2700 49),Z336,Z336⟩,⟨Z883,Z3331,Z883,Z883⟩,⟨Z1535,Z3908,Z1535,Z1535⟩,(R u41 Z2085 41)⟩,⟨⟨Z522,(R u118 Z2868 118),Z522,Z522⟩,⟨(R Z1094 u81 81),Z3465,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R u24 Z1623 24),Z2255⟩⟩,⟨⟨⟨Z160,Z2384,Z160,Z160⟩,⟨Z679,Z3135,Z679,Z679⟩,⟨(R u89 Z1317 89),Z3675,(R u89 Z1317 89),(R u89 Z1317 89)⟩,(R u116 Z1860 116)⟩,⟨⟨Z270,Z2484,Z270,Z270⟩,⟨Z774,Z3272,Z774,Z774⟩,⟨Z1440,Z3847,Z1440,Z1440⟩,Z2021⟩,⟨⟨(R u24 Z365 24),(R u118 Z2769 118),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z944,Z3366,Z944,Z944⟩,Z1553,Z2143⟩,⟨⟨(R Z559 u73 73),Z2965,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R Z1142 u88 88),Z3528,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R Z1656 u88 88),Z2271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u105 Z2319 105),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z588,(R Z3023 u57 57),Z588,Z588⟩,⟨(R Z1199 u88 88),Z3579,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z1753⟩,⟨⟨Z188,Z2415,Z188,Z188⟩,⟨Z708,Z3190,Z708,Z708⟩,⟨(R u89 Z1369 89),Z3721,(R u89 Z1369 89),(R u89 Z1369 89)⟩,Z1901⟩,⟨⟨Z295,(R u116 (R u113 Z2604 113) 116),Z295,Z295⟩,⟨Z794,Z3299,Z794,Z794⟩,⟨(R u89 Z1485 89),Z3868,(R u89 Z1485 89),(R u89 Z1485 89)⟩,Z2043⟩,⟨⟨Z459,Z2802,Z459,Z459⟩,⟨(R Z1013 u52 52),Z3418,(R Z1013 u52 52),(R Z1013 u52 52)⟩,Z1582,Z2195⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2345,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z617,(R Z3073 u52 52),Z617,Z617⟩,⟨(R u24 Z1216 24),Z3615,(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R Z1791 u33 33)⟩,⟨⟨(R u65 Z221 65),Z2434,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z737,Z3226,Z737,Z737⟩,⟨Z1404,Z3765,Z1404,Z1404⟩,(R Z1949 u54 54)⟩,⟨⟨Z319,(R u116 Z2673 116),Z319,Z319⟩,⟨Z815,Z3317,Z815,Z815⟩,⟨Z1516,Z3884,Z1516,Z1516⟩,Z2066⟩,⟨⟨Z502,Z2823,Z502,Z502⟩,⟨(R Z1067 u17 17),Z3446,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1601,Z2232⟩⟩,⟨⟨⟨Z139,Z2371,Z139,Z139⟩,⟨Z653,Z3107,Z653,Z653⟩,⟨Z1288,Z3654,Z1288,Z1288⟩,(R Z1839 u52 52)⟩,⟨⟨Z257,Z2470,Z257,Z257⟩,⟨Z761,Z3260,Z761,Z761⟩,⟨Z1428,Z3824,Z1428,Z1428⟩,Z1994⟩,⟨⟨Z343,(R u118 (R u113 Z2713 113) 118),Z343,Z343⟩,⟨(R Z904 u17 17),Z3338,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1539,Z3914,Z1539,Z1539⟩,(R u105 Z2101 105)⟩,⟨⟨Z532,(R u118 (R u116 Z2877 116) 118),Z532,Z532⟩,⟨Z1112,Z3491,Z1112,Z1112⟩,Z1635,Z2259⟩⟩,⟨⟨⟨Z172,Z2389,Z172,Z172⟩,⟨Z688,Z3147,Z688,Z688⟩,⟨(R u89 Z1321 89),Z3682,(R u89 Z1321 89),(R u89 Z1321 89)⟩,Z1871⟩,⟨⟨Z276,(R u49 Z2490 49),Z276,Z276⟩,⟨Z778,Z3276,Z778,Z778⟩,⟨Z1445,Z3852,Z1445,Z1445⟩,Z2026⟩,⟨⟨Z380,(R u118 Z2776 118),Z380,Z380⟩,⟨(R Z958 u17 17),Z3375,(R Z958 u17 17),(R Z958 u17 17)⟩,Z1558,(R u105 Z2147 105)⟩,⟨⟨Z565,Z2985,Z565,Z565⟩,⟨(R u24 Z1156 24),Z3543,(R u24 Z1156 24),(R u24 Z1156 24)⟩,Z1723,(R u41 Z2281 41)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u41 Z2293 41),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z573,(R (R Z2997 u114 114) u121 121),Z573,Z573⟩,⟨Z1185,Z3551,Z1185,Z1185⟩,Z1728⟩,⟨⟨Z177,Z2397,Z177,Z177⟩,⟨Z693,Z3164,Z693,Z693⟩,⟨Z1341,Z3699,Z1341,Z1341⟩,Z1880⟩,⟨⟨Z284,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z284,Z284⟩,⟨Z783,Z3281,Z783,Z783⟩,⟨(R u25 Z1453 25),Z3857,(R u25 Z1453 25),(R u25 Z1453 25)⟩,Z2031⟩,⟨⟨Z388,Z2787,Z388,Z388⟩,⟨Z968,Z3388,Z968,Z968⟩,Z1563,(R u105 Z2153 105)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2331,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z594,Z3035,Z594,Z594⟩,⟨(R u24 Z1205 24),Z3595,(R u24 Z1205 24),(R u24 Z1205 24)⟩,Z1765⟩,⟨⟨Z193,Z2423,Z193,Z193⟩,⟨Z718,(R u118 Z3198 118),Z718,Z718⟩,⟨(R u89 Z1380 89),Z3738,(R u89 Z1380 89),(R u89 Z1380 89)⟩,(R Z1920 u97 97)⟩,⟨⟨Z302,(R u113 Z2615 113),Z302,Z302⟩,⟨Z804,Z3305,Z804,Z804⟩,⟨Z1497,Z3873,Z1497,Z1497⟩,Z2048⟩,⟨⟨Z475,Z2807,Z475,Z475⟩,⟨(R u116 Z1025 116),Z3428,(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z1587,(R u105 Z2207 105)⟩⟩,⟨⟨⟨Z113,Z2357,Z113,Z113⟩,⟨Z633,(R Z3078 u52 52),Z633,Z633⟩,⟨(R u24 Z1221 24),Z3620,(R u24 Z1221 24),(R u24 Z1221 24)⟩,Z1800⟩,⟨⟨(R u65 Z232 65),Z2458,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z742,Z3232,Z742,Z742⟩,⟨Z1409,Z3774,Z1409,Z1409⟩,Z1961⟩,⟨⟨Z329,(R u116 (R Z2678 u114 114) 116),Z329,Z329⟩,⟨Z820,Z3322,Z820,Z820⟩,⟨Z1521,Z3897,Z1521,Z1521⟩,Z2073⟩,⟨⟨(R Z510 u73 73),Z2831,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1076,Z3455,Z1076,Z1076⟩,Z1607,Z2238⟩⟩,⟨⟨⟨Z150,Z2376,Z150,Z150⟩,⟨(R Z667 u73 73),Z3120,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u25 Z1294 25),Z3665,(R u25 Z1294 25),(R u25 Z1294 25)⟩,(R u116 Z1847 116)⟩,⟨⟨Z263,Z2476,Z263,Z263⟩,⟨Z767,Z3265,Z767,Z767⟩,⟨Z1433,Z3829,Z1433,Z1433⟩,Z2000⟩,⟨⟨Z348,(R u113 Z2724 113),Z348,Z348⟩,⟨Z920,Z3343,Z920,Z920⟩,Z1544,(R u41 Z2119 41)⟩,⟨⟨Z545,Z2958,Z545,Z545⟩,⟨Z1129,Z3503,Z1129,Z1129⟩,Z1644,Z2264⟩⟩⟩,⟨⟨⟨⟨Z35,(R u105 Z2303 105),Z35,Z35⟩,⟨Z577,Z3006,Z577,Z577⟩,⟨Z1190,Z3559,Z1190,Z1190⟩,Z1732⟩,⟨⟨Z181,Z2401,Z181,Z181⟩,⟨Z697,(R Z3179 u54 54),Z697,Z697⟩,⟨(R u25 Z1345 25),Z3706,(R u25 Z1345 25),(R u25 Z1345 25)⟩,Z1887⟩,⟨⟨Z288,Z2575,Z288,Z288⟩,⟨Z787,Z3291,Z787,Z787⟩,⟨(R u25 Z1466 25),Z3861,(R u25 Z1466 25),(R u25 Z1466 25)⟩,Z2035⟩,⟨⟨Z397,Z2792,Z397,Z397⟩,⟨Z981,Z3395,Z981,Z981⟩,Z1570,(R u41 Z2172 41)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2338,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z600,(R Z3049 u121 121),Z600,Z600⟩,⟨(R u24 Z1209 24),Z3602,(R u24 Z1209 24),(R u24 Z1209 24)⟩,Z1773⟩,⟨⟨(R u1 Z200 1),Z2427,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z722,Z3203,Z722,Z722⟩,⟨Z1392,Z3758,Z1392,Z1392⟩,Z1929⟩,⟨⟨Z309,(R u116 Z2660 116),Z309,Z309⟩,⟨Z808,Z3309,Z808,Z808⟩,⟨Z1508,Z3877,Z1508,Z1508⟩,Z2058⟩,⟨⟨(R Z484 u9 9),Z2816,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R Z1036 u88 88),Z3434,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z1594,(R u105 Z2212 105)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2364,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z640 u9 9),(R u116 Z3089 116),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u25 Z1257 25),Z3639,(R u25 Z1257 25),(R u25 Z1257 25)⟩,(R Z1814 u97 97)⟩,⟨⟨(R u65 Z239 65),Z2462,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z747,Z3236,Z747,Z747⟩,⟨Z1413,Z3787,Z1413,Z1413⟩,Z1972⟩,⟨⟨Z333,(R u49 Z2693 49),Z333,Z333⟩,⟨Z825,Z3326,Z825,Z825⟩,⟨Z1529,Z3903,Z1529,Z1529⟩,Z2077⟩,⟨⟨Z519,Z2840,Z519,Z519⟩,⟨Z1083,Z3462,Z1083,Z1083⟩,Z1612,Z2242⟩⟩,⟨⟨⟨Z156,Z2380,Z156,Z156⟩,⟨Z676,(R Z3131 u57 57),Z676,Z676⟩,⟨Z1314,Z3671,Z1314,Z1314⟩,Z1853⟩,⟨⟨Z267,Z2481,Z267,Z267⟩,⟨Z771,Z3269,Z771,Z771⟩,⟨Z1437,Z3842,Z1437,Z1437⟩,Z2017⟩,⟨⟨Z354,(R u118 Z2763 118),Z354,Z354⟩,⟨(R (R Z933 u81 81) u114 114),Z3353,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,Z1549,(R u41 Z2125 41)⟩,⟨⟨Z555,Z2962,Z555,Z555⟩,⟨(R u118 Z1139 118),Z3522,(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R Z1653 u88 88),Z2268⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u105 Z2313 105),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z581,Z3016,Z581,Z581⟩,⟨(R Z1196 u88 88),Z3572,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R Z1737 u33 33)⟩,⟨⟨Z185,Z2412,Z185,Z185⟩,⟨Z705,(R Z3183 u54 54),Z705,Z705⟩,⟨(R u25 Z1357 25),Z3716,(R u25 Z1357 25),(R u25 Z1357 25)⟩,(R Z1897 u33 33)⟩,⟨⟨Z292,(R Z2600 u52 52),Z292,Z292⟩,⟨Z791,Z3296,Z791,Z791⟩,⟨(R u89 Z1479 89),Z3865,(R u89 Z1479 89),(R u89 Z1479 89)⟩,Z2040⟩,⟨⟨(R Z403 u88 88),Z2796,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u24 Z990 24),Z3413,(R u24 Z990 24),(R u24 Z990 24)⟩,Z1575,(R u41 Z2184 41)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2342,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z614,Z3056,Z614,Z614⟩,⟨(R u24 Z1213 24),Z3612,(R u24 Z1213 24),(R u24 Z1213 24)⟩,Z1783⟩,⟨⟨(R u1 Z212 1),Z2431,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z728,Z3222,Z728,Z728⟩,⟨Z1401,Z3762,Z1401,Z1401⟩,Z1946⟩,⟨⟨Z316,(R u116 Z2664 116),Z316,Z316⟩,⟨Z812,Z3313,Z812,Z812⟩,⟨Z1513,Z3881,Z1513,Z1513⟩,Z2063⟩,⟨⟨Z499,Z2820,Z499,Z499⟩,⟨Z1056,Z3441,Z1056,Z1056⟩,Z1598,Z2229⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2368,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z647,(R u116 Z3096 116),Z647,Z647⟩,⟨(R u89 Z1273 89),Z3651,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1820⟩,⟨⟨Z251,Z2467,Z251,Z251⟩,⟨Z755,Z3256,Z755,Z755⟩,⟨Z1425,Z3821,Z1425,Z1425⟩,Z1991⟩,⟨⟨Z340,(R Z2705 u54 54),Z340,Z340⟩,⟨Z895,Z3333,Z895,Z895⟩,⟨Z1536,Z3909,Z1536,Z1536⟩,(R u41 Z2086 41)⟩,⟨⟨Z529,(R u118 Z2869 118),Z529,Z529⟩,⟨Z1095,Z3467,Z1095,Z1095⟩,(R u24 Z1624 24),Z2256⟩⟩,⟨⟨⟨Z161,Z2385,Z161,Z161⟩,⟨Z680,Z3141,Z680,Z680⟩,⟨(R u89 Z1318 89),Z3677,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R u116 Z1861 116)⟩,⟨⟨Z272,Z2485,Z272,Z272⟩,⟨Z775,Z3273,Z775,Z775⟩,⟨Z1442,Z3848,Z1442,Z1442⟩,Z2022⟩,⟨⟨(R u24 Z367 24),(R u118 Z2770 118),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z945,Z3370,Z945,Z945⟩,Z1555,(R u105 Z2144 105)⟩,⟨⟨(R Z560 u73 73),(R Z2970 u57 57),(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1148,Z3531,Z1148,Z1148⟩,(R Z1657 u88 88),Z2272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u105 Z2320 105),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z589,(R Z3025 u57 57),Z589,Z589⟩,⟨Z1200,Z3581,Z1200,Z1200⟩,(R (R Z1759 u97 97) u114 114)⟩,⟨⟨Z189,Z2416,Z189,Z189⟩,⟨Z713,Z3191,Z713,Z713⟩,⟨(R u89 Z1370 89),Z3722,(R u89 Z1370 89),(R u89 Z1370 89)⟩,Z1906⟩,⟨⟨Z297,(R u116 (R u113 Z2605 113) 116),Z297,Z297⟩,⟨Z795,Z3300,Z795,Z795⟩,⟨(R u89 Z1486 89),Z3869,(R u89 Z1486 89),(R u89 Z1486 89)⟩,Z2044⟩,⟨⟨Z470,Z2803,Z470,Z470⟩,⟨Z1018,Z3420,Z1018,Z1018⟩,Z1583,(R u105 Z2197 105)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2346,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z618,(R Z3074 u52 52),Z618,Z618⟩,⟨(R u24 Z1217 24),Z3616,(R u24 Z1217 24),(R u24 Z1217 24)⟩,Z1796⟩,⟨⟨(R u65 Z225 65),Z2435,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z738,Z3227,Z738,Z738⟩,⟨Z1405,Z3767,Z1405,Z1405⟩,(R Z1950 u54 54)⟩,⟨⟨Z320,(R u116 Z2674 116),Z320,Z320⟩,⟨Z816,Z3318,Z816,Z816⟩,⟨Z1517,Z3885,Z1517,Z1517⟩,Z2067⟩,⟨⟨Z503,Z2827,Z503,Z503⟩,⟨(R Z1068 u17 17),Z3447,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1602,Z2233⟩⟩,⟨⟨⟨Z141,Z2372,Z141,Z141⟩,⟨Z654,Z3108,Z654,Z654⟩,⟨(R u25 Z1289 25),Z3656,(R u25 Z1289 25),(R u25 Z1289 25)⟩,Z1840⟩,⟨⟨Z258,Z2472,Z258,Z258⟩,⟨Z762,Z3261,Z762,Z762⟩,⟨Z1429,Z3825,Z1429,Z1429⟩,Z1995⟩,⟨⟨Z344,(R u118 (R u113 Z2714 113) 118),Z344,Z344⟩,⟨(R Z905 u17 17),Z3339,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1540,Z3915,Z1540,Z1540⟩,(R u105 Z2102 105)⟩,⟨⟨(R Z536 u9 9),(R u118 (R u116 Z2878 116) 118),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R Z1120 u54 54),Z3493,(R Z1120 u54 54),(R Z1120 u54 54)⟩,Z1636,Z2260⟩⟩,⟨⟨⟨Z173,Z2390,Z173,Z173⟩,⟨Z689,(R Z3154 u121 121),Z689,Z689⟩,⟨(R u89 Z1322 89),Z3684,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z1873⟩,⟨⟨Z277,(R u49 Z2491 49),Z277,Z277⟩,⟨Z779,Z3277,Z779,Z779⟩,⟨Z1446,Z3853,Z1446,Z1446⟩,Z2027⟩,⟨⟨Z381,(R u118 Z2780 118),Z381,Z381⟩,⟨(R Z959 u17 17),Z3376,(R Z959 u17 17),(R Z959 u17 17)⟩,Z1559,(R u105 Z2148 105)⟩,⟨⟨Z567,Z2988,Z567,Z567⟩,⟨(R u24 Z1157 24),Z3545,(R u24 Z1157 24),(R u24 Z1157 24)⟩,Z1724,(R u41 Z2282 41)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700452 ok700452)
