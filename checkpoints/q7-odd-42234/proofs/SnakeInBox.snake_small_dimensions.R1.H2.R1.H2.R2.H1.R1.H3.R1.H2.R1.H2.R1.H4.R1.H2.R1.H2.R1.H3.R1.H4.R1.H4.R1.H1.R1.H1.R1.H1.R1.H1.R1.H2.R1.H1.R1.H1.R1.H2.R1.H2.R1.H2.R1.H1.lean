import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s2472424 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1076488969238724782) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 3391845) (lf 12013887651) (lf 12013887651)) (lf 68723570860077) (lf 121510733439131)) (node (node (lf 253969) (lf 139104127525053) (lf 253969) (lf 253969)) (node (lf 128105521160357) (lf 10200743941) (lf 128105521160357) (lf 128105521160357)) (lf 6644359235) (lf 12986944728738600452128)) (node (node (lf 1237015) (lf 3162391) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 12080021521) (lf 11879702695) (lf 11879702695)) (lf 120410282221763) (lf 1062977070777794724)) (node (node (lf 6241624093) (lf 3178813) (lf 6241624093) (lf 6241624093)) (node (lf 846777897163456660) (lf 125356808634426) (lf 846777897163456660) (lf 846777897163456660)) (lf 101553310987325458780586000) (lf 62129722712109))) (node (node (node (lf 1335443) (lf 132507192074417) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 3195245) (lf 125905424130211) (lf 125905424130211)) (lf 12685058205) (lf 68725718605909)) (node (node (lf 1433759) (lf 17249050873) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 15301640197) (lf 102816082665643) (lf 102816082665643)) (lf 55530505150531) (lf 9445746397716005191888)) (node (node (lf 31338296188937) (lf 3522845) (lf 31338296188937) (lf 31338296188937)) (node (lf 11216124826914660876304) (lf 15704342545) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 6241787981) (lf 131407143297191)) (node (node (lf 6375612447) (lf 3227975) (lf 6375612447) (lf 6375612447)) (node (lf 66524279021593) (lf 15033172052) (lf 66524279021593) (lf 66524279021593)) (lf 1794259) (lf 132507057873125))) (node (node (node (lf 319495) (lf 811059) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 3359091) (lf 56628003282983) (lf 56628003282983)) (lf 12819325103) (lf 139103053766861)) (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (node (lf 4094009387) (lf 10200743943) (lf 4094009387) (lf 4094009387)) (lf 56629748359235) (lf 106993846205060452603936802)) (node (node (lf 7969822186296669536392) (lf 3309863) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482931) (lf 126454038577176) (lf 1482931) (lf 1482931)) (lf 8707854109071898132676) (lf 1117024664621465828)) (node (node (lf 14966841503) (lf 3359055) (lf 14966841503) (lf 14966841503)) (node (lf 101716973658265) (lf 128657893703776) (lf 101716973658265) (lf 101716973658265)) (lf 14564352199) (lf 8855504637150434525356))) (node (node (node (lf 368645) (lf 136904835801273) (lf 368645) (lf 368645)) (node (lf 22542605918217) (lf 3375485) (lf 22542605918217) (lf 22542605918217)) (lf 17248526513) (lf 15101321435)) (node (node (lf 46730922074131) (lf 3244301) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 15301640199) (lf 12684992677) (lf 12684992677)) (lf 12101424440460528091144) (lf 1603340847750594628)) (node (node (lf 120407194820755) (lf 3375413) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538930286629) (lf 138549740404776) (lf 33538930286629) (lf 33538930286629)) (lf 16040730831) (lf 13355929156955920744490)) (node (node (lf 2617548835) (lf 3277149) (lf 2617548835) (lf 2617548835)) (node (lf 11584825526706189451290) (lf 136355548954736) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 136354476007576) (lf 7449960527)))) (node (node (node (node (lf 286727) (lf 62129856716849) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 3539301) (lf 29139809902627) (lf 29139809902627)) (lf 11658617006051033448476) (lf 120410684874907)) (node (node (lf 385031) (lf 1153060608667254972) (lf 385031) (lf 385031)) (node (lf 8560081976655523119240) (lf 12080021509) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624713411) (lf 123710025212113)) (node (node (lf 10268893331) (lf 3375385) (lf 10268893331) (lf 10268893331)) (node (lf 12819226795) (lf 589841) (lf 12819226795) (lf 12819226795)) (lf 129206509461699) (lf 1612349146651181126)) (node (node (lf 12684861595) (lf 3277119) (lf 12684861595) (lf 12684861595)) (node (lf 12819259543) (lf 136351925076026) (lf 12819259543) (lf 12819259543)) (lf 132505178595533) (lf 68726792478797))) (node (node (node (lf 1089541) (lf 132507057856689) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 3162479) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971885) (lf 53332555767885)) (node (node (lf 1187857) (lf 141303956250849) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 15704342533) (lf 129205167038635) (lf 129205167038635)) (lf 55531042054213) (lf 9445746397715736690848)) (node (node (lf 10330428896601853558792) (lf 3277089) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16174686383) (lf 16643981329) (lf 16174686383) (lf 16174686383)) (lf 7315628109) (lf 1071984270166769830)) (node (node (lf 4228112407) (lf 3408201) (lf 4228112407) (lf 4228112407)) (node (lf 12416622761) (lf 16107044948) (lf 12416622761) (lf 12416622761)) (lf 14698569875) (lf 139104127639781))) (node (node (node (lf 1368199) (lf 1859763) (lf 1368199) (lf 1368199)) (node (lf 11342766243) (lf 3506547) (lf 11342766243) (lf 11342766243)) (lf 12819341473) (lf 1135030266232520908)) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315267629) (lf 12080021511) (lf 7315267629) (lf 7315267629)) (lf 12027736546106338197510) (lf 15369789603)) (node (node (lf 50031738724379) (lf 3506473) (lf 50031738724379) (lf 50031738724379)) (node (lf 1532083) (lf 138548666662936) (lf 1532083) (lf 1532083)) (lf 6376005711) (lf 1117024664621449384)) (node (node (lf 53328528777241) (lf 3342673) (lf 53328528777241) (lf 53328528777241)) (node (lf 16711622825) (lf 126459138850916) (lf 16711622825) (lf 16711622825)) (lf 14564253847) (lf 1957999))) (node (node (node (lf 630829) (lf 136904768684216) (lf 630829) (lf 630829)) (node (lf 89462576903014139050622984) (lf 3473789) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 855787295642878112) (lf 15101321375)) (node (node (lf 46731190542357) (lf 3162383) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 15704342535) (lf 1433647) (lf 1433647)) (lf 1663051) (lf 1603340847750348836)) (node (node (lf 981871590655615122) (lf 3506485) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608782372) (lf 119858847760436) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14966972615) (lf 130307900334251)) (node (node (lf 2886000675) (lf 3277151) (lf 2886000675) (lf 2886000675)) (lf 105015911276715) (lf 51133398278171) (lf 110620845065368920025317422)))) (node (node (node (node (lf 548899) (lf 13577312605488510795824) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 3457383) (lf 55528357437477) (lf 55528357437477)) (lf 12685107357) (lf 990912328639266970)) (node (node (lf 647215) (lf 901214) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 589829) (lf 1400875) (lf 1400875)) (lf 15235342531) (lf 141302345490649)) (node (node (lf 1253527) (lf 3490073) (lf 1253527) (lf 1253527)) (node (lf 16040583343) (lf 14630469649) (lf 16040583343) (lf 16040583343)) (lf 1053955576194228418) (lf 13208364209366475784230)) (node (node (lf 14832378013) (lf 3359043) (lf 14832378013) (lf 14832378013)) (node (lf 104465954128022) (lf 15033172040) (lf 104465954128022) (lf 104465954128022)) (lf 1080978823360118928) (lf 62129722662957))) (node (node (node (lf 565253) (lf 132506789224625) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 3342703) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228341807) (lf 68725987057693)) (node (node (lf 663569) (lf 1157563659344281824) (lf 663569) (lf 663569)) (node (lf 129205167022243) (lf 16643981317) (lf 129205167022243) (lf 129205167022243)) (lf 97926681115943859833552900) (lf 7181475939)) (node (node (lf 119307280507029) (lf 3457315) (lf 119307280507029) (lf 119307280507029)) (node (lf 16174686377) (lf 92369177608216) (lf 16174686377) (lf 16174686377)) (lf 14832738507) (lf 128108608659625)) (node (node (lf 10805829783) (lf 3539273) (lf 10805829783) (lf 10805829783)) (node (lf 1515673) (lf 125358956118106) (lf 1515673) (lf 1515673)) (lf 51132995510293) (lf 139104127639725))) (node (node (node (lf 79791760533807327459983364) (lf 3080313) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503532199) (lf 3408249) (lf 15503532199) (lf 15503532199)) (lf 17248542905) (lf 1135030266232406172)) (node (node (lf 14161191059) (lf 3547567) (lf 14161191059) (lf 14161191059)) (node (lf 90673421238059478307651620) (lf 589831) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15503843527) (lf 15772442819)) (node (node (lf 10404368998033204142098) (lf 3244331) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550824083) (lf 11274977320) (lf 12550824083) (lf 12550824083)) (lf 7449731147) (lf 61030211084331)) (node (node (lf 10805829785) (lf 3473749) (lf 10805829785) (lf 10805829785)) (node (lf 34638710399019) (lf 138553766936676) (lf 34638710399019) (lf 34638710399019)) (lf 122060287918230) (lf 7584211047))) (node (node (node (lf 1679505) (lf 208915598770268) (lf 1679505) (lf 1679505)) (node (lf 10920724719606218145800) (lf 57349) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1153025970560958624) (lf 1843297)) (node (node (lf 83418980732527781374738436) (lf 3293455) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 16643981319) (lf 7449485359) (lf 7449485359)) (lf 58829979607107) (lf 130307766132933)) (node (node (lf 1946378261) (lf 3227961) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608667668) (lf 128654940913716) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1712209) (lf 1071986469458690218)) (node (node (lf 87650737709102135901454371) (lf 3408225) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855787295844221082) (lf 12765570287955625000986) (lf 132507192058063)))) (node (node (node (node (lf 1597573) (lf 132507192107217) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 3391851) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021045) (lf 53332555817037)) (node (node (lf 1695889) (lf 7382745150) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 14630469637) (lf 58827831861283) (lf 58827831861283)) (lf 1613893) (lf 141302345474265)) (node (node (lf 1253401) (lf 3244315) (lf 1253401) (lf 1253401)) (node (lf 62125695688745) (lf 15301640209) (lf 62125695688745) (lf 62125695688745)) (lf 5167996997) (lf 131407277777063)) (node (node (lf 1302559) (lf 3227973) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 16107044936) (lf 1515577) (lf 1515577)) (lf 5704933443) (lf 68726792429613))) (node (node (node (lf 1613957) (lf 9445818464107209818288) (lf 1613957) (lf 1613957)) (node (lf 8412526040113757855876) (lf 3457393) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12819325103) (lf 105181121531399715726917660)) (node (node (lf 1712273) (lf 3219847) (lf 1712273) (lf 1712273)) (node (lf 1053944579064422562) (lf 139271) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125357547602052) (lf 6913024067)) (node (node (lf 119309428007061) (lf 3309861) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557187619) (lf 10201235480) (lf 3557187619) (lf 3557187619)) (lf 15906513101) (lf 136905372803301)) (node (node (lf 12819095707) (lf 3260747) (lf 12819095707) (lf 12819095707)) (node (lf 16711622809) (lf 136354072559706) (lf 16711622809) (lf 16711622809)) (lf 1531270608053633044) (lf 139104396091597))) (node (node (node (lf 237585) (lf 25233924152) (lf 237585) (lf 237585)) (node (lf 15503581351) (lf 3506553) (lf 15503581351) (lf 15503581351)) (lf 12685090993) (lf 6510338079)) (node (node (lf 14161240211) (lf 3227913) (lf 14161240211) (lf 14161240211)) (node (lf 15906218155) (lf 14630469639) (lf 15906218155) (lf 15906218155)) (lf 44535120453641) (lf 59930162520133)) (node (node (lf 102814874558611) (lf 3178801) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638579221) (lf 126455112319016) (lf 31339638579221) (lf 31339638579221)) (lf 100949364644900102929465414) (lf 61030076801067)) (node (node (lf 15100813469) (lf 3391835) (lf 15100813469) (lf 15100813469)) (node (lf 34638576050203) (lf 138553901154406) (lf 34638576050203) (lf 34638576050203)) (lf 16711950553) (lf 7584210991))) (node (node (node (lf 1417373) (lf 1711436585126035516) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 139269) (lf 128105521160359) (lf 128105521160359)) (lf 5033730115) (lf 53332555735073)) (node (node (lf 99516339626131) (lf 3178773) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 10200743953) (lf 4228243495) (lf 4228243495)) (lf 12175328519692063694914) (lf 1062977070778040516)) (node (node (lf 4093911069) (lf 3391803) (lf 4093911069) (lf 4093911069)) (node (lf 846777897163571364) (lf 12482838586) (lf 846777897163571364) (lf 846777897163571364)) (lf 53331750395977) (lf 1941613)) (node (node (lf 15235063971) (lf 3514795) (lf 15235063971) (lf 15235063971)) (lf 1548349) (lf 122610379350227) (lf 1080995317913796814))))) (node (node (node (node (node (lf 286725) (lf 1974385) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 3424613) (lf 15235113123) (lf 15235113123)) (lf 68723570860061) (lf 121510733373595)) (node (node (lf 385041) (lf 140754468831452) (lf 385041) (lf 385041)) (node (lf 128105521225897) (lf 10201636888) (lf 128105521225897) (lf 128105521225897)) (lf 6644392003) (lf 1585320401457250336)) (node (node (lf 17044108140563) (lf 3211543) (lf 17044108140563) (lf 17044108140563)) (node (lf 12819243183) (lf 12080783412) (lf 12819243183) (lf 12819243183)) (lf 129206375243971) (lf 1892455)) (node (node (lf 85837127663781805736280084) (lf 3277117) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12416606375) (lf 126456320278586) (lf 12416606375) (lf 12416606375)) (lf 101553901283135817486237712) (lf 68726792478821))) (node (node (node (lf 1597587) (lf 132507191877809) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 3244397) (lf 99517413499043) (lf 99517413499043)) (lf 16980091061) (lf 51133398294557)) (node (node (lf 1695903) (lf 141304224686305) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 15301910628) (lf 129204361732267) (lf 129204361732267)) (lf 55531042021443) (lf 8302034753247350751392)) (node (node (lf 84626873552489231146975240) (lf 3178785) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11879702701) (lf 15704662122) (lf 11879702701) (lf 11879702701)) (lf 7315529805) (lf 1071984270166999238)) (node (node (lf 2080595991) (lf 3260743) (lf 2080595991) (lf 2080595991)) (node (lf 1405189058262892568) (lf 15301640276) (lf 1405189058262892568) (lf 1405189058262892568)) (lf 1728707) (lf 139104396091627))) (node (node (node (lf 581639) (lf 679987) (lf 581639) (lf 581639)) (node (lf 56628003266595) (lf 3391859) (lf 56628003266595) (lf 56628003266595)) (lf 12819325087) (lf 139103053766813)) (node (node (lf 5570207763) (lf 3293443) (lf 5570207763) (lf 5570207763)) (node (lf 7315234859) (lf 10201653272) (lf 7315234859) (lf 7315234859)) (lf 56630151028807) (lf 15504023779)) (node (node (lf 7969822190145161576584) (lf 3408169) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550840499) (lf 128653061865496) (lf 12550840499) (lf 12550840499)) (lf 1695823) (lf 1080992019110461608)) (node (node (lf 8191210140627843104918) (lf 3178833) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614280873) (lf 131956428636256) (lf 136901614280873) (lf 136901614280873)) (lf 14564352151) (lf 9298240007368015970476))) (node (node (node (lf 630789) (lf 140754200363224) (lf 630789) (lf 630789)) (node (lf 31339370061863) (lf 3391869) (lf 31339370061863) (lf 31339370061863)) (lf 12416589985) (lf 123710025195727)) (node (node (lf 46731190509587) (lf 3260685) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218149) (lf 15301927012) (lf 15906218149) (lf 15906218149)) (lf 1477220814650114056) (lf 1603340847750594596)) (node (node (lf 120409073901723) (lf 3391797) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339638464533) (lf 102266661453876) (lf 31339638464533) (lf 31339638464533)) (lf 13893198023) (lf 13355938164155175485482)) (node (node (lf 2885984291) (lf 3342685) (lf 2885984291) (lf 2885984291)) (node (lf 11584834533905444192282) (lf 138554572243056) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1794139) (lf 7449960495)))) (node (node (node (node (lf 548871) (lf 1657386792662171728) (lf 548871) (lf 548871)) (node (lf 55528088969251) (lf 3359079) (lf 55528088969251) (lf 55528088969251)) (lf 11658900734477227884572) (lf 999920078253867210)) (node (node (lf 647175) (lf 139104060407996) (lf 647175) (lf 647175)) (node (lf 8560118005452542083208) (lf 12080685108) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14161584323) (lf 141302345490653)) (node (node (lf 10268893331) (lf 3408153) (lf 10268893331) (lf 10268893331)) (node (lf 16040452267) (lf 1187912) (lf 16040452267) (lf 16040452267)) (lf 129207314800843) (lf 1612349146651181094)) (node (node (lf 14832345243) (lf 3309887) (lf 14832345243) (lf 14832345243)) (node (lf 12013854871) (lf 138550948364346) (lf 12013854871) (lf 12013854871)) (lf 132506252353743) (lf 68726792478765))) (node (node (node (lf 73733) (lf 132507057660081) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 3211631) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971869) (lf 68725987057749)) (node (node (lf 139273) (lf 17249018097) (lf 139273) (lf 139273)) (node (lf 102816082649251) (lf 15704563818) (lf 102816082649251) (lf 102816082649251)) (lf 55531042086981) (lf 9445746396616225063072)) (node (node (lf 10330428900450345598984) (lf 3359011) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11879686313) (lf 16644186232) (lf 11879686313) (lf 11879686313)) (lf 100344827939109294114947140) (lf 1071983720075411622)) (node (node (lf 6375596055) (lf 3424585) (lf 6375596055) (lf 6375596055)) (node (lf 12416622745) (lf 16643981396) (lf 12416622745) (lf 12416622745)) (lf 51132995625029) (lf 130307900350669))) (node (node (node (lf 1630343) (lf 1728691) (lf 1630343) (lf 1630343)) (node (lf 127004935774371) (lf 3539315) (lf 127004935774371) (lf 127004935774371)) (lf 17248542909) (lf 1008927827197264028)) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 12080701492) (lf 4094009381) (lf 4094009381)) (lf 13893165251) (lf 15772475619)) (node (node (lf 50031738740763) (lf 3522857) (lf 50031738740763) (lf 50031738740763)) (node (lf 1466531) (lf 98967321215016) (lf 1466531) (lf 1466531)) (lf 7449747535) (lf 1925227)) (node (node (lf 10625473221738958618640) (lf 3375445) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 16711622809) (lf 128658162139236) (lf 16711622809) (lf 16711622809)) (lf 14161600663) (lf 62129856929895))) (node (node (node (lf 9887797121271134814212) (lf 1153058409375531192) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920724719606218145828) (lf 3506557) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1153025970829459632) (lf 14967070927)) (node (node (lf 46732801155093) (lf 3211535) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 15704580202) (lf 3288719403) (lf 3288719403)) (lf 58829040083011) (lf 130307766132963)) (node (node (lf 981886983818403986) (lf 3522869) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363464596172608782356) (lf 123157382692916) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040714439) (lf 130307900137643)) (node (node (lf 3422871587) (lf 3318163) (lf 3422871587) (lf 3422871587)) (lf 105015911211163) (lf 52232909905995) (lf 132507192090855)))) (node (node (node (node (lf 9518817198302440767492) (lf 1657386792661942320) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894308389) (lf 3506535) (lf 55528894308389) (lf 55528894308389)) (lf 16980091067) (lf 999919527894007962)) (node (node (lf 9961593105864873607174) (lf 901182) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 32438613270563) (lf 1089608) (lf 32438613270563) (lf 32438613270563)) (lf 14161633475) (lf 123710025113761)) (node (node (lf 10671546515) (lf 3522841) (lf 10671546515) (lf 10671546515)) (node (lf 8781505959783715651750) (lf 14630920282) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1053962173398221003) (lf 128108608643271)) (node (node (lf 12684861589) (lf 3391811) (lf 12684861589) (lf 12684861589)) (node (lf 101167016493206) (lf 15301640264) (lf 101167016493206) (lf 101167016493206)) (lf 8855446076609906966672) (lf 68727060930637))) (node (node (node (lf 1122437) (lf 9445818464107210014928) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 3375473) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228341791) (lf 68725718556749)) (node (node (lf 1187977) (lf 3162371) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 16644087928) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840311491) (lf 6778806339)) (node (node (lf 119307817394327) (lf 3178789) (lf 119307817394327) (lf 119307817394327)) (node (lf 8855234388183685070992) (lf 98966247473176) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15906480331) (lf 136905372803303)) (node (node (lf 12819112095) (lf 3162443) (lf 12819112095) (lf 12819112095)) (node (lf 2039993) (lf 126458467762266) (lf 2039993) (lf 2039993)) (lf 1531274456545771588) (lf 139104396091621))) (node (node (node (lf 79791760605864921497911300) (lf 25233924152) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745419427) (lf 3424633) (lf 11745419427) (lf 11745419427)) (lf 12819243169) (lf 1826911)) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 1105992) (lf 11879686315) (lf 11879686315)) (lf 1035941177349128326) (lf 15772442787)) (node (node (lf 87421711769747) (lf 3260715) (lf 87421711769747) (lf 87421711769747)) (node (lf 1482805) (lf 119858042454056) (lf 1482805) (lf 1482805)) (lf 6375989319) (lf 59930565173323)) (node (node (lf 15100813471) (lf 3490133) (lf 15100813471) (lf 15100813471)) (node (lf 34638710399003) (lf 128658296356966) (lf 34638710399003) (lf 34638710399003)) (lf 118761350283414) (lf 62129856897103))) (node (node (node (lf 1286277) (lf 208915598770236) (lf 1286277) (lf 1286277)) (node (lf 10920724719606218129416) (lf 1105925) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1153024871049330848) (lf 53332690051153)) (node (node (lf 83418980840616371454885892) (lf 3326223) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3154468903) (lf 16644104312) (lf 3154468903) (lf 3154468903)) (lf 12175256455500821782594) (lf 130307766132901)) (node (node (lf 4093878299) (lf 3277113) (lf 4093878299) (lf 4093878299)) (node (lf 103916265447603) (lf 131953475846196) (lf 103916265447603) (lf 103916265447603)) (lf 53331750412361) (lf 1071986469458493610)) (node (node (lf 11208532131) (lf 3440993) (lf 11208532131) (lf 11208532131)) (lf 855787295844155546) (lf 12765570287955624935450) (lf 132507192058031)))) (node (node (node (node (lf 1204359) (lf 132507192107185) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 3441003) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100906021037) (lf 68725987057755)) (node (node (lf 1302663) (lf 7382745150) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 14630821978) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734143692867) (lf 123709890961569)) (node (node (lf 31338296188951) (lf 3277083) (lf 31338296188951) (lf 31338296188951)) (node (lf 62125695672361) (lf 15302008932) (lf 62125695672361) (lf 62125695672361)) (lf 6241755211) (lf 128108608413863)) (node (node (lf 2214846491) (lf 3342661) (lf 2214846491) (lf 2214846491)) (node (lf 31339638497305) (lf 16643981384) (lf 31339638497305) (lf 31339638497305)) (lf 5704933395) (lf 110016382146554406048989228))) (node (node (node (lf 1105927) (lf 9445818464106941382832) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 3482023) (lf 1368103) (lf 1368103)) (lf 12819325087) (lf 123709890977997)) (node (node (lf 1204243) (lf 3227907) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 1187847) (lf 1417261) (lf 1417261)) (lf 1026932878448541828) (lf 6913024035)) (node (node (lf 6789122479188201341064) (lf 3211559) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187603) (lf 119856968712216) (lf 3557187603) (lf 3557187603)) (lf 14832738501) (lf 132506789388457)) (node (node (lf 14966579355) (lf 3293515) (lf 14966579355) (lf 14966579355)) (node (lf 12416622761) (lf 138553095848026) (lf 12416622761) (lf 12416622761)) (lf 12544200348022960848916) (lf 139104396091565))) (node (node (node (lf 368657) (lf 141303956185305) (lf 368657) (lf 368657)) (node (lf 8486285992611741450374) (lf 3539321) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12685090977) (lf 6376087631)) (node (node (lf 7748434236364146507923) (lf 3293449) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686309) (lf 14630838362) (lf 11879686309) (lf 11879686309)) (lf 44535120437257) (lf 59930162520101)) (node (node (lf 120407060603027) (lf 3211569) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834789) (lf 128654135607336) (lf 33538661834789) (lf 33538661834789)) (lf 14027448523) (lf 13355938164705535475786)) (node (node (lf 15100813465) (lf 3440987) (lf 15100813465) (lf 15100813465)) (node (lf 11584834534455804051498) (lf 131957099724906) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 15101272217) (lf 7449960551))) (node (node (node (lf 1679517) (lf 141304224653533) (lf 1679517) (lf 1679517)) (node (lf 128104447402121) (lf 1187845) (lf 128104447402121) (lf 128104447402121)) (lf 5570601027) (lf 1585320401457348688)) (node (node (lf 99516339658901) (lf 3195157) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 10201735192) (lf 7449468967) (lf 7449468967)) (lf 113813212455107) (lf 1062977070778040484)) (node (node (lf 6241394717) (lf 3440955) (lf 6241394717) (lf 6241394717)) (node (lf 846777897163571348) (lf 12482936890) (lf 846777897163571348) (lf 846777897163571348)) (lf 62127843418185) (lf 62129722712165)) (node (node (lf 11476983971) (lf 3195235) (lf 11476983971) (lf 11476983971)) (lf 33539064504365) (lf 122610379350219) (lf 1080995317913796782))))) (node (node (node (node (node (lf 548869) (lf 62129856946257) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 3457381) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570810925) (lf 122610245066955)) (node (node (lf 647185) (lf 140754468831420) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 11274616837) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97322144410151951708749891) (lf 1585320401323032608)) (node (node (lf 1252013892092182534) (lf 3227927) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 16040468655) (lf 12482723857) (lf 16040468655) (lf 16040468655)) (lf 129207314784459) (lf 61029808365607)) (node (node (lf 10805813403) (lf 3162431) (lf 10805813403) (lf 10805813403)) (node (lf 12416606359) (lf 128655343566906) (lf 12416606359) (lf 12416606359)) (lf 101553901350691461298487312) (lf 59930565189709))) (node (node (node (lf 1597603) (lf 141303419347177) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 3309933) (lf 125905692565667) (lf 125905692565667)) (lf 16980091053) (lf 68725718605901)) (node (node (lf 1695919) (lf 17249050865) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 15435874309) (lf 102815948431523) (lf 102815948431523)) (lf 46734412161093) (lf 9445746397716005191840)) (node (node (lf 10330320810210796666888) (lf 3211553) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11879702697) (lf 16107044881) (lf 11879702697) (lf 11879702697)) (lf 6241755205) (lf 1071984270166999206)) (node (node (lf 4228112411) (lf 3342663) (lf 4228112411) (lf 4228112411)) (node (lf 1405189058262794264) (lf 15435874388) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 1728659) (lf 132507057873101))) (node (node (node (lf 1122439) (lf 203416228479026) (lf 1122439) (lf 1122439)) (node (lf 10846892702916925472774) (lf 3424627) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12819341497) (lf 139103322218701)) (node (node (lf 1812127763) (lf 3326211) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 11274616839) (lf 3288703013) (lf 3288703013)) (lf 12027628456416746422278) (lf 15772459235)) (node (node (lf 7969822190145161560200) (lf 3424553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12148170915) (lf 131951596797976) (lf 12148170915) (lf 12148170915)) (lf 5436465227) (lf 1117020816129425576)) (node (node (lf 1318945) (lf 3211601) (lf 1318945) (lf 1318945)) (node (lf 136901614280857) (lf 136354475212896) (lf 136901614280857) (lf 136901614280857)) (lf 14967054535) (lf 9298226494919463764140))) (node (node (node (lf 368669) (lf 140754200363192) (lf 368669) (lf 368669)) (node (lf 31338833174537) (lf 3416479) (lf 31338833174537) (lf 31338833174537)) (lf 17248493745) (lf 123710025195679)) (node (node (lf 46732801122323) (lf 3293453) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 15435874311) (lf 15906349229) (lf 15906349229)) (lf 1477224663142154248) (lf 1603336999258325028)) (node (node (lf 120409073868947) (lf 3424565) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538661720085) (lf 12080185396) (lf 33538661720085) (lf 33538661720085)) (lf 14966972619) (lf 131407546245323)) (node (node (lf 3422855203) (lf 3162463) (lf 3422855203) (lf 3422855203)) (node (lf 103916399648939) (lf 138555109113976) (lf 103916399648939) (lf 103916399648939)) (lf 52233044189259) (lf 7449927759)))) (node (node (node (node (lf 286739) (lf 1657386792662171696) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 3408231) (lf 55528894275619) (lf 55528894275619)) (lf 12685107381) (lf 999920078253867162)) (node (node (lf 385055) (lf 1153060608667254972) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 12482723845) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15235326147) (lf 123710025212065)) (node (node (lf 10671562903) (lf 3424537) (lf 10671562903) (lf 10671562903)) (node (lf 12819226791) (lf 688145) (lf 12819226791) (lf 12819226791)) (lf 129207314768067) (lf 1612345298024710182)) (node (node (lf 10805813397) (lf 3350935) (lf 10805813397) (lf 10805813397)) (node (lf 12819161239) (lf 688200) (lf 12819161239) (lf 12819161239)) (lf 132506252353741) (lf 68727060930661))) (node (node (node (lf 172037) (lf 141303419314385) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 3285391) (lf 125906229469349) (lf 125906229469349)) (lf 9298010295745849426076) (lf 53332555767837)) (node (node (lf 270353) (lf 17249018081) (lf 270353) (lf 270353)) (node (lf 129204361715875) (lf 16107044869) (lf 129204361715875) (lf 129204361715875)) (lf 97926090784102505085681668) (lf 1859683)) (node (node (lf 10330428900450345582600) (lf 3391779) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132503030833321) (lf 16912449553) (lf 132503030833321) (lf 132503030833321)) (lf 14027432139) (lf 132506789404901)) (node (node (lf 6375858207) (lf 3457353) (lf 6375858207) (lf 6375858207)) (node (lf 16711622837) (lf 16912449620) (lf 16711622837) (lf 16711622837)) (lf 51132995624981) (lf 130307900350637))) (node (node (node (lf 40134926082057) (lf 15168323762) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745435815) (lf 3252619) (lf 11745435815) (lf 11745435815)) (lf 12819308721) (lf 1135030266232520860)) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (node (lf 7315234853) (lf 12482723847) (lf 7315234853) (lf 7315234853)) (lf 127007486173379) (lf 15504007363)) (node (node (lf 50031738707987) (lf 3162411) (lf 50031738707987) (lf 50031738707987)) (node (lf 1466515) (lf 102265856147496) (lf 1466515) (lf 1466515)) (lf 5302214727) (lf 61030211084387)) (node (node (lf 10625756950164884652048) (lf 3391829) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 136901614182553) (lf 131956697071716) (lf 136901614182553) (lf 136901614182553)) (lf 14966907031) (lf 7584211051))) (node (node (node (lf 1286289) (lf 2072701) (lf 1286289) (lf 1286289)) (node (lf 10920688686960707141640) (lf 3539325) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1153025970829459616) (lf 14967070879)) (node (node (lf 46732801187861) (lf 3244303) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 16107044871) (lf 3288719399) (lf 3288719399)) (lf 58829979623499) (lf 128108474425541)) (node (node (lf 1286173) (lf 3178809) (lf 1286173) (lf 1286173)) (node (lf 11363446580124630417428) (lf 125356405981236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040845519) (lf 131407411962059)) (node (node (lf 6644097059) (lf 3342687) (lf 6644097059) (lf 6644097059)) (lf 102816351084699) (lf 52232909905947) (lf 132507192090831)))) (node (node (node (node (lf 1204357) (lf 1657386792527724592) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 3539303) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665325) (lf 1810525)) (node (node (lf 1302673) (lf 770110) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 688133) (lf 58827831877675) (lf 58827831877675)) (lf 15235375299) (lf 141302345490593)) (node (node (lf 1237139) (lf 3162395) (lf 1237139) (lf 1237139)) (node (lf 1450033) (lf 15033171985) (lf 1450033) (lf 1450033)) (lf 1679437) (lf 128108608643239)) (node (node (lf 14832345237) (lf 3178821) (lf 14832345237) (lf 14832345237)) (node (lf 104465954029718) (lf 15435874376) (lf 104465954029718) (lf 104465954029718)) (lf 1728595) (lf 68727060930605))) (node (node (node (lf 1220741) (lf 9445818464107210014896) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 3408241) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1432179320012783646) (lf 68725718556701)) (node (node (lf 1319057) (lf 3187075) (lf 1319057) (lf 1319057)) (node (lf 1053937981860438178) (lf 16912449541) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 112163408068740) (lf 6778806307)) (node (node (lf 119307280507017) (lf 3195173) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466419) (lf 102264782405656) (lf 1466419) (lf 1466419)) (lf 14027432133) (lf 132506789404841)) (node (node (lf 14966595743) (lf 3195211) (lf 14966595743) (lf 14966595743)) (node (lf 12416524441) (lf 128657491050586) (lf 12416524441) (lf 12416524441)) (lf 12544200348022960848916) (lf 132507057823949))) (node (node (node (lf 684626317392527492) (lf 25233924152) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005338427555) (lf 3449251) (lf 127005338427555) (lf 127005338427555)) (lf 17248542897) (lf 6510338139)) (node (node (lf 12013723795) (lf 3178761) (lf 12013723795) (lf 12013723795)) (node (lf 11611234469) (lf 688135) (lf 11611234469) (lf 11611234469)) (lf 44535120453701) (lf 8634112179769926238370)) (node (node (lf 102815008792731) (lf 3309867) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286643) (lf 123156577386536) (lf 33538930286643) (lf 33538930286643)) (lf 7449731143) (lf 59930565173291)) (node (node (lf 10805813401) (lf 3539285) (lf 10805813401) (lf 10805813401)) (node (lf 34638576115755) (lf 131956831289446) (lf 34638576115755) (lf 34638576115755)) (lf 122060287819926) (lf 62129856897071))) (node (node (node (lf 1417349) (lf 208915598639164) (lf 1417349) (lf 1417349)) (node (lf 128104447402149) (lf 1089543) (lf 128104447402149) (lf 128104447402149)) (lf 1597507) (lf 53332690051105)) (node (node (lf 86321931657363) (lf 3490067) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 16912449543) (lf 4228243499) (lf 4228243499)) (lf 12175328513094859710530) (lf 128108474179749)) (node (node (lf 6241361947) (lf 3309881) (lf 6241361947) (lf 6241361947)) (node (lf 103915996881045) (lf 136351522422836) (lf 103915996881045) (lf 103915996881045)) (lf 62127843434569) (lf 1062978719843958954)) (node (node (lf 11476967587) (lf 3473761) (lf 11476967587) (lf 11476967587)) (lf 846779546229620890) (lf 12765561280206010400794) (lf 131407411994831)))) (node (node (node (node (lf 1335431) (lf 141303419363561) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 3457387) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021021) (lf 53332555816989)) (node (node (lf 1433735) (lf 141304224751857) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 15033171973) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530236715075) (lf 123709890896033)) (node (node (lf 18143619751945) (lf 3440925) (lf 18143619751945) (lf 18143619751945)) (node (lf 11215841098488869093392) (lf 15435874321) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7315497035) (lf 131407143526599)) (node (node (lf 2214846487) (lf 3162439) (lf 2214846487) (lf 2214846487)) (node (lf 66524279119913) (lf 16912449608) (lf 66524279119913) (lf 66524279119913)) (lf 6107586627) (lf 110016824881924623630434348))) (node (node (node (lf 73735) (lf 9445818463007429755056) (lf 73735) (lf 73735)) (node (lf 25841275035683) (lf 3506545) (lf 25841275035683) (lf 25841275035683)) (lf 1564847) (lf 139103322218715)) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (node (lf 3288703019) (lf 1105937) (lf 3288703019) (lf 3288703019)) (lf 125358017388676) (lf 7181459523)) (node (node (lf 7969714099905612644488) (lf 3227943) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959840803) (lf 123155503644696) (lf 3959840803) (lf 3959840803)) (lf 15906480325) (lf 136904835899561)) (node (node (lf 12819095703) (lf 3342667) (lf 12819095703) (lf 12819095703)) (node (lf 12416622745) (lf 125359358771296) (lf 12416622745) (lf 12416622745)) (lf 1531274456545656852) (lf 139104127590605))) (node (node (node (lf 630801) (lf 141303956185273) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 3187075) (lf 1384489) (lf 1384489)) (lf 17248526521) (lf 6376087583)) (node (node (lf 1220629) (lf 3178765) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 15033171975) (lf 12685025453) (lf 12685025453)) (lf 1477224663142154308) (lf 55531981545509)) (node (node (lf 120409073885339) (lf 3244337) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661834773) (lf 131952670539816) (lf 33538661834773) (lf 33538661834773)) (lf 14027448519) (lf 13355938164705535475754)) (node (node (lf 8264866511433774596240) (lf 3490139) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 11584834534455804051482) (lf 136355146301546) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 16711884953) (lf 61030076833871))) (node (node (node (lf 1679533) (lf 141304224653501) (lf 1679533) (lf 1679533)) (node (lf 101716705222821) (lf 1089553) (lf 101716705222821) (lf 101716705222821)) (lf 6644342851) (lf 12986944728738600452128)) (node (node (lf 702645114753925252) (lf 3227925) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7449600047) (lf 11274616849) (lf 7449600047) (lf 7449600047)) (lf 120410416455883) (lf 1044961022799544484)) (node (node (lf 4093878293) (lf 3506491) (lf 4093878293) (lf 4093878293)) (node (lf 828761849185206420) (lf 119859250413626) (lf 828761849185206420) (lf 828761849185206420)) (lf 62128917192781) (lf 68727060930667)) (node (node (lf 12013854883) (lf 3309923) (lf 12013854883) (lf 12013854883)) (lf 33539064504349) (lf 122610379350171) (lf 1080995317913600174))))) (node (node (node (node (node (lf 155655) (lf 62129856946225) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 3506533) (lf 1351717) (lf 1351717)) (lf 68723570810909) (lf 122610245001371)) (node (node (lf 253959) (lf 140754468700348) (lf 253959) (lf 253959)) (node (lf 8560118009301034123428) (lf 11275378728) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13356277955) (lf 123710025212121)) (node (node (lf 1252017190627065862) (lf 3277079) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11745452199) (lf 12483436602) (lf 11745452199) (lf 11745452199)) (lf 120410416439491) (lf 61029808136231)) (node (node (lf 10537361557) (lf 3211583) (lf 10537361557) (lf 10537361557)) (node (lf 12416508055) (lf 131953878499386) (lf 12416508055) (lf 12416508055)) (lf 123709085573325) (lf 59930565189677))) (node (node (node (lf 873787397950718084) (lf 132507057856721) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 3342701) (lf 125906229436579) (lf 125906229436579)) (lf 16980091037) (lf 68725718605853)) (node (node (lf 927837191354318982) (lf 17249050849) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204227498147) (lf 15436128358) (lf 129204227498147) (lf 129204227498147)) (lf 55530505183301) (lf 9445746397716005126304)) (node (node (lf 10330428900450345598996) (lf 3244321) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132503030849705) (lf 16107315312) (lf 132503030849705) (lf 132503030849705)) (lf 7315497029) (lf 1044962122311188646)) (node (node (lf 6375596059) (lf 3375433) (lf 6375596059) (lf 6375596059)) (node (lf 1515701) (lf 15704342612) (lf 1515701) (lf 1515701)) (lf 14698569923) (lf 132507057873069))) (node (node (node (lf 1237127) (lf 1859795) (lf 1237127) (lf 1237127)) (node (lf 10847144907794593103878) (lf 3473779) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12819341489) (lf 139103322218653)) (node (node (lf 5570256915) (lf 3350935) (lf 5570256915) (lf 5570256915)) (node (lf 4094042157) (lf 11275395112) (lf 4094042157) (lf 4094042157)) (lf 98531217785703672605851654) (lf 15369789635)) (node (node (lf 1269787) (lf 3457321) (lf 1269787) (lf 1269787)) (node (lf 12148170899) (lf 136349643374616) (lf 12148170899) (lf 12148170899)) (lf 5436465223) (lf 1117024664621465768)) (node (node (lf 53328528793625) (lf 3244369) (lf 53328528793625) (lf 53328528793625)) (node (lf 12416524441) (lf 138553498501216) (lf 12416524441) (lf 12416524441)) (lf 14967054487) (lf 9298240007367613317292))) (node (node (node (lf 630813) (lf 140754200232120) (lf 630813) (lf 630813)) (node (lf 31338833158153) (lf 3441021) (lf 31338833158153) (lf 31338833158153)) (lf 17248493729) (lf 15101321423)) (node (node (lf 29139004497941) (lf 3326221) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 15436144742) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1477224663142137864) (lf 13134568224772871192612)) (node (node (lf 837756402579759250) (lf 3473717) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 93089501971846011145191444) (lf 12080283700) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 16040714443) (lf 131407546245291)) (node (node (lf 6644080675) (lf 3211615) (lf 6644080675) (lf 6644080675)) (lf 103916399583387) (lf 52233044189211) (lf 7449927727)))) (node (node (node (node (lf 548883) (lf 13577312605488510795824) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 3424615) (lf 29140078370853) (lf 29140078370853)) (lf 12685107373) (lf 999920078253801626)) (node (node (lf 647199) (lf 7449862207) (lf 647199) (lf 647199)) (node (lf 8560118009301034107016) (lf 12483338298) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624729795) (lf 123710025179345)) (node (node (lf 10671562903) (lf 3473689) (lf 10671562903) (lf 10671562903)) (node (lf 16040452263) (lf 1187924) (lf 16040452263) (lf 16040452263)) (lf 981897982156300482) (lf 1612349146650951718)) (node (node (lf 12684894365) (lf 3547567) (lf 12684894365) (lf 12684894365)) (node (lf 104465954128038) (lf 14630469704) (lf 104465954128038) (lf 104465954128038)) (lf 1008921229322190992) (lf 62129722662989))) (node (node (node (lf 303109) (lf 141303419314353) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 3309935) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 68725987057741)) (node (node (lf 401425) (lf 17248952545) (lf 401425) (lf 401425)) (node (lf 129205167055019) (lf 16107217008) (lf 129205167055019) (lf 129205167055019)) (lf 97926681079912863791333380) (lf 6913040483)) (node (node (lf 88520954929301) (lf 3424547) (lf 88520954929301) (lf 88520954929301)) (node (lf 16174686381) (lf 16912621692) (lf 16174686381) (lf 16174686381)) (lf 13758980293) (lf 136904835916005)) (node (node (lf 10805829787) (lf 3490121) (lf 10805829787) (lf 10805829787)) (node (lf 1515689) (lf 123159932829786) (lf 1515689) (lf 1515689)) (lf 46734814781461) (lf 139104127639757))) (node (node (node (lf 79790579942186610048679940) (lf 2039929) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 3375481) (lf 127005338443943) (lf 127005338443943)) (lf 12819308705) (lf 1135028616763637916)) (node (node (lf 12013707411) (lf 3514795) (lf 12013707411) (lf 12013707411)) (node (lf 7315365933) (lf 12483354682) (lf 7315365933) (lf 7315365933)) (lf 15503777987) (lf 15504007331)) (node (node (lf 10404224882845128286226) (lf 3195179) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550824099) (lf 11274879016) (lf 12550824099) (lf 12550824099)) (lf 6375989323) (lf 61030211084363)) (node (node (lf 10805829789) (lf 3424597) (lf 10805829789) (lf 10805829789)) (node (lf 1531963) (lf 136354743648356) (lf 1531963) (lf 1531963)) (lf 122060287918278) (lf 62129856929839))) (node (node (node (lf 1417361) (lf 68726792364093) (lf 1417361) (lf 1417361)) (node (lf 10920724715757726105608) (lf 3383707) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1153025970829394080) (lf 1008928926708908190)) (node (node (lf 83417800140907063963435012) (lf 3260687) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 16107233392) (lf 4228259887) (lf 4228259887)) (lf 58829979639883) (lf 128108474425509)) (node (node (lf 2214830107) (lf 3211577) (lf 2214830107) (lf 2214830107)) (node (lf 11363464594523139899412) (lf 126455917625396) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8781650092566125297862) (lf 1071986469458690250)) (node (node (lf 6644129827) (lf 3375457) (lf 6644129827) (lf 6644129827)) (lf 855787295844221098) (lf 12765570287955625001034) (lf 132507192090799)))) (node (node (node (node (lf 1335429) (lf 141303419363565) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 3359083) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665309) (lf 53332555817045)) (node (node (lf 1433745) (lf 7382745150) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 1089620) (lf 58827831894059) (lf 58827831894059)) (lf 8338874188302428700867) (lf 123709890961617)) (node (node (lf 1302679) (lf 3195163) (lf 1302679) (lf 1302679)) (node (lf 62125695688749) (lf 15033573472) (lf 62125695688749) (lf 62125695688749)) (lf 5436448843) (lf 131407277777095)) (node (node (lf 14832607389) (lf 3195205) (lf 14832607389) (lf 14832607389)) (node (lf 104465551376534) (lf 15704342600) (lf 104465551376534) (lf 104465551376534)) (lf 6107603027) (lf 68726792429645))) (node (node (node (lf 1351813) (lf 8892402629997261095088) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 3441009) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1564859) (lf 105180088500219139439820828)) (node (node (lf 1450129) (lf 3195139) (lf 1450129) (lf 1450129)) (node (lf 1053944578930204834) (lf 16912523388) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1026932878448541828) (lf 7181492323)) (node (node (lf 119307817394325) (lf 3227941) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959857203) (lf 10201137176) (lf 3959857203) (lf 3959857203)) (lf 14832771277) (lf 136904835915945)) (node (node (lf 10671579287) (lf 3244363) (lf 10671579287) (lf 10671579287)) (node (lf 16711622825) (lf 131956025983066) (lf 16711622825) (lf 16711622825)) (lf 1531274456545771540) (lf 132507057823917))) (node (node (node (lf 756683911430455428) (lf 25233924152) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15503515811) (lf 3473785) (lf 15503515811) (lf 15503515811)) (lf 17248542881) (lf 6510338127)) (node (node (lf 12013756563) (lf 3211529) (lf 12013756563) (lf 12013756563)) (node (lf 12684992683) (lf 1106004) (lf 12684992683) (lf 12684992683)) (lf 40136939708425) (lf 1876069)) (node (node (lf 120407194837147) (lf 3457325) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339638579237) (lf 125355600674856) (lf 31339638579237) (lf 31339638579237)) (lf 7449862223) (lf 61030076801099)) (node (node (lf 123705863938201) (lf 3359067) (lf 123705863938201) (lf 123705863938201)) (node (lf 34638576115739) (lf 136354877866086) (lf 34638576115739) (lf 34638576115739)) (lf 122059885166742) (lf 7584211023))) (node (node (node (lf 1679493) (lf 1711436585126035516) (lf 1679493) (lf 1679493)) (node (lf 128104984289447) (lf 1106053) (lf 128104984289447) (lf 128104984289447)) (lf 4765294659) (lf 53332689952801)) (node (node (lf 99516071190675) (lf 3522835) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 16912539772) (lf 7449468971) (lf 7449468971)) (lf 12175328519692063703115) (lf 130307497435301)) (node (node (lf 2214830101) (lf 3359035) (lf 2214830101) (lf 2214830101)) (node (lf 6936804533563976614036) (lf 138550545711156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 62128917192783) (lf 1071985919098699946)) (node (node (lf 12013838499) (lf 3490145) (lf 12013838499) (lf 12013838499)) (lf 855786745484361882) (lf 12765570287405265141786) (lf 131407411994799)))) (node (node (node (node (lf 1597575) (lf 132507192074449) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 3178861) (lf 99517145063587) (lf 99517145063587)) (lf 12685058221) (lf 51133398294605)) (node (node (lf 1695879) (lf 141304224751841) (lf 1695879) (lf 1695879)) (node (lf 10994736881380318609451) (lf 15033475168) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 46734412128323) (lf 123709622460577)) (node (node (lf 31338296188949) (lf 3490077) (lf 31338296188949) (lf 31338296188949)) (node (lf 11216124826914795126800) (lf 15436226662) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 5436448837) (lf 127008828350631)) (node (node (lf 4228128799) (lf 3211591) (lf 4228128799) (lf 4228128799)) (node (lf 66524279119897) (lf 14630469716) (lf 66524279119897) (lf 66524279119897)) (lf 6107586579) (lf 110016824868412175078228012))) (node (node (node (lf 188423) (lf 811091) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 3539313) (lf 56627600613411) (lf 56627600613411)) (lf 1564831) (lf 123709890977949)) (node (node (lf 1812111379) (lf 3260675) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 1187975) (lf 3020251173) (lf 3020251173)) (lf 1630279) (lf 7181459491)) (node (node (lf 7969822190145161576596) (lf 3260711) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959840787) (lf 125354526933016) (lf 3959840787) (lf 3959840787)) (lf 15906611405) (lf 136905372803241)) (node (node (lf 14966579351) (lf 3457357) (lf 14966579351) (lf 14966579351)) (node (lf 16711622837) (lf 126458870415456) (lf 16711622837) (lf 16711622837)) (lf 14967054547) (lf 139104127590573))) (node (node (node (lf 237573) (lf 141303956054201) (lf 237573) (lf 237573)) (node (lf 26940786663461) (lf 3219847) (lf 26940786663461) (lf 26940786663461)) (lf 12685025441) (lf 12913153249393756454942)) (node (node (lf 29138736029715) (lf 3195149) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 15033491552) (lf 15906250925) (lf 15906250925)) (lf 12101424440460528091144) (lf 59930162274341)) (node (node (lf 102815008776339) (lf 3309873) (lf 102815008776339) (lf 102815008776339)) (node (lf 29140480991253) (lf 136350717116456) (lf 29140480991253) (lf 29140480991253)) (lf 14966989007) (lf 13355938164705535279146)) (node (node (lf 1335331) (lf 3178845) (lf 1335331) (lf 1335331)) (node (lf 11584834534455803985946) (lf 138554169589866) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 136904298930329) (lf 61030076833839))) (node (node (node (lf 918828892453732484) (lf 141304224522429) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289445) (lf 1187973) (lf 128104984289445) (lf 128104984289445)) (lf 5033746499) (lf 1585320401457348640)) (node (node (lf 810733704834072708) (lf 3277077) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11879702699) (lf 11275477032) (lf 11879702699) (lf 11879702699)) (lf 129206509478091) (lf 1062975421309026468)) (node (node (lf 6241361941) (lf 3522875) (lf 6241361941) (lf 6241361941)) (node (lf 846776247694688404) (lf 123157785346106) (lf 846776247694688404) (lf 846776247694688404)) (lf 62128917192777) (lf 62129722712141)) (node (node (lf 15235080355) (lf 3375461) (lf 15235080355) (lf 15235080355)) (lf 68723570860085) (lf 121510733439179) (lf 1080995317645164718))))))
set_option maxRecDepth 524288 in
private def p2472424 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x258a694c6610ba1349e4d48d2594ca2802691c7bb00fd348652c8d1f93f22442388c7db0e2134764298d1b9196294a48aca5d1229346644a85571125345e049815111d6345652f89169a270d2420983f09a231e3462d4d0f89f6125a686c42f1129342e3eb88909a13108c1d3846c9a0f0cc42384d058cc6142c3074d0386920e42680c7d9112533fe1a083ad0721251e466894699fb21144b08a6f148133ee335850b0c2524fe3df807e800724fc217811b0346040402f802f005a00045388003020e0ecc671890307222a2445c833506da245c4b48151119e274c63a8a9499f31cdc67bc3c910c933d631585bc99e71f94678c6571121000e001893e99df194c4484003956210bc001811b020200bc0168cdf150a0ebc671839115120cd46644ced90ea339e5288ce594ca298a653c5d9115a218a49fc93f1562000c08d81a30202017c0008a71020e24044818905116a22e445e892312b2245c476814f194e0542667c3b719c9329e02f8a79005e00b40158ccf150a329c55281cd0caa339c53d8a7314f200bc0158a7118d6338c12c843f014e150c0498a9518ea2734464894311360bc41344ca7950a04640308a79005e00b40158703194e2a7432a8ceb15120cdc1b689631192250c44d82690fa21f9c18f4ceb876629cc014834118d6338c186825b004207cc674c37906fa108407e4ca7805e00b401585d9194e339e544833706da258c464894304dd329e1d68ca6999f0edc6678aa519cb094439b8393191e133c5ff4ccf80be29e453881cd0caa226c3f28cce98eb00c40168c74994f329c4334cd9877e219249fc0030236068c080805f000229c40838903120a22e445e891711da053c66c893f1549338632a8894927f24fc6704ce386820e9c1c8493f84a2331c5448337005e00b4128893e99c32a1466fc02f00563376639826e9927324c4a34cdb8cda175a66cca7914e222544498557199d335e2e88cd58ca62252669c33108e533462868612999f1f9c049493f998e24fa4b5c8d112d533361e48331051931a62ec8c68927f332454448c1919216d6528885486cf109403f400386ce2a1411d811b0346040402f8a790006000453881071202240c48388b5117223044918917127e053c0a8824505f2331c5448c8712d2233c4e985b4999700bc0168cc990ae2944532896306d9331e1a083a9072533162dc8cc3919e274a660c8a110cd32fe3728cbd8b7232ee5028a3b13a132e61b68cb793a632d64fc8968996726a4658ca65139932be1e18868995b0db43728cab9852259a653c8a9194d32a635b87db0e11329e5568ca58fa2224a651c709194331845274c9f902632765298a55146d326e30d88749933130c3844c978d5e1b9264ac9ad192728ec52b4c918b161a9a647ca73005232361a6834b004d24f6526893c99172284644c3b310c9319e6438a8893470f6c4bbc8d312ed254e1d3839286cf254c11d811b0346040402f802f0056000453881071206241448388b9117a230448b88ed127e268c0a78c67156231ac5448c8712c623244a1836704e5321e19b8c85805e00b41b64c838766219a1b3c23b18d62a2419b8a7914e20bb40498c8506ce234c641842f07660e52642c315038a0fe41ff8ab5076622842394c83862a07144bb83db07f20ecc641847298cf29e45388c850482319c0494c7398e6251a642c031005e00ac002800314e2091c04882ed1522132413984e3135e2522641c8ab155a1f5c44949af919e26ba640c7a9110931fe3e4889298fb0efc63cc8ab10c9268652689a092a7068c179895307b231e2636c6b710890d9e017802d12c2293c1b38c6d151131ee1d38c6e98f30bcc0308a790006000453881071206241448388b9117a23044a788ed127e0a7404982470fba224a63bc4bf0e1131d62cb85b898e7233452b885698cf216452b88cd135a319c5484c7190ae30d661a89628b6b073444a8031005a19d42f685b51529319e018802b18cd31be211847298db31ac42c8ab098d70d041d6839298d322a44314c6789c6151c273495380c2017c0018001029e0a6c48d8a2d12a5319619b83ff06d1318e4b08c6194de282a62fc53b00fd317625486e498b71abc3714c598b2e211261ec5311879315e175829a98ab26cc52e899498a71bf437d853d0f6e01fa628c6fd0df614f425a4c438ad6310a627c2b10eed3136358877b0eb9092e12587370e4d312e3f5877698931ac43c1875a988f2984622ca6f142d310e18880a698831b3c0134c3f8d621d8a61dc6c7187530f6299888298771b240134c398d92213261bca01186b29945284c33967a03ac5b54c31947628425fdcbfb002530be06e85b6985b081c37f4c2b82ca1832614c8cd1409309e365884c984b22dc0094c238dfe1be439e82309813004c10a8c089843190403f4c1f869e0d440134c1d8ee21ddc172853300fd306e4758c1980d6305e45c88de982b1f2c3854c13916a0394459c8b300253046368850d0ee9303e36886d3004d30360768c0b8026302603588b314ba2372603c8e914ba270a602c70d177d300e3d887af00fd30061a1840d07e12ffe4248bea97fb12a45c84bfb812622dc52f88ea97f323ac0494bf790e22fd64658a6697e729045378a4e97e31234244876e97df168c2d2802697db04442e94beb84a21c9a5f4c21f06f92f9e0b3801500fd) (ReplayFast.packedGroup 6 0x36ce6d787bd0f7e36ca6dbc6c30df936d66d787bb0f7236ce610807f1b63109c4434daf910622142128c209b5b0e6c6d5c04d025936a632a8bb89b4f1684309860b0bae034c32181669843190c6104da58996125a50bc87714c2234c50b8a410eb617ac4224da3878e076c0a14da188460dea6afcd5f12c5367e3298d9d8f922242691c1910a7e348a6cdc33108d5366661b88509b2f23246caca5110a1364e12483929b23212c1c84d8f9a3621426c6ca3b1359362e2668c7f0e5536261a0837c9b0f26b44668a5710a136163f887229b07095c1c946958d2a050a6c0caa90f062a826bfc5d70e3f1c7c4264d77996229426b6c2e100fd343e1e2886692031b2c39141059562343c08289009a8332c42de490180062a042ee8d40874708ec1c941059a1e2ac40828399020200c4017802d005622b445088ab153a2ad45568cb3151a0cdc1ff836f12c623244d48d6c820b343c001800114e204141d1890114ba25b26b7c5dd10d1343e5588d0f00062a042ee8d6f10cd357e53289429a1f2ac46878a89020235bc6af88ad1539357e54a8d77156a18ac6af83ff19662a326bbca951aee23244d48031005622746b68aac9aef00c4017802d1aed357e017802d1abd35be00183b91501343e0018a81078a17744338101115a22844558a9d156a35bc5564cdf98c227fa53ccaa51aae2a824c4c093086a23bc5168988918308ec387405f8d8a2132001c10100062ac402f839f118200bc0168963190e0db45468335196610dc1d78397150a08ec66f4911899612cc687405f80062ac40808a8919c60d041d38393085e017c1d08a8504a22a944288a51119228044498d570fa21f6c5508aad155208b439d88f38d8a1e8437d405f80062ac40808a8919c610bc02f8a79005a00ac0008a7110aa295c52c88cd119e26b44888895025a06ac4798107039a240452e89229a6715246994d7d8776341a669c3bb19a5279652e89e49af70c942344d6b806200ac6b54cf5806200b467a4d79868610341bc4ccf87760cc423448f3806200ac32986770caa2a642d085d7097e333a463c093118e23ca6b9c3ff07b935862bf86829ab7282c53789a69a5327544b5837099d721243b844df82ca184a08dc5a11a51000e08080030236137c6a08a910bb22a741cc8031005621946758a8907362a1467c8d5a99d70e644328d4115222a542ec8a9d023200c4016802b1ac216f44e688c91352139c2bf8aad0e7e1ccc6754d618c2a18ac4a58ab49ab72a9439f873d155a2a842bf8d571a4e139a6a0c39910cd137e26f85d9153a2a545488031005a22844558ab5155a18ac2bf8d410b79319e4e68a6513e1137e018802d115a228454e8ab5152a18ac2de89cd119227c433f86530caa3582001c0030202356c6b985d9153a2a5426f842f1af2274c4678969076632cc67f8c67151935e653d8031005e00b401485bd0c2a18ac55a888711060fe42118427084a1de4544807f06e21ef42dc8967154220fc4668a050dcd35de4b189cd06da22f642185b889bf176454e8a95152200c4016802b117a35dc2de89cd119226a444a86530cee195426f8a99097e16842eb4d77805e00b430a862b156a221c1fc842308262a245468371066e35d64b283dd119625ea45ec031005a00ac096890b119227342de86150c562ad444383f9084622f26b9cd5b190535c624384d29ab70404018802d005622b445088ab153a2ad45568a95152218ac2bf85bd139a23244d489f109be19ec25f86530caa356c2eb4d6f806200b40158a910afe2a5431585bd139a23244d489f109be19ec25f86530ba935b65488d6b8afe139a6b4c3ad10d1359e3da807e9297108c44348d191a2252a6b2c7a1106d358e3f28890928b29544a24d619ab617426afc3711a9e21d26aeccbd18b9356e2d08a989ab31de44394d57806200bc64b4d55847609ba6a9c7b5107935463dc8d229a9f2fd44b24d4d97ea273a6a5c7d11a931abc3844d478d5e1c32681c6af0fa21c2a659c4371a05245e1288724917b225c54440639a4a250a001c003034604040008a71020e241445e88ed00c6245c53d8a7314f229c465983a1073e2a145448cc704a209346718aa5087e029c2a180930fce224a667c4df1521245e217891707320e7c1c883411511245e000805f034629c408389031172245c0a783d3085e000c080889719c62a22659c02d005634ba031c05f034600045388107120622e448b8151029e000c080803100562ac4031842f07a633fc544889707320e6c5428ccf154a351c43288670e7e17645488aad153a2a542bf8c751966139a6a3c8ad11562a745568d458caa34ee3e88890912f00bc016802b025a0dc433ecd2b1215018e558805f034600045388107120622e448b8151029e241445e88ed136a000c018802d1a760e6444b88670bb22a7454a86170b2e16f44e589cd11a623244eb89f100c629e40028a710caa17bc33e8545012613d43f1889a9a870c340534d41939e1a1469fc8cb13e5225e53c8a71115a22ac54e8aad0caa225c3eb87d9012534f64e98875119e29aa69dc031005a00ac096890b121a23244658963139a27cc6438a891a7634c42ec8a9d152a185c2de4d3b915a228454e8ab50caa186c33f4d398e66218a69bc6571a6b1a0c699c54b112134c61df88669a5f04b4696c911119e296442a4d2b94ca)) (q (ReplayFast.packedGroup 6 0x23762ee8d0e9197232c3d1809700de21fc40e87730ede080c42482b31a1a0fc2465cd9d1d7123261a483f0916b2c8c30a8abb14f602a444888950f920bf43f087db163e3adc595885114a2294c46488cb139a28044f9867f033e024c47488b511ba3ae43968b1b16161ac471f84a918ba380c2de82cd02ee01aa75cc0b9016e20ec43d88369d6f02e405b889d0e6620ea75ac34116053ac6038806d0926192c2fd85a1162e3a8458786530c2a3ac45854eb386920aca758c68713e223244e68a011d6239c45914eb19d622c6c25485b3107e224437087c90fa21de43b786cb163d3ac604b806f0f521b143ba884d06923aa61a582b29d331de43704e198d0e283e69f8850919b081c345c0eb06d91a1e2bf867a89273a8458786530c2a1a1c34586611626165c7548b2b10ce218c2498b1f1a622c0c5078e19163e2c6c3578213161612a462e8a05119a27442dd80eb1d31377e4018742941f1ce469d8b2691a72954507449390c6165c04c8abf14fe1ccc39b872f16162c9c57f8b1b1bbe1de43bd8b230d96234c19a884d09262fbc3ba82b1160e0cdc75848d38b2e219c4318b0b0e6e2bfc3978b1b1bbe1de444283f90732234c7588eab84260da46558c5c91a71de443383990db622141fc8d3116060da44b088d31d55377e6ef82131d6334c45814ddf8952377c3744ea98cc22c4c58785970d0e3aa458186151d4e3ac47578afa9d6302d405981110762050a757c0eb1d5b37cc42b4ea7816a02cc1cc839f1d4d3aae4eb8a410bde211444884e90d5a1d5c3e4876f16453aa63458c7b1d413a9e57d8ea58222050a751c06d14fe044408a80fc98f702dc05a8c7a9d4301c403686510cc2193a74fc34107e1233e4e98e59119e28f274ec06f14fe07dc11846d58042008c36a4c41957e29fc3668c409a7f34fc5294e9b87f221d274cc3b915f53a5e10983709d2b0e8442b4df58ef637d45934e93895216ca3e2c8910f8a3a463e488369d1f0fe41b44e8d8c2a1a9a745c3b7016e02cc6eb4e89876e0e4a6fac7831bea22745974e87919a281462e4e859b323172741c3c310c93a063588e7f9b321b8a73ec06b09e626cc46e4bf3908a2fcc42b4e7b90a22caa73cc2570e5539de12b87269ceb32ec2de4e73964e39c63e688909cdf215452888c914021b8a736c6b10dc539ae28886129cd3380c2548cbc9ccf1b544264e65900220ea731ca671cc3232c50186e29cbf353443b4e5d875a2c0a70cc3b715fd097e6cb8b2b04be0f241df8aff04262c0a12fcb231c3223246cb8b2b146a097c43288ad162e39744558b269cbb1dec3e6880b0afe2c2a12fcb23040e1ac470c88c9141a365c5958e5d15fe084c58186d7016e02d4038806f10b611cc2388423165e1f1412f8733164e37ae3e68e0c84bf365c595885b1c32232451a8a0d164602e405b8099012e097c6f58b2684bf2c7c3c18aff0d621f2c385825f1019397605b80b3050a0a3c11d873f0e6e2c9c60a8b1e97eb2fd45014e43875a390a72dc57f101539662bf88149c2f02dc0598e169b2f365c70c4e57816e02cc12882849cab0e9c2394e53894e1b82728c78310ed393658b8e478c5621c270cce1915fe084c7268e469c9f1de44454e4d874e2c0a723ce1915fe084c5818a63040e2c8c7238b2f0f0621cc1fc8e429c9716642cd8c0a9c93044409d4e479c322bfc1098b03040e108c7214e4581ba3622721c34106f139061a28347004d38fe358878509561b8271ec06d14fe0de41c0834701f938ee06e837c9beb02e405b87790ef637d271cc78310e538de55d8a7b015203840748c0a9c6b02e405b8099012e227441e88390e662002719c3f906f138c6358877b0dc1386670c8b1f040e02dc0598251075e0a12717c42f072d22de52f88b69c5b15fc612c7cd101522e645c84a31849306e60d80929c571f1441b4e1996461ac470c8b270ef628043708e29961612a45874e278ec61d7428e84f29c4b0f0c1474e1f81ce0daa70cc20716461ac405b80b31c322cac70f8399050a08ec710870b1c47282c4698a4f10a138863ed8b229c3f2c8c35882071c322cac05b80b310ae293c4698a0b075e0a1411d8e1d8fb61c2a70dc1010bad386605b80b30e7e385e1db828e9c2b1dec7014e1387de2c1a708c6530c19383e46e806a9c1b10bc4494dfd8ca619546fe4e0b816e02d41cc8e09886e11a2703cdf110e92fde5fb8a529c0b03ac2db4e0389521b82700c4a91b321b826ffc39f10a937f63058b129bf732f437048b3916a22ca6fcc42f07f211ba6fbcbf7139d37ce6f98a589beb20f45934df3998616da6f8cd1d14cd37be4388ded9b2e298a6f5c801107137a6075836a9bcf12a46f2c6e11bc72fdc5014de189521b846efccbb0b6533ee2d08cfa9b8f024c3f488f113d628ba249c84d0926371c2ff88829bbb0a5414c85f10bde05240a684f109da302a6edccab0dc526ce52e89b28977122429784ba9aa716346a94dd9875e375e128828c86cf109c1b34dd58a7214d437c4dd38b42193a6e8c7f304aa1c926e7c3af071d37266e48dcd8c8a1ef44414dc9927e37226e5c1d90c8e1a926e4c883110a191c1b34dc7987a143a6c2c4d11b09371629f807f0c8e1f126e1c53b096937062d184cf0e46175c3f987f1022e029a6dfc5d9177936f62ec8b909b771fcc41d4db9816a02e458b85d90d51) (ReplayFast.packedGroup 6 0x11ca502ce291cea1b9224ac49312c62cac77485a10e3a175c50085dd15f636e4587809500da29fc04c80710c2a1ab44248f431e723c8c07e86c7092a2c6c5028da69e87124c77485a10e3a175c607ca7f157e04546074f238b42175c42486ad0bba2bec587809500da29fc04c80711e72144407e8da71e862c6c502ce2904be1b945028a3b13a216f40758b03075a10641bd471d96163ba46dc863d162e2afc04c84bf1e461ab424884d30e3a1b2c3618b2716462c6c2bf8e290ef6137469386e09e473ba42d084931d722132500c9631656320c249896316563ba42d085d1022a36e42e78eb9109a21fc44e8b27140210bc791490d94aa243275ccf471e963232500c09500da29fc55f809900e221245008eb907de059a7a5c48f0c253bd64558d389d733ae44264db992c62cac2498ef50ce222b46dc4efb908616da77ac06d00e2194275ccc0f092239aa529c6af14a535fe3c68d4b1d9e21c24d5ca551355258e6bf88511d720e6459780b7016a01b4038861514a22994531887507f219444b184729d733ae4036807112c61942500c09700de29fc55f8a0092c7258c7904eb9965e258c59380b9016e02d430a88551d5329445328a6310e221d43bc83f910721f2477a4d9782f219fa60fc6c50df11c7677485a10926025c0378a7f157e026403884cf0e3a213460f89ad0c2614443d187eb1d521dc26bfcee912c62c9c2d084931afe175c6cb84cf191a213438ec7130e3a3ae26cbcee90b42124c55f809909a612446cb4d7f92c62c9c08a811115f63d2c25f8d7f114a2c7c58786151e5a3bb442a8a5714762844384883f0d5e3bec58d4d7f9dd2168462084cf1afd3d2e0888ee90c7a213c2d084931e9317842e74e1b897e386a7a1ca7f157e009c6468c389e73008c0698e6a9bf337e44494f23912630ee3e887cd163e1b2c5914a018406303c15a49ad812a01b47a249639dd216842498abf013226b44288a5114ae299451d8a01142230ec4b184d30b42365e24786131e8e21324b1c4931dd216845878f39135a2c7c4288a5114ca280452b8a3b142230ec50c8963012a175c0888afb1b2e2c8c35b87cb109a0cd41a48341160e369c58184e9073e03ac3b18ca507a20daa6cbc5a1012a29fc55f8f429aff32344264c3b94fe2afc6bf85d7022a303c6cb8c3a9aff1ab458f84bf1e4526b677485a10926026403889ad0222175c2678c8d1afe213430986cb0a21323653f8abf191935fe08885a11e8e35fc1d883929e8f025403683491e8b0d340b349ad9dd226b44278f390c7a17827a1c84d1e8316842eb811506920d2c6d3850d004d3cf604b8099109a0e2c3fe872a9e732c3c4d68ee90b4201b40388615165e194434c85db16162bec79e8b1f1e722c0c79f8f2716353cfe3618f1c9e730e7c42c8a5114ca298c76f8b230d963ce279ecee90b4218544288ef114a22c8c5328a011d4e2c6c3628f3990a229445328a63016e02d478e8b031da62c1c43a83f9086e11ba753c6af0f1a380a4d6cee90b42124c53f8abf0c2a26b459785d1022a3a9c58183411e713cee3c688709e7321445288a6514c63b7c7978b229d4f16842e88115165e29fc55f8ea710a629445328a631dbe3b4c5918b07181e3cde1a4884c9e6b1de43e487709e67013457f4f13895216f2720ca7f157e39044264f05878e11a24e6ca651e2526b677485a10926174430a84931dd2168431e8b17161e214452b8a3b142226b45288a65139a29fc55f8111022a173c57d84bf1e0a3ccc58f84cf1616009c2bf834b09ba30e42548b1a9e671f44384883f0b6e3cc642680eb1d693c163568c411e462c7a774c493017202d403680711dd2192c782864e9e5f303c4264f2d817202dc3e487db10721e8c5914f2b816e02d42178ed49e5302e405b87c910723adc3d18e219c422c7a793c78d1bdd3c9605c80b70ef21e0c41b87eb16453c8e3e887089e4322bc5934f1f8f921dba78ec341109933b61fc8cec9e37112c1bc4f19885e0e3a78bc7fd0e493c5639787249e27298c4384f11914a2c9a787c8131e1b28ec51c4f0b8caa39c2784c57f09b93c1e1a1884c9e0b229c3544f0389323c064288d770b653bfe04c8071004a07d428787749dfb1ce441e4eeb8caa2242774cb13092601b40388ee90ce21a646dc85db161e3bac3274cb58d8608b439886fc93a7274c65a836a9df73bb43d988851d5e3be62118b029dd72cac57d8eed0b2e18547578eea9def10bc65248cb91961bfa77ac893085e11ba779c77b1cd931be05b80b5077e31ba6cbcb230ef6365c73648ed91da024a651cca310a13bc66f68ede9ddf1cb437c4eed873e3bae63d8b029dd301b4038864a9dc33b843434ee7874e11a2772c7db11213b8e4f986849dc334fc42c49f793f227da76fc77d10e130ee61d8b1a9dbb1dec3714c47988e1d7276dcce710f13b662ca884c9daf1de437d4ed5876611c2769c3ff10e93b46429878d17ed3b3e6308a60946729bc5194ecd8ffe1dba765cbf710a53b261ff8e069d8f02dc05a8895085e11c2762c437160d3b0e67289f09d8302d405981111d7f0ee40a14ebd8f961adc3844eb186920fba750c1290202174a465c22d0e8d22d61098c5a89273a84587865300e201b42498b170c9617ec2fe8eb1164e232c45a4ebb8bba2bea465c7a3017202dc4658d0f9b3a20e2529c2130dc9))) (q (q (ReplayFast.packedGroup 6 0x27e44ee452b947614aa168ca3b05a107c651d81f0908b292c422493194922112497ca45108924b652088449257291c42246c193f61b02490c9fd0d8115664e085588a5726fc29544859326121248fc99109090b464ab82d083e324c40f8491d925a07c247bc92f03e123d649581f0830724840c148f1923e060a477c91d0305032647b80c891cf23d4064409391e2024a471c8ef012501ae473806a91c3238403548c591c601aa009c8c50025230e4618012917f22fc00948bb9176004a627c6d3189d3fee3588c5892c71e344b14cdf8d5e337a6e0c01f1b813fe642a8bc49a4702d46914f398b523ce27fbc39f1d5d36d64528db49ec31abc7b04fdd8d8a3f7277fc1f91dfd1c4635b87109ed7012c7b54ff58e7a33da7b8c34b1ee13d7e1d88f5e9ba31b3c6e84dcb914e372a18fc0af063d312e3658c4a864302bc19041cb815a072a0e6c0ad039903c601680f081e700b4079431d815e0c7210dc02f0435085e0178216843300bc10c4107807e041a122c0410489091e0208246898b010c26244c980861322263c043098d12be01884ae895b00c425644b1806212c22c0c0b10b01092e367824a80a300ac028404f8056013a2c2c0b10b09160e058858280a700ac02940ef805a03ba7d0c2d51f413fce4508fa69f1f0efc6bc4f5b87763e3a637c8a118dd3b0605c8f5a9d1717747604c8d8e5a32326b8c04b1ae1370e01c8dc298af1cdc74544d38096134a25cc0390971015e02280568b1f02e42c745938172164a2c8c0b90b2103f601a80fc81ff00d407f4333816e0cca02ac04500a90af615e8c5683bb02d40ee4c438096310a25ac039096908e601b823884b7012412d44b7807212da25ec039097908de01b8236846700dc1194235806e08d2118c03704613e2605a8f889f4700d47d14f3d8a5e3cf225dc03909753fc639e88689fdf0d247ba4fed8f9a224a7f5c50b0c153fa63438b8c98db13443954a4394ca290c6364fe78f4622127f2c1d508e53f8e2b6855f1075158641a85611079284621b8a109fc3142c36587f50edd287651d8a1c94c7298c42a4fdf84560a3a7e3c7670df5259652a89649433299450c48eb830a11b246fcfcb0fc2024c4758a5f11be3f1c3c5878900d53f763d5876f0a5e1be2531ca6314a13f6e0dd83f09fb316343534fd781be049a691c8851a46221a7eac7a50f4e01fa7e9cc0311093f4615483ee91d323a40494fcf85b20ad27e6c4e509ce11dc2584fcb8c623f2620388749f8f21cc4388407080a18bc0354fc58cb222527e1c0e7080e0daa7e0c17f06d5239603589eb11c93efe41f86e09f7b363c51b4fbb8ef21bfa7dcc77d10e53ede30d8b9e8d3f1a7c41e4fb5906a14e441d4a39947228ec4fa4fb38bb2219a7d8c4bf0b9d3dfe7bf880a9f5f33bc2e74fad83b211ba7d5c6af174522de45b80129f530c7460bc06b182e256a675cceb07dd26665268998932f297c4cb4fa7882622127d2c77b174d3e8e066818701fd3e860fa82369f3f07f40fd83ee9f3b212436286c9056a0fba7cdc4bf0e453e6630d88709f2f0fe4531ca6514c621ca7cac6551dc9301e2c18c0701253e4e15883ee9f230fe410383689f1f08b46bc4f8d8e160c5411d82849f1716844264f89835e06140ee4f879c461c327b9c73f10c92fbe39e886494670fe44394a1195ae2c3c54b83af196604441a4838f047609445d28a11175609341248bef022e029c08a8027171a132c7c385d917423e2443288ab11422ea45d687d10afe28cc5d1805f174e1adc7b28a0b0e1528ce3e88f731a06202c505ca3314153e2642d827708e211ac0c781dc9f0f173c32988690e7e3e1669d8ba89e5f132c2e74a1190a2295c51d8a11075e0d241c7823b04a22e9456b8a9704922fbc797870b0d5e1adc5d1805f174d3e0e28484969e5f2b5c1d78349071e32cc08a8a9704922fbc1288ba50fb63cba7c0c80d1eff21cc7becce514693dee1fb83ef031230727bcc40d08d1359e3bc88148f6f1edc6b34f77863a024c4748958933b29744ce4f7584a20e3a7b9cad7152e1dec797cf2f174d3dc612b83969edf01ec03c87c09edb182c1728189187a01fa6cbca6713e618c46cb88749cef1b3c73b4f6b8886310a7b4c6450c8e01fa7b3c45d08960e3a7b2c57f0f963d8e3be880a9ec3214c650870c9ebf10fc086839098a331447aec0390df93d6e29c858e9bc31abc6f04f598e7e3a0a7abca4310893d562548b8e9ea7088437d4d438092350a7a8c5971d253d3e39c87009e9b16843064c59895231643708c29148d3d2e29b88389e8f06f42eb4f438d5e1ac45e948e994ba23a27a0ccab06d13cf6244851099bf1c2466f86e0945329745144f23866e0da2763c5b319761b9273acb231cc71e0c4384db98ef221c26d3c3b31d8d35961a48396991b02e405b87eb1ac9308e3c68c22939f29544e74c23895228166fb85b29407202c4e6c9cd1469280665d86e092c7398c438471d94aa280a24acee90926025453f8abf0b42258c5958db90e3a175c24a884d07163d045008b1f0e4e1ccc79e4a019dd236e45878963165628042ee8afb0b4212544268abf09261c7404a8341160603ac53f8f411646185435b8c231636097c5024c2394fe02542498ee91b72258c59585a1092a213438e85d7191a0d246d38489070a0d2c1a080b7016a01bc611888110f6) (ReplayFast.packedGroup 6 0x23b45ab86b511754396873886707964392873c5dd21cb16dc871c0eb166143867728b591ce22d7486fc7331911437617688e8a1b7432c4c990d98b3e22ea867c4e9219d435e3ce806b144d435623b84c8923b0a6448e508184261ac41ce885314a2349469586e321023c8a869cb1d15ca306a868c32f1071433e30a85f2a19b04442e841f194a207c452b50cb8d7a43262ce8992a18f072c34241f198620cdc35b89930b3e1674862870b0fbe23b445d8299041207c2862c241047e2fea861cee5177d430630c90bf8af219ea85ec49921771bf437c90b985c608c285bc7b3106542d66ea858ea16715a40da866ea1630ec4857c111072142b61fd820f06d142ae139827103c2091a854cbbb178e2f8c6a28bd8a14f2f6c2bf8b96a14b1b0c5d487b3106a1c9437d832f04ae08c2851cb710f92427a850cba71ce22ea284fc6c50f521dbc4418885187a42760cb864aa13734ec5d9509981d6185c2db50979a762e6284acbe31a762f62849c7390df542468458bbea11f1cbc5ca508d879621aa845c72f19114226361872f0e45421e4c98d94a10b1b0c37c50838632204a840c89511221f843c2878707fa41fe219907d8862306a83dc849072141e61ce8854a0ef09bc13982ed182e0c7a83ac8911ce21f6c5db83b3176641ce3998864a0e3224473887db16e61ccc5b7506f829a302a836c315038a11c2835c57f09c941a605880ad0d05419e601906586ce2212831cb13003e006c00e89d8a0c32a6456c8b1116a62ee4109839d10aa414452844c7895e004c4cd44818902151c2db85b301ca135428f84c6a0bf0cdc4c9505d8796219a0b7c19d018a05bc0a7505b9106221c2138c02898f12bc4ca899d11661aec26350598696096a82bcc3d092e14f429d8882a0ab072c829c8c5125126e60e584f5137224a2828c337196234ac4c9836d1e461acc35a80ed01ca0fec4598e0f209f18a4826c4ab0b6540f6359903ca0972b0457c8b3d208e2cea824c9230395411e2cb86170cf619fc69988e31252072c0b781770be216dc822c9cf13b540ee44a904513e627c44b2899120763c8a822c895086210cc19b867b0cfe34cc0e28bf908da26d41fc83671e4614544b0898f125a17bc35986b109e9410e68a8bf8a0832b145428afd112a10cc2188851207f185c5288a59196226444c989f70b6e17c42f786b30d6a19ec05f854517f540f635a8bfa9a6f19fc69b8629183540ee1e985f0a0730a8c3b95037978a186c5dc5035a03612442e9503385623dea818cab1178a2bc45948be1168e19fc33d81c9038e40be2be8577183540b66738e38a0570e840268272a0530c2c1878204a04f0954395502585623f543b850239faa1dba810c0a50aca407e3bb8a77056540762b48565092d406e02580470ba540665a28b411eca2cda70ec6b71c39405e5e0861b176940563e5875aa02706ec0b350119e861e0c370500f947627e4806c6b10dc13d5e7ab8bdb0f062f32805c0a10cdd3d7601b8f5ca01315fc02684e4a00f00dc01a837ca00b1b4c1a2884ca0072074412876ea0031b343914fff86f60e041a282329ffb02cc02b4fa180ae05127abc77d0f1a2f2a75ccab3165601fa6e0cb5f17122dd45778bce94df29bc6e088709b9304541c84dc190e60ffc5b5861b16d1344e19982df15ef0b4c3b84af39da621c43c68b6c95df0ffc3c68ac315d7353c4394ae7808e01241ca4ae380f6059a56fc037006a0e0256dc04b00921caa56bca4115a707ec1c74acf8ee22b2e37f8a7383ea29ca563c6c50ee21bec1008a729587084c6324abf86fa0dec170823294df29bc4384abd8a1a125a53bc76f05b21dda539c2d5046129be5bf861b16f929961088c5a94bf1b346e04a5d914e372252ac84b1d71009e557802694932a5c5244a47956e291a522ca9f148929065598a4094772aac51d4a2d952628b2510ca8b144127f654189fc93f72a9c4fd49f9954627e24f5ca8713d5277654789dc93b32a6c4ec4a4d886e344a053ca7f014d275e53f89d6938329f44e040458066011201dca7500752636014898c949700dc7d040578066015a02ac03300a901460558050809f02ac02740538156014a028c03d00a1013e01e804e80a700f402940a794ee029a00fc01f014d007600e80a68037006c053402795de009a524cad7004d291e57b8026948b2b7c0134a4195e6009a51dcaeb004d28b6569802694432b2c01349fd9586009a4fdcae7004d27e6571802693d72b1c01349dd959e009a4eccadb004d275e55f802693832af4013409d813a009a04dc09b004d012e0258026809301240134045808a009a01dc03b004d26365398026813f027c0134047808e009a035c98d00d5004e4c68012812727ac04948c393d6230a4ddc9eb1375236e4f588da91c728b447148c5945a231245fca2d117d26e651689b89177293445d4971949a25c249bca4d126d2416526890491fb293447e48d9949a2362360ca5f0d8126fe52f8a20936b297c4da494f94be253a49aca5f126923ee52f88fa930b29744c2494d94ba2532497ca55125d23de52a88f6932729947ab448594ca121248eca651239264653289d892f329944bc492d94de24b22acca6f0ab1247e537891e91eb29bc47a498f94de275a0c1c98f030503264c780c892ff263c4bf4913931e244a478c9f911e1239e4fc88e692af)) (q (ReplayFast.packedGroup 6 0x40fe30b85970caa214452889910be222540a5843107ae40fa65ccb6716d62da465c8b6d16d62da432a8c8920e2428c4484f918e722d943438b729973185c2cb865516022b2465c85b7139632c44c789f10be217bc6449071112a224433d814b0aa210c41eb8517118e24b44de86b309e932e630b85970caa32e444a83d70be2276c4e785b309522d9265cc6170b2e19545808ac915122254448843308620ecc43385dd16662d9407084a90b66272c4c7892d0bde1acc35a855117f5002e0058bc716aa32e45e2839d18e22e845aa8baf073a165c882910b1d5a2ebc32e865b17422d548868bbd073a165c0728f90a223197432d90cb221d3e4658a8a9d15ba0cdc42a8a511962264c2d986ad093211f48878bc10f5232047c886fea21f1afc45b910917f1442e5d08baf16aa441485b839d162a2a7456e833722160dac1fe907ca2172e845d78b55220a42dc1ce8b15153a2b74076907d8b2e21545288cb1132216cc2f885ef112a22440a585190aa241f2882cb55216e2c5454e8add0c2a187c3118c19221e196c32e91052215443e58a8add112a2244882843308622f043f08bf8a21b0e742cb8b15153a2b7419b821310a629446588d2b132642dc1b686b30d6a03b407288b31c1e441e30f904ca1231fac3914cb980162e845d7859716aa2f1c19b90751972441c5de90e9167a03ac848896112d224b46618d1f0d5a16e42db84990c2a44145e086b7177e1cbc43186fd0df236f43d982e3009a2f0c11881290f9a07cc0fb81011c5e224a848c597066e0dac1fc8c81178244342db89cb125a1adc848510d866e0dac1fe865d0cb6187c58a8a9d15ba0cdc1b6836b041e0fe460c8c8122172fe45e0910988621f8c449510796aa0cdc881896112d224b466186b11782441430a8e0521fd441658b8a9f20b5440e1099075066e0db4880c0eb21ff43a459e507587320e6c43385dd167932e665c8bbd19122244830c72f0e7241065df87d1178532e658b8bc716aa2a7c19b90411782416c30a82130766219c2ee8dbd167a12a40758cb90b6541067728bbf191239c43998bc2995b084c8284b13890e175a005d04116260e7400586550cb2195c5cf8a9915b22c445dd9061176221545288a59196234ac4fb907517f223b44748923195a42dc87d8e050b6616dc0768c190a3e431a87dc62d0c52306285bc39d215b0cdc8564cad973e2c4456c8a99073a0cdc2cc859b117608241b68f2301da03ac2d683fb039630643428579171d002e820839d195a21545288a5913ee2244005906117622eec3e4909f176a39c43ed8bb7216e2eca830c39d10aa29446958d25109e0cdc109906121ef0db4840c83f0b5e1b92005c895086210cc8348891132232c419b85970c2e43cc82389930bde16cc2db867f0016022c3ab851901da26e2656d041073a2e7c5d6885314a234946958991112a22448408cad1745433e30c8c18a14b1dbc8678888a1031f2484f8ba7214239c43ed8ba50e5a4292656cad5161a2a5454b8b0f073a084c791908107f20f4c5d3905b110a18543bc85f1107e1b8a589cb13175a2eec5f28655112a43cc8748b4896270cdc58986550cb2195c5cf8a9915b22c445dc8cad176241d45fc88ed11d2265c48290e916760e6c07590f721f64384702820f13a227546c6896b06d60ff47078b8f21fb0134252857909cd43ee075839b066e19d431686291c1e0fec107837112c225a44968cc31a3e16e46d690f988fa12ba87bc6590caa16642cd8ad9153222dc1048337073603ac1b689691a3e2e3c0268107025141d621888930f921f8c84f8bb4a07708241078e4a995b195419b8213195a40ec87090f4a07732b432a867521ea084c5888ad915320e6c0759051121640ea656c655066e32b483a90f5a1d22cea83ac213073603ac1b6896919863d542de4cad907e084c33a85ad0b5641d459d85dd10ce0e646564cab99560db283ac21307360db44b48d1f207736b45c74b13866e22443e4903b173e2a6c5898bb9076641d44338bb50bba427c82d8b3b171e2ec430a839b01d6084c254836d21e332dc2de503b91221f2444a843108660cdc81d8bab15e22ca42cb861721e6411c5cd89f313e2273c49789910b6617bc2548757179e427c5ee504b8ba6174426784cb0cde028412d503b91221f2444a843108660cdc81d85970c2e43c48798c830bba2cfc825909f13e627c45a1892f13221d5c2f750f38c2e165c19b839b01d638144e589d5131e25ac2f883d306d543c61098c830bba43848258b3713e612a44e785b2a1c30e6c83bc0eb1972381281dc8910f922c3c54b8a95161a2b5464483b310ce177459c8b8d073601348708ba720b6185481d909f174540ee44a842f1122084c81d883f20ee27cc33f81c508e211b418a83f904e6357c791507784261c744a286e50dc609cc253880720ed43863a587db21c24282877c72f1b6d43b62cc859b116543ae31490bea1d3177482e50e78d0e2d12749c5970c2e3a4a7f4cfe9175141de4b289451e460ff41fd9076a1c31ccc5d25041866e2d845a88b530caa43845af88910f9241045ab909f16b63b947388b5916ba42de361872d1b0a42d485b50418caa165c82050e5822204fa870cb530caa2d4430b8597158a2a1457e833721c22d6c87289cb131e24b42f885ef112a22440a6814b090610c43e48551213e) (q (ReplayFast.packedGroup 6 0x43ec1fc8bf911121f8c3ec8bdd0f462f828c1c3370bc600bc1098209041e45dc42a8a5114b232c469589f720ca45fc8c0916b22f6223c21984311a6e41c40e580eb22d234cc6b187e10cf618a481d88e51243264c2dc847d124145a642a8a51196245a28c0ca75157636cc570517b90aa225432b865911262944695906512f232c4104802f066e45ec4bc8cb1041e0824109802f066e18a487d903b11ca2fe44c987e30fce0bdc490847d07b60d942dc517f94fa02a46d98b18a2f7455c8bd85990b6645f623e8992a2f722fc45d891b11da05448ba517795662cac6d98bcea0a30cdc57e8aff150a2a1c5628b5f1b662d5c42a8a511a4a34ac8bb836d20a245e641f85af0dce1de46d7517795fe2a1c6d98b57158a2a1457e9139041a44d48b5517585ee0f8a8a2c20d10aa2944695906512f20cdc8ab917306ca45128b9c85514a232c475685bd21da12ac7075171911218341fc814707b945be4748bf91c1e43ec25585bca2d721545288d2b20ca32c444888930cb2195c218916991d223b45fc8e0f21f6127c8ab88baa2bb34ac6928337042643dc82851578b360394756449f8b32127c2d9514587ba345c1ed513d89321bfa84fc3f9110d41c6491892511d243ec6edcd330cf5369e19b83cf213e376c1cd914f20e2369c3299161229245148b48db51b5e300c89e915d22a23db44ff86b10b2a24b26d3cda7066e427c838839b22d6455a8b6c0e50b7145ae8a791491b6a300c8a887cd21d22d128abc885110610948ab51698736084c8a25071a29e0e6c1cc90711122194c8b09145042645744ff8893085e452460191510d6224b42ca8f6d22cf220461082df08d545867458afaa28b4514641515f8afe2e4a8aec779229e1ba437184a90d622a4c6018b96a2a343a45a15071910a220c212849522ad376e84f83cf20e245848b48653111e457c6ed84951e522c9c2d08c3b0c1a26b44264ddb866e0f3c6ed888707f23c8c4b0897722cd376e8a887790c2a45748748ddb1505457630a91510ef2453c6da913d1bb703ac870836d107e376a89ecc210c821f248ae87cd0c823084601913d1685457e19b88851106109424a8c2122962a8c644872f0e72457a8b4d09f22d245446d3909f22d21de48b5888707f23c8c4b38c2922da416c8b18a92a2db1b8c37486b109522e5a8b5d09f22d2225421783b31912454c4335169866e221444183f9084a185424a8f231842259c4b480370072251c4fb8895085e0ecc33f81c508e20c54135823b071e212437f914b1545459e1ee81471e9945963658770a2c712a43745161840e084c8a888851106109424a8c2100722a8c3808f4f0e5e457e55787d1154d457603a913d168945468ac915116363ca43d48b2722b71f34591515995461ea43d98aab0f9a2aba8a8d14f1b6636d4601914d979a1f345e55071a13e0cdc4488653229a224c2178f2b20e20ecc6448867228a03ac1b689671e1a45443bc9153228e005400b801915461ce48ad5151910a220c8a88425006e3082838c33722961de48ac896718523c3445a9071002a005c00c8aa719121ccc8adcaaf1cb628b2838d14b228e220461082df20e1456619b8f2306da0fe40758887076611ac16f9157a29230828a5c8851106452c212861512d230846618015002e00641d988670bba2a0c51680eb1e25453644886590ca6427c19b8207005e084c1078893085e3cac1d98c8910ce45448a9888707f24514075836b12ce25a47868d1f228e005400b8019229a07248aacdad145945168a28db30bba2a0a8a9d14f110211b423582df10520ccc05085dd03b9454664483b3110a220c8a5842512ce3084618803915461bfc39788490d8a2a9c1c78aab047638728a7c6431b6145363bc8a7514fa2a8c3d99143155d452e442888307f2109424a836b184203ac8a4d0e91505451e2d08f6ca28b43a459f5143901a202c18c902ea283166435e892ea27f3c344e8509fa26a427a89ec5a10bba17442e7810f0216059c3098563091e144480d8c0322771b4c1538770a13f2bfc543913b0ca616847b68c210c820d9c44282df213d44ee4489135950e2bfc6da8b5d0f9a44d289cca8715fe08546d98b56a26f1a1c5a7513599722d6a832c33707fa03b41b5503f8016419481f8baca267007c00d804882e30dac0b883dca2630134138512f823a09c2887d12d0d7a443a896c75d0a3a1d8a85cc6fd0df207cc85c512b9a2a253c14e83e1017e0542891c6c30f42448a894c6c50f5a1bfa893c04d09cd449636191238e5a1bea890c4cf0e5540fe81f8baaa23f1e3c2be880aa23b1ac43c2875ca237072c340503f96a20e7454b8b0f207e194c2d088531eda29446108d25084a36cc4428ba30ef21ec41099066a2331ea43d98e731645445e1098c711e4544567388be0a227084c3745065801641945d6510b9122322439c872f220b2f8c3e88bd89a2f0bdc68b50a387320e6c43385dd167141965878a97207e194c2d08f6d1842190c320906505ca300c6a882df174e2ea43e6909f912610bc838c3b308d5419654b8b0f20c93db644388831eda1832833ce6d174d40fe54b8b0f1b6a2ea47388ba71973416c320864320cd002e0058b6716d62a245648b0116ee2da465c8b75207e2db44288b6716d62da430b85970caa29444c885f10bde225444883d70f92264c84f875716e1) (ReplayFast.packedGroup 6 0x1f445b751af96e21f345b951ad96062a2c6da8cb916e63fb45b851ab8c2a427a8d4c5610b1d469e44388850f7e30828a9cb03151610bc1d98c891b6a32e44338b7316e21f344488a8b160636bc3299153228d46668cc8b6aa34323a45fc90fb23263ab42d984ab0946383c07188b6a33346848cc8b76a34b12a4271519991262c0c54591990fc632e45b8519990a2225432c9198a3471abc62e51a196ee10cc2188851233329446928a192331467e4748bf921f646748c98eaca33b03a4070919b9c1e127c45b519996062a2c6d98b6d16022b242f18daf1b6a32e43bc8b7316e21ac43e68e311c7e1d6c73884a30a9e13cc4da8bf8a32f0b0c1f048b9a2ba24b4372833d1171457635a86b3116d32b62cd810684d3002c1348bc7174232b45aa510b8d861b14881cbbf0fb62f0281fc8c713da197a787c5250b7132b658b8a9f1b662ef41098cad1b5e32e43bc8bc10d621b8c504896b220532b658b8a9f1b662ef41098337178a0e7488b83f910a6294452b8d2b128e0db40758b3d195a224c58b8a9f1b6a32e469bcbc30f9a2f02656c42f076211ac18a826b047604441ca4269801640fc6568b6104d22d2469b8be501d60e6c55a8b2d15ea0cdc787836b12c225a44bb8cc322ba084c104820f17a2442c32c8657232a2fe421883db05ee224a8cad0fb1c0a464e2cc859b116d457607583370736178c69b8be51e1e0dac4b48d1f12c225dc4b38947165a2bd48ae83dd07b6225444981a705ee195c5fc8d15231646366d68b9ca317069c0e4867502a2166c870516b818a041a8aec42f07660e6c5ce804d1b5a41b4139467992d2347c66189671b1a30a4075804d095246246d6867909cd3c3e07583f922ba084c5e88f0f04262f448b5820711261f248c08bd90fa21f6c5f188f317bd460e36286faa3031b0c84484cf18a145ae39c872f17c632945ec4f0f885e0ecc644846b08da1ce43978315038a2e745f18bd91b5a15fc3e88f0f121d45761cd80eb066e0db44b48d1f12ce251c1fc839b07662e740268dad04e6071418a84729a6f03ac1cd8ab5165a2bd419b85e3079e37fc5288a591a5645744fb9065215a0dac1b68bd107f208248bd916b085e10cc21887c9111e45a469b8d630fc21f5c0e28bd917be2f8c23786c3065e0ca43d0872d0ee2453e392913983f60aca134cb6104d20e7489c426996c2178c1349139a1d22f92887c6531b4f16842ee90cc84d321545288d2b02322ad45968af520a23c8c55a8b2d10aa294469590ad15ea04648289185086210cc52c89f720ca41c432b8bf921f623a470788d522d20ec42178a57128e32c419b83f91b4e264c23581ed062a09a42d984a500a1414642a8a511a5642b48328a5913ee08248bd916b086610c444790709b4f20fc42a8a511a5642b48328a5913ee293c08c8ab5165a2bd419b9185085e10cc21883d120e2195c1d8811122d20e5411d88f4995b40fc656800a99fb0db43588cfc995b369c656905115fe2a1c5af8db3221e225489acb57073e2cc432985a10222175c25f8b4f095221445288a571a4a32c46c684dd0ce616cc2de883f06c63172887c43108662bfc5438db316ae2b145428afd066e453c89a8db51b5e2d743bc8c0316b621443588a5114ae296c4c98d2514323c3471886e3189a202c44885ab0b5e0d8489c83d90cee060c8175051995a0e646d3839d20a2443a8bbc5a122ce095c2eb866b2265443e8878892a2cf095c2689132a0a310bc8288891221f2cac559914f1b6a36bc5f08c030f9a2f72828cb2b1566194c2d08f6d22ce36ba656cda7066e178c8289183195a21545288a5714b234ac50c894713ee321483290ad1e460db41fc80e501d645dc8bf9181230a10cc21883d120e2195c44788e917f2248c70790fb0396443c3428579172632045558db3092a221a838d071039634da8c2c33710aa2944695836d01d603948569065190a29644fb8a57128e25e444988950cb2195c8bc916911d22fe446a892312b2383c68a90fb0396054434283e30af215f40f48051063e09a28bbc3371a56321475c915d007a01041374eb9815602bc1394cad995a10bc219843116562acc8c1918511223ae43eb8db517c13ae68c19185112245dc5948af10bc623a475c896712c225a461489471986347c4fb897716522bc45fc8d15012628bc4a088e9124623b45588337231a462c03283fb231e16642cd81511176464614983e0a31f24b435886b50d5e091c3f4831b04d5462e47489c311aa2fe487d916f2316462433d806700a2160c4048272a31b2cac55980ed01d6072c33f86150b5a24b482d86b117b946165948af10ca6195c4748eb912ce25a46148cc32309462e07588ed120a2fe487d916f21c207242cd8107024d46162d0917716562acc5cd8f6d0c2a462275ccb2916562acc558833720ca42b4791836d1c1e0fe40758515168e0ec4236846b03aa3ae416f8dae995b460c44a88930ca6195c32c85a1230a45dc6568967185225a46618b9b231312a42d9883f18b932b62d0917716522bc4558833720ca42b41b680eb168e32b44a189a90222175c25f8b9b095213742bc8c1917f245e617882fb04d532b68bb8b2915e22cac5598ab11a4a45e4656518596522bc455883370c2a18b4314860d028e46144b0897707ba0f8c1fd918785ee306a8c2c61516522bc455890ad1e46))))) (q (q (q (ReplayFast.packedGroup 6 0xcdc1b585e312fa29ac4fb8ad511b218c40bb91f90cfd23664be8a6b13ee29844bb8965215a0cdc64284310866236469ac6571bb634cc31790550d0523661ff89651e46082419b836b215a32144a288e3012623b45fc88ff125225044af88d9183244ac07881cb0c5e030c342892f205e15e435b831f00a247b24bec3ff12ca3c8c104833706d642b4642843108663b4c7e588730c5e47747078c19118a253449288ff039603c400380c311d224bc32b91e507c225f44fb8d34a3cb1d5414e47058bc625ec53391e512ce25844b489471a3e47ec56a80031da618bc1ff88731f96178c44b8704800700b4015800302511c1644883ff10e61de421884330bc6237c8ff87048b1f14142c751ffa3fe2e9a382c4310866238c5fc891b0e0947fe3e485431ac61f5c5d28ba90d961ccc8fec8330ede3f5e296858e912f10c421983370cae19d44718bf9112e246c4838c1905860f840a8916b1fad1c16769862f07fe21cc7e5843108660cdc60c88df041e0b0c3cc82c907c20544063800d001e24b4360870504d547ee8748b38a3f3194c8fbcda7167147965338337190a2b548f251d990aa2ca28e9d1d323b2299a8fac111028147ce3f0829ca3e30ec48cd51ef8fb60c7c8f6c24704e1474e58691d323b3346c8ec51e789ce2c228e9c33723a6479c016802b000632148f5c9691a3e04a28f3d1d312f63b4c31783ff10e63f2c21884330bc60cdc8f3803f001200f4578885514a229646958d1f215a477409588e507c219d44aa88910ea20a728f4c04d1735479e2f191db23cb25ec769862f1f9610c4219833707fe3c8c85691dd0412306447283e117f2255432b829d11be224283ac431086641d28f1cf23215a47861048c0aa0eb21545288d2b215a30645fc865720e9474e54a8ad523a5477e123826aa3bb0cdc856836b118a02fc8ebc91b02a1474e21984311f963b4c31791d723a641d28edc96b14b6476642a8baaa0eb27cc492907517f1475e21884330cae2fe48e9cbab1832470663890b6a0eb34cc0e58682a0a7067c33f4ed78016414c8e08b5522163b5c83a8895066e0ffc0d383dd12f644064b2910106d53b5e8858b5523a63b5c1cc88930fb21f9c5e19073177d3b5e449833707fe1f643f187e705ee2f0c5e08bbf07b61b2c399897b12fe25945368f23158621cc1038ed71779474e8858b55162a2a7456e85e320ea474a3acc33714ce29844b2892f12ee0f741ed81ef0eb20a74032820f02a24756072836ea3a734648e6c33707fe238c474891b239a3b4c43986330c6a383c4d1d0ad0586268c4b051cd866e299c530896512ee473c1ee510b96aa0cdc1ff8bc5073a445c5de8ff914a233944bc887307b6224c3bc875105221f2488587711781470619b83ff0c563b4c530897707ba0f6c449889505ee44d43158ed314c2225432b865911260ffc19b897707b60bdc1ee8a6b13ee299c4b289cf0bc633d48dc91c115fa2b144718bf912360544076836f0b6e078c8c951c1939e46e444a86570cb2194c44982f712ca178c19b91c10736369c57c8ac123994746076836ea39b238c5fc891b239947064e791b9112a1964329889305ee259419b8f2320ca42b41b5820901d6369c8e051358cae19643158ed314ce346c4b289cf0bc60cdc1ff906d15fa2b145af88e917f221544998d152372054489a806501da1b5c1b781e3043141b62f1906ca39f0cdc832836b01ca0542836c62b1da6299c4b289cf066e0ffc67a906d073a2bc45948bf91a2a46e48e6c15101da472e1b785b7239308248c951b98b3603942db506d8c563b4c53389cf19ea29ac4fb8d1b12ca0cdc1ff88551e464194856836b15e22ca410480e522a5414e0058433237241b45aa907520a5471e618892aa3871abc755505396aa0cdc1ff90e9167a03ac1b5896b14da3b4c43986330c6a0ffc19b836b12d2347c58a8a9d20a62ef43cc8c19124a07346d68b90a0a72c5454e8c8917221ce46d68bc3039a1e54829506d886210cc2f183ff0c563b4c5338a6114d6273c486896512ee27dc83691c3238b2b145428afd109e0cdc6ed88e917f223b44b68d15120a0e940758e0506de16f42cd9193020e078c1f0815103922d3c34284db0249470e19b836b01d643a4598506da3860e6c1cc862b1da629ac4fb8a691e1a299c4e7871d085e43a48368b3f0426462459b506d99121ce43978b37168a2d042bf87d1102641b434251c38c563b4c53589f714ce25944e7843108660cdc1ff8c851e464194856836b0412039407590e923832be45609152a37346e45aa8b5f237f18ac6f68ed2a37310c421985e323722b7454e8b15178a0e7442a91bd873a0cdc1ff8a51149e339469589791da621cc85b8f2320ca0dac294820901ca16b470788e1117624b448a894d0d7a05448ddc29d07c146e62188433085e21b41e7862b1da6299c53588d313ee46641cc839d07362bc45948b47233646b633f88910cf607142a5846d08e223a416e8923085a05b40e5519b956610bc329888f0b4204441c883950bae0d2c1a68ae7047612fc267870f17ad46663158ed314d627dc5338d1b12ca273c2188433066e0ffc7919065215a32141b5820901ca21545788b2922a709a46edc6571bb509a6474919b17f1002e005826916ce2ddc8cc8b7522a646b28dbd02f0cf546d63588b70a36746245b251b196e6) (ReplayFast.packedGroup 6 0x2414315888f235a1b9c8d9c40301d207240c1916b024d46b6315919d16da32245b2873916e615fc18d8812a33b08448d946e795922c045fc862b1512306487f86e716da322439c914316e51b9e5fc8c1911d245bc25580e1233a457410586e6a29f43a4599512f876610c4219842f0c562c045648a89079e21d443883f90802100c3bc846b21fe30645fc86571122358c3e487e10fae2dbc5b88b730e661b2c3b8832f0652453a87fc7970f262db48f78b728eaf2dac3158b0115922a2442a8a5114ae29646928cb119ca30c44fb887510e2376c1fc840108061de43ab8893112a1f2432c90ff137244bc3f387e30fb22dbc5b88b730d961cb42c7c76f106636142c7512f90aa29644fb8a57128e2944658862b17f223a4049919f18322564517800d00221e4c3c485230a4e0c7c3f486850b7a431489749b996022b245448b6d13722d9287fc85514a232c452b8c3114b227dc3158ce510e2376c43a83f90802100c3ab88950cb2224c3e48d2516022b2454490f505d21f9c3f187d916de2dc45b9877916022b2454483cf16ca26e45b6872d0d861c9412b8771106a0b4c15950f59bb623a469a89230a46431a4dcd18909521e5c1058e4b0b651d5e3bc862b16022b2454483cf085e10cc2188bf91832127c3cb87930f12148c2938b6d16e62dc433d86850b661b1444781c5107e166c8c9846f03be0cbc19482b30ee21fac5b790c50e151c162b587fe89071c141e7800b10da068c2418b5515fa2b145a9861b19c23b4c21784330862299c53589cf13ee2d4432a83990b2e38148d6448383461c141ce839b09061d5c67090f51771120e0d1839b073a120c3abd0ff1789120e0d1839b073a0e64382800b086210cc21783cf10da44047db8ed314ce2984535898f13ee43d432a889109062c3456a91ac890719544e78433066e165c49785ef0be215443ab8483029216cc33f867b0a3e26e27dbc62b1f6d44062188433066e2eac5dc903715e22ca42cb86551da6299c5308a6b125e263c4fb85ef0be222442a887570906052446388e3137a24a427a81cb0a2e1a020d1c705066e002c1ff910116aa2bf45428ac516a6186c32a8ce11da610cc2188a6714c225944c78f2306d622445a8859701ca24bc2f781e703454406382800b2422478c90c8ba122022eba90ccbaf178a37c41ff83371da6215490bca5112f20f742f38894a3c72ebc76b8ba122030cdc1ff86211da644045334ed7978a31c45e28df107fe3c8c104833706d642b45e29117175e10c42198b15153a2b741e78a6f1da614a43138c1911ca2fe44aa8a250cb616d476b91e32196342c3cd4ed792f23b5a908c7052422002a824d0691bb619fc47481772091485632a8ddb0cf62fe460c88b70a2e16742f75211866e0ffc9088ce115322b645888b9f0c563b4c530897707b6224c44a8d1905ee19648e64da98c563b4c5338d1b10aa36a444a5211a41e48445cf861b0caa3b4c5338965158622445d18c890e5e1ce4909cba50fa22ea2908c33707fe18ac7698a6714c229ac4b2898f13ee32147919065215a0dac10480e5242219542cb88910bde24bc2a887570906484c55cc4f5137a01ac55c8012a427145c33d521181ca18ac7698a6b13ee299c4e7843108662b645889152a41f46645cf8bab241b186c76441a38aa2120c5fd40c5834603140a8520b809a04aa904c1a9033e04aa903c1a523b93b5e05f80c307c2264c17a91e48e0b3b5c3828ba093470cdc1ff8ed310e614a44d189e102ea05fc1ee836b12ca25ea902c33707fe3b4c43985291abe27840bd817f1f8619f409649e18c6e23144f04d5f841e42b41648d5f04e5480e638836aa14714a431b89e3238201aa382ced700161c148518b50a40300744f55187866e294469589791e460f6c44982cd230d47e600e8a4082e30cdc1ff8170a14747cc85191f882e33f2c5338a6112ca25dc0b851f995aa2c3454a85e3066e47e48ff91fb112947fe7e58d4f1f8547ee32b8659066e0ffc8fd8a6714c225944bb836b07ba0f6c44980df1a2d47ee32b865907fe3b4c439862f134630644728bf9144a224c19b83ff0fc60bdc3ec83db0f3625ec4b28ac293470cdc4d151f999aa47da8f9cb0d152a178c5d5839d10aa0cdc1ff8a5119ca34ac4bc8ed31f960f7444a862f0cb24772382ced70e0a2d4285fc62f217d25f65628a8515fa10c4219833707fe25f442a8a5114b2339469589791a3e3b4c7e588731e460dac31782cd01be225c60c88c51c1e23944488bf91236253451288df0fae05443cd83e1041a0a724becac5150a2bf41ff885514a229646728d2b13ee3b4c7e588731e4618bc1668d348e0b3b5c005897d21461c1269acc191a6a2fe28f7c739191147b63ed8bd692fb002c76b8705073a2eaa46cc20f06dd1c168e98b0d085e178c382890d128a23644be803f007a010409583b3038a11c418a827092fb0ffc19b896506d6037c7e18f23041242b46428945086210cc4be8a6914c229ac50e897713ee13ac44891ed23ba383c1f0894d23e623a28f6c891086210cc19b83ff0c5e376c33f867b01262fe408e902f1282257c8f7912a89d710c4219833707fe195c44788ed17f222ec60c912b09d61e2435e875a92fb0ffc19b89651f862b0c8568c85086210cc76988730c5e383c47288e9144a195c44888df0fae1e6a46cc96507fe)) (q (ReplayFast.packedGroup 6 0x453c08091e90251453e2f085d0a25f0cdc6588d2b237242b41b6820922a53b8e075839b066e37fc5378a5114b232c46958d1f190e0db4104919f007e00f40944061801601845b08aff150e2d7c5988ee3112a224421783b1114a2d743e890c716b13b8e5988ac515fa194c32c86570b4204442eb84bf169e3b8c44990ff114a2d7287fc57f0fb221444748a5711aa363402784e49dc7194c2d081110bae12fc5438aff085e223c1d890c7072a21445ac823b14ae30c43874061801601847718bad175622945d490fd9c322e32771d0fd16523b8c83450fd91222254217857917ca2acc5958b47076222945f087d117ae431e2d0811107220e547b8834d04b22b9c8bb84cf19b541461f08f9185221dc22bcc895086210cc1ce8a6f18c641e45288a591a5627dc64390710cfe19ec57a81cb114a2494576857d1831018619b800b0ca601845d68b0f152e2eac59c839d0b42044442985d714a2295c52c84bf1a5636344fb8ffd171a0ec44528ba90afe1a1426e81c5093204ec06e8fa306da1834309820704263084320848f0ac62e8c894851080c3002c03088930af202c40568b290d0a3b8e69f907880c301847c880b1015a3b8a52ac5a1219915e6329833720a225944d58d1b20f22f945a385a10222175c25f8b9b0af20ff4076906506de099c52a84e48af3414468d9079168e194c2d081111736175c25f8af115622f944e791b91356195c32c85e3066e15e44f888a512f22f843ec857f17f2137468a84a502a230641fd83dca0a31f24329833712f641441fe8c6307b60f745f28b470522051c2d081110c1a184c2eb887b0c82123c2b184d322ca1442828c5e320a22d1c5408ac1030541464f985798cae196432985e30b4204442eb84bf207a2f945788b9b114a2f843ec857f11d215e281ec39d20f2294452b8d2b1b1a321c0c1803d15ea2b44452906b15d9060e1ce9051230901867c8818300c13e464698d1b20f247c45a3418398c6060c5a34c63873a215461a9064830703b41fe842f0ca63ff41d885a10222175c0b689f307220d2c1a680ff0276071434288ef028e184c2478a2d15ce291c2bf88a5155d01864f9818314de2bc45a383b100c129be1ce91c080c327cc21886570cb223a449181cb0d0a01841ce8be5173629562bf88a517c10186034806120ea42b4631919a890740bc8634183830600c40168ab10b7a0e7465b8c86830710c432b865903060ec4560848311d240bc2bcc923218d060e2d0888f085e194c0c1804314ea01045788ac1073a044442a83910bae295c1a5834d15ce30c4267870f15c9060e218842f0cae196432986e711d2306449181cb0d0a40bc2bc818309072d244528b448307168408883910bae29545ce8a931b6a2e62005c00b0906060c5b349b9880221cc16183da91ef1f6484146e7886610c45fc458f9a66155427243d98f3229921ebc43d158d0b4644a8431086621d4438867b1bb610042918c1a83072dac5a5818316d20b445ba8b690b2e2dac32a862b16022b2454483cf112a22442198431243e2db41eb8a6f10ea0b3c87f840307a630642f88bf9131e27bc6ed43d794ce29844c785f10bde05341eb8551207a24ba168cb0115922a2416885970caa18ac1d088551d5a29440748ce520fa100443a42d18caa2254218843316022b2482389f119ca46ca0c1c9b916ea2d2c2c7914f16d618ac5808ac9151244bc5338a6914d629b438e89cf135627dc6ed81831126225490f8659243a2db48ce8bf911d243f44e1806701d207242db85bd0d0a20fc8c984a90416160c3c686e2830718ac6ed8f0d139e0e645808ac9151210bc219843117f2060c9088f910cfe10045b681c5023e08443cc84710b6e0c548c9826585260b420c1cac908662c0421888ed120a2fe448689cf0e3a18ac544888f235a1b9c20180e9039216dc0c1883f1086464c1ec916b024a099c13288f6a25f2dac4dc8b75225e486c44a514f9372453c5ba50f5a21e22524dcc58f16d62d2c1d091e316662dac3158b0115922a2444988950f92194c32c85a10222175c4288a5114b234946588ce513ee21d4438840108061de487a89b90fce1f8c3ec8b6f16e22dcc26886c30e5a47f28f1cded236710c4219862b16022b24544875790ea21c420084031b1e27cc87a458f96d62d2c3ab8b7523c6163c5338a6d0e3a273c48689ab1126225468c86531b4e2ccc5b586590c562c045648b4b243a23b4482921f16da46748d990fca43f322439c872f236143f65b5865916962c045648a89243a2fe460c90fd16c948761d987e70fb22dbc8398b728b1f2dac5a5875716ea478c2c78894958f2c0c00d801f003a28822c7cb6b16961d5c5ba862b10ea100c200887123c6224c5b585a10cae19643bc8b0115922a243e4858f17f230643cb87930f122db45b98b710e721b14563884ca4372dac32b86590c5621c43bc8875080610045808ac9151243fc60c8bf91126163e3e487e70fc61f645b78b7116e61b2c399858ea3c718ac5808ac9169610bc2198431076644bc5338a6914d629b438e89cf121a251478689f7229e376c47688e9127a270c8f1867f112219ec0e2846d08e20fe418a921124362db47c8cf911911486e03482110f324624168858305261f448ef52118c5619fc0e48ac91602376c5fc8a89183242fc5b251e3959210c42198b0111da) (q (ReplayFast.packedGroup 6 0x2ee41ce90791a3641d208ec895086210cc4488337023a2f945dc8af1165222945f08e710fae1b9c2bcc9b50307165c82389f313e2273c49789910b6617bc23e851909e9047683c857914b227dc83440898caa196432b8a9915b22c445a98bbb173e2ee40448a6f20f2318c08e8a5908621b9c4fb88e321f624a445281cb176e40bc34240618016178c0308183112a22442198431112e2d8457e8a85158a2d7c5a888a516ba1f5c5fc8d1521f63e441cf8dff186a28ba7c8c8910fa22d6444a8a8715fe10bc7c88b30945f0fec19b88551e46473c52882bf12f20f8244bc895086210cc4488615112e0e6c5178bad161e2a5c54a8b0d15aa2eac6ff8a6f114a29445d490a11a4a34ac3eb8e1f17f2306428a85290a4a0d9c771911317453b8e3d4888a945f0e6c44a8431086622442f183370c5a18a44908be515622bc459488a517c239c43eb87d117ba2fe4476809317ae345487d893d145e1b2c1fd820f063642b44b38961128e25dc77183e102a200348ef4ee395e22ac43e4829105261dc48c987a9231e2f3a490c0eb07362254218843311220cdc6ff8a6f14a229646588d2b13ee321c1b690690426082477188e50116358c3f0903b1241225e44a84310866224419b8897175a2a545868ad517560e744528ba90fae214c4718a5114b224a469589f7216e40c47e0c3fd1f8140c60e5902f0d05225e44888950c5a225c5f28b47114a2f843e8903117ad225e44a8431086610bc448839d14de41e45288a591a5627dc643906920e229d455d8af5158222941d88aed218e1f4457241838c2a0cdc32986590cae060c57e8a85158a2d7c5a885a10c1618340a38fa321c22cc41cf8dff01d62944695897906d60fec87d86e7112e224a870ca8715fe194c81e489787c60f7416082f721f62fe20c1c6730cae19643298615066e060c1cd8897175a2a545868ad5175629bc83c85a114a2295c3068d251a5625e478681471c3e22945d48d7511260f8c65287c90f9a1f641488ba5174e2fe4365894f18321dc414e85250f5208240f786e5174535d644786e7101614a460c4897873619d4075889701562ca40968d2120f1225e1cd86570cb2194c30a85e3066e02245f28ab115e216843068147112e224c4528be10fb22fe487d83fb1aea42b244bc08915e22ac4314862d073619cc32b888f0dce43ec45283fb215a2f844b3896112d20c6c78689771a3e225c40841838ca618540c18b0f152e438459c5143929e0a7281ec5a1022240f42eb41838ce6194c30a914320f2060c52b80ab15f236342d081110bae45ae25f914589ca2c228a1cab316562d1c870c5a10222182c30685d71f4640f624785631ffa134c08883b10276115c863503196562acc2178f918762431a0c1c6570ca618542f1839d14de41e45288d2b190e43ec0c1811d008640f20c1c42f0dce29d456083b10b42044430583910bae0d2c1a6848f0095022632b86591dc610c4044411d873a41e45288d2b190e060a030c5e3066e002c030811d112a10cc2188f9116c22bf45428ac516be2d441cf8dff01d622945288a5916ba34ac4fb906506d619ec1fd902e9f2322542188433073601945d68a95161a2b545d58dff14de22945288a59175234ac4fb8e1f236d01961cd8895086210cc448833701d6454c7c88be515622bc44528be10fae1b9c68a903107f6083c85690e112c2166c8c9897705260f840328150a0632bc4558839b01d6454c08c903113e6273c4b29195223f08241b64f91873603ac8a98dff1dc629644fb8dda823b178c19b86590cae04745b08afd150a2b145af8b51073e37fc0758a5114ae32c46958f0d0b7a41941b5836d09320fec10388a516ba0e144498ca50f9a45145ac8b5b16ae1b2c477c7a90dfd0e1632b86590862223c37388e9205e30644ac8527063a204208ec6570cb204642f18337073623bc5d68a95161a2b545d58dff14de16845288a5714b234ac4bc8f0d128e27dc4528ba91c3e0e144498ca50f921f343ec8ba5174e2fe481786cb1a2a253c342811d06da081c1098ba30f52213437f876f06960d342448a48823b0e6c19b80df023a05441ee83e306ca0a740f4826e870b2b5458686570cb2194c2178431111e23a41c24e1f866e0ff470f438595aa2c3454a8a97161e40bc70791430d0a204c28a911f0efe071418a836717462e9c23486c5109a0e148a748ef8736195c32c85e3066e03ac8a988ef112602245f28ab115e222945f087d91f22273c4b291b9215a41941b6820904d13e4632985e3073603ac8a9808915622acc5958af112f6168432c865717f246143e483370fa21f345eb8bdd0d9645ac0b683fd18063e441ed516b97ae2f743658af1073603ac8a98bf91a2a27cc4bd8ab10bc60cdc81786850d820db48c5896907c6330c148916f0ee21ea45e746c1929e345419b821304120a748c9919507c6272c0a8892d001e1b02044c0eb0736195c32c83371bfe3b8c52880891a5645ec1b65153816202b40558685025a24344f948ef886203ac1cd86570cb20cdc7718ab115e21b9c47789cf12ca38148e4836c91df195c32c84311dc62bc4476890501d60e6c8a983fd03924194477896922d6347c09351538ca6196432b84311dc62ac457889f301d60e6c897890b22a5461619b82bb07f6083c61090e10c1a464c0a39190a2a71684075839b0232) (ReplayFast.packedGroup 6 0x26ac4e791e31fd2411c03380ed06de099c10482130b1e43e48f486e6a1f3273c4cb9193125e43e42dd458f8b1e16dc8c986e6a08f224419b83ff12ca46fc218843323e647a48238b98a3e742fc69a51e38c62478a340d1d314d627dc8c38a6712ca42b434091f195aa2bb4315868715a1461e586862b230d1a061ff833712ca0dac8f8863101da05dc5d48b8d0afe1a028f8c891066e0ffc4b291bf086210cc8f19048a3d31f5c5cc51e38c5e18ac83f87d71751474e1ff8ed31f96474a8efc43108660ffc19b839b23fe477c5338a6114d625944bb898f13ee46fc632836b215a224410480eb01be2c3456a8ba91ce21f5c373907f2256189490a51df866e0e6c8ff83ff1da6474e439862f0c562a545868ad517521e54685907ea30331949039180a3930c6c3ca880ca37f00b4017836ea33702bc40951998dce41fc76b831b0f2a259c786881089d7037c10484eaa30f02c40568680a2cb0a443e487d9053a25544728b2122ca2c72817c0b1205d46061f08209053944d6834903d0d05443e1ff8ed31f9621cc31787991c1d1b0639788688af30184005857911422d822bcc061001622845d686c11776185c32a88ab17c62cb457a8578a20308ec681506d8afe3fe63e8880a8d83178c7fc86c1221e2d22360c6570cb222ac5f18ab5165a2bd483688930fb21f343e88bf9118e26945ce857f21e626a469589790d8143ce0269100a0db195c32c88ab17c62ad45968af50862223c3738b9d0afe41b27fcc8ab17c62cbc55a8ab7165a2bd444a8891085e0ecc3e88bd9173a3fe48638b488af30cdc44a88911ce210cc21890f30fae15e45fc512f822217740a14ebf8222177475f504797f2238c87d8929208d442e3979180a203449c272849b09911b06075839b066e419485686c106d941c63b7887b0c1541b6838857f01d60e6c4f98a3710260c6c87d8685039244bc60c89a920d93fe62bf804d073622443eb86e71ff241c64b289ab1dae41b625291269ff315fc4f98a370d0e43ec18d8d5f10293b5e1cd8e1f215a306263bc6ad18ed25f60e38c1a91b30cdc1fd88d882e341c4305406180c205c45af8bc512fa0e641cd8bab1dae2ee48808ce09daf2f143158ed314d627dc530897714ce234c4b289cf07fe0cdc76b889511260f741ed8d190cb20bdc8364ed7968e2ca45788ab1178a0cdc2198431233641246ed836f0b6e47243734da98f421be24becbc516be0ffc19b9199175636a43158ed314c225dc1ee83db112625f444a417180c205c456e8a9d162a2d541ce8ed70bc62e847fc910b086610c48de4ed79dae48620b8c06102e20e748df8b5092fb0bdc89a417180c2474c0b8920d16a505c65628a8515fa178c4be88951a32196442a817107fe29446728ed310e618bc8c351d380c23b248cc8ce123e62e7a764c62b1d91473e6738ed2a333483c8cc91d2a3831bfc5398774a36f1a1c5cd51b394e61bea8d6c6292075467e2d4834d1099467639686c30f661bea8cac7792279438630e90e0a3232f743588bcea31f15a4337518b9a3641e28c2c57b0efe202a8bdc34b22eb1b4c426511b920a24a40e68b91221b01346d6812b01be041a87ec34b187143860a485f0a1ab17c428d85f6a19f139486a9126a14312fc83ac04d09c541c60dd8610a08f40bc88d503d8396238c49450318d06148433f4fc1809a163a7d1c2590e553e4608081289b23094c1c74901979224045e54d759016204c164831c9a2f013427290d509cd1866021803d20d62b42044c3371f81018619b800b00c22b745e38a9d162a2a7c58b8b55178a2e841ce8089112a224421788a5178639c442987d70fa22f0452886e71a5642dc8328c190a2a0d9c68b80eb06da084c30c8bbd0c2a3b8a68bcb15153a2d5469590b7073a419460c8bbf162e2a7c56e8b3d0762431c5d7861f20f902265aa839d17420cdc005808901d6318c537907914a2295c6958f0d06d60db41fc8213177a22945e186190c2a2c5454e8add1dc6222c5e087790f9a224c40585490239186683c8a5119620e7458a8a9d15ba3ab42de903b094a2e42044cba116aa2c5454e8add066e002c0448baf0cb619748868bbd18c629bc83c861914a2187c2f3897918321b9c5fc9175112528be21783b1124304446c890cc8c33165c5aa839d162a2a7456e833720f2455c5288cb11a5626444c985b30d5a444424c8bc10f521bfc1038a731e461dd43b884e90f9217d41e9889283070cdc1b583dd07b603940d38d16823b1b9c6ba8521183102262f18b3d0ca62d5458b8a9f162a2b7419b907914a2295c4bc8c31114a2f0c04488931a3232943e487cd0fb22efc5e086cb207e069c1f182910b421ddc3b8903d10f63e8c30640898bc62cf458b8a9f162a2b74217888f076202242a98111218e0e544608bbe811310c4032c433207d018619b800b00c2022444a8891086610c40328b6115fa2b145a98b5f16a2165c30b88a516ba39c43eb86e7136a3fdc0c14065912a10c42198891023a0e6c0328bad152a2c3456a8bab173e37fc4528a6f14a229645d48d2b13ee1f5c70f86e7183240bc30c867a80cb22548798065177218b43148920823b2254448811d175a2a545868ad517562e7c1ce88a517521f5c42986e714a234ac85b8a2f0c3a433a517d0fd1755225e1fe836a823b225408e86170c5a18a454c8ad91622)))) (q (q (ReplayFast.packedGroup 6 0x4666699855309c9461e447907f0af6202c2939126920f43d452c8d1f14a22e745f18be5165a2bd47fe8671112a224421984310fae238c483892922a646065a48ea583b60ec42ed8ea4a2a734ac1ce8e1f2287073488650f5a0f22f92825c2130f1e0db437180df22b9307e00582fb11560bec7d8806116022b245448b6b1696002c5b9904b0caa196432b8b6916ca15fc60f8d0111d2231c89b89a514ce26ac44987d11a2e43d45994c1f8afe19545b485a10cae19643298b0115922a24218888f11d2369c599804d226e299c53489ab1e1a449c272880b093212fc3bc878d0efa173c5b68b7110b6307a89bc757225e383c89ac62f0f2621c2897c6312237100c43a4d9186963642825d04b112925f62bf8687217e1a0c318897ca097412c44850c789622664470504b80c210c4219842f16962dac7d882fb16e62d947fe857f16022b243e887d7118e269488d8b33009a431c8258a66a2370ecc2ee8111225e0e440a081d5069a03fa863c75708622b2458084330fae23a454490c713562302867c31b1029431e3ab87d116de1f5c3e4857f16022b24544804d224e139425f908916da2bcc253863120fd23064f98d97217e383a3abc40107af1e5443942fb9f6221b40308b6b1696002c5ba88b1100623048638b651126214452b8d8d128e2944672865516d2195c32c865316022b2454482fb0fb61f9c5fc88e9137e256488d83d716ce18ac3ab43d78742013481582710e0e138c272851f0ce621d443884010dbe1e6a17dc5a116022b245b782fb07ae2cca17dc3a1009a433c178c2f105f609c2867c8e911da256449e911b2155431e44a88c190062dd45808ac915122dac5a584330862433c32986550cae223c5b486e711d223b42d0893512b224f48638a5114ae293c52c8ce5128e30c468f88c116660e845b2804d223640ac855827121f244d4357821b08020b344395135809a1c2425f84c10bae4314080833f0252030c496511b863e0b242008872a19f2dd45808ac915122dac4288a5114b2346c67289f71b2e0b443158b66a18f21445ba50718f1621ca7d8c06100162ddc4508fb0a09726ac86750478e5e1bea7d8c06116ee002c8258b7516d62d9c5a5885114ae30c46c68b0115922a244528b73208e194c32a8b690b423ec459988c120e2224a1ebc11107ae13442eb5071914a2dcc3e68b710f922ccc2d08ca516de1b2c838850b07af2c0c54583b1218e10fc1eb48c18b42194c5818a8b085e223c1d88111218e175c1ca8b6f097e23027d8cb6b0afe046402685e11f621392823c57f10a229644fb8a57128e3c348758687112a224431690470fae41fc18d902b059a205287cc6bb047e1c2a825c06116c9411e44a88910d0610cc21887d702f644d27f4cec30d0937a633d81a10d09353e2be8527101534561b685bd145f081c89e47598b2e16ca2bcc6c30e8d120e177827080c3002c03088ab04ce002c03088a1178e0ffc5aa8b15153a2b7419b8bc309062e8444a8d1911261f645178b3d079634545338a6112ca25dc1ee81a717f21d642cb892f0bba15e45de906110d134563e68bc10fa22efc36587c907fe21cc3bc878d177a1dc483091b2945f0ffc19b839b052625844b5897714da0f7476981a70c4247320f7c1ef23c9120e005806104ce22845e18bc716aa0ecc5d084830ca6345459e85dd145d345621983ff162a2a7419b839b052625a44b58d1f14da3b4c43986330c6a1e5447088c52235120e1338ba100c210bc00588a1178e0ffc5aa8b17153e2c5454e8add066e120c1498b3d11221f445df8111218e17747fe8391072a3dc40a0884b019e412c5224579842647548ae44eb91ca25541ff83372301120e1ff896b14da224476988730fae18cc31a879520fd11f63c9880a85ef2fe43e6914284cf018419b800b0af221b41ff826715fa2b145a8862b1da6299c5308a6b139e24344b2897713ee11f467083dd07b6225468c8893034e0bdc3298bf91a2a2d4c2d0814716a2183430985310ca205b48dc815088fb0cdc219843111562d7489b86530caa2d4c6d38b3101d647141b542678af20184005826719c20ffc27588950ca6196432b8d4f0c563b4c449848308fa1d6619b8a6112ee0f6c17b83dd14ce25948df809311c62fe44aa891b0eb2166c8c98151041247426a7c4eb112a194c6708fe891b312d437f44eb87fe0cdc44a84eb0c560a4c2c7cd4f1da513ae1cd858f066e47fc6708a9515aa47ea149c39b1bd1099e45582670ca6195427588d91fd211f4149848395b2369c560447d9622369c57c42938ca61954824833707fe3b4c5338965237e29844bb89cf0cae10c421986e711da345482380e501da05441f084830526464c45d892f08fa16ca241c3371da60ffc21980ed0cae10c4471892914ce25948df8a6b13ee120a824cb451b4e2eda823d1bf23953fa68fb8b9e91b318ac8fb8fb689d70ffc19b839b0b1e13ac56a862b01d63b4c340cd4f06d5163e586862b01d6454a275c337073647fc32a83ff0b1e3b4c5338a6914c2259450e8977237e31941b590ad09d5163e19b839b23fe223c32b862f0c5619cc54a91991751099e8ef83b30d02474c53589f723e2474c53589f71122299c4b284310866099c46c9049085e18ac7db8b0f152e2ea459c87d1218e2e92133d1d314d627dc8c38891066e0ffc5338965237e) (ReplayFast.packedGroup 6 0xe745d48c71073a0ffc19b836b052603745a290e583b60ec4872521b8b7247fe6618930a3fb1a9c2ad8590a3cb2a8c4838bcaa3ab1f6c44951878c8e221a8b8c11d13d2307a89fc8ad19053bce1098ef2a22332dc2dc5109924a073287ad1fb0f521254441504b912239c43e88bd293d322b4444c5d9190504764448b5d16be2b145438a8515fe2bf45b08337183e229c7fe8b4f13d22d444288a511a4a32c490c811d16ae12a47188b5b20962d4c32d865d0b2e2fe44c985b901ca457208ec85114ae3c345288d2b1962229c5628a87150a2bfc57e833723aa36cc5ad8b530f9a196c2cb88931326444475280e523722cc4311811d073e32b61fd836a93d32d7c5ae8b4f1ffa229c5628a8715fe2bf43388ea516620e7c4288a5114b232c46958d1f1c3e22544488e71243210cc3eb8b5b11d223b48ea8923120a2d5c5a881cd095203ac0938cad0b71241e82d864723f924063348667226522267fe90f5183e4424444890717c922267fe8337183e24044448b9b240e2eac4f48bcf0e92084c89f8bdd0f9a1ac462e8eab13fe311462683d1112544fe5cd84a9066e2ca45788b2b15662ac48258bb90cba165c8b8865b227e259c4b08c2912ee24b48ef91132432224c35a879117f241fc4a783fd029247941f0513f96522bc4558913f230b2fe43738d00a2e3084c5948af115621f242ab87d10fb22f5c365872504762fe489f89671852251c889880704d544fe1098337215a41941b68c1901ca477c8ae910d985224aa825c63d20b527a65958ab323aa36cc5ee8bb90b2e197432d87cd240e2ca45788ab10ce2486447489231d4a2d1c07589e912d2330c68f85b71b5a188c0e649e997f242b48328ed713d244fc8c24c139e1a202a444cffd073a214c52b89472096487c90892191b1a29446958cb11a4a304c8868893086645c48ff865b111145c685b839d066e3214338906513d234cc2a9919909ba01342548ea5167d22261ce8853112629446958a57128e3c346928ba323fe2e7c88b8d330c7a0fe4444880aa21b0e744298a511a56295c4a3921f2422486485b8337190a25e46588d250ce2223c2ab910d0cba486c8c3510d8ca60cdc8868aa3152e2a6c2d084a90c7a45c43bc9112a43f00f40208ae1042609ba8c3c39d10a6295c4a3921114a234ac85b8337190a34945d18ad5222e2fe41fe8c190f1e129c889510d873a194c886921f1762084c88b84a9230e462290fc653243a451a8bfc0eb1b59443690e9147173d304e19b8d2b190a34945688b93171a084c8ef836d2102304c4c9504b8ca648741ce88532432294469590b714ae36347868cb1066e412c3e688930866466c90f9185221a45fc31e8db3110e2a5c75283f905262a0a90fc653243a2a4c6d9921ea33702c48cd510d8cb60e74429921914a234ac85b8337190a296468f8cb10ce2488483289e91832240c4928ea5039a4434560522195aa2fe47528ed7167145fe36b90b7073a0cdc642867122fe2b645cf8ea520ca2cec4f4804d2331487e19b8c8515a22c245c78b8d0cb641942cb8ea5023a3fdc59b521d816a02e424a86a6a0970cdc642867123f6412c5cb8ae916422e9c32d865d243741944f452198862340249fc7bd127d48562548e30a4233ae41098b18a41f2ce4906c1db076211b28c3c3f922261854444c7791111412e8fd8bb5155636ca480ce71183e24045cd904b179e084c5ee8bab0952461a903c39b1d4a2d1a8c3cb9b1ffa0cdc60f83cf11221f243e88ea517ae2d1c8c3839b009a03ac25f836d09c626bc4b45143833a0732825cb2b156647547388bdc92033ff41e7839d10a6294452b8d251a56251c6c68895112239c43e487d10fae450c8258901016a02e424a8b1f0d4e17148c349019ffa2402825cffd092624068fd8749216e0e7419b8c8523fe419448082132096477c75c907f1d4a2b02480cb9315c22c64480907f097e15ec25284dca3ff2e8c8258ea5167147ee8ea91538d8a1ea401b80390dfd450e1ce885311221f5c44a8431086639c45288a591a3e19c45cb8ae916423a9447488ed1686248c4829152892747ec05a80b909261aaa884cbe117c62e641ce885314a234946588d2b2286194c8848bcd073a084c5578b27164a2ab45769147176e2ea48c48c5d0c3e304e35986b5182544261ce8b9910a6294469590b719622abc5938b25155a2bb433891d51b662f6c5db865b0cba47fc2ed8b451752387c88489e8a3ff2c9c55786531b9629728a1cbe1073a2e644298a591a3e295c6c68a511a562c945768ffd0ce22254448843308623a945a28e1f1f8223a44768923120a450a8a3c63d228d47f682d8fd3084a3da2473c597066e03940a688e6a3f702d405c86a8a2ff45fc58851f78a3e41fa8f9c27323e309bc176831ea3d3198435251e380d627228e8c33707fa4742609c337215a41941b68c131c1d477e255878f2225475664091d3884e29728e5c3f908d9412e1cd8e1f066e321485682131d720db40758ad50dce412c83f50f5a1ea307a4f4c8e317f227a432f85971832129430f85b2a30f1b2c395872304b2095c3a487a90ee229cc15986ff00fa46065f884b4a1eb3ff44538be517c6241e87a8b9d14a2295c52c8d2b1e1a363468f890723020e748568ab5165a2bd4338804d1c3e46648c388930fb22eb40758dad0342238c8e2c9290399)) (q (ReplayFast.packedGroup 6 0x464c7878d148be722bc2f987b687a7200c21883fb048e0f4a2f9c1d92149091e1ce83370dae084c4298a5114ae293c6928d2b128e32141b6921f01ca420445c89931276256c35a86af048d0f4e451849307a60fec1fe85f30ca645c45508ae115462c648f28db51b9635445d8888d0b2e196c30a907f09da17d48c589daa30b294483c517191461ecc442511d865e11ba2f9d07911460f4c2178a511322221c30a863d1a3a2ec43d985f29a3b165c2f845f3953634720f8cbab05ee307c1ce85f30ca62eb45878a971b9635440f8911714ba2e8a0f8cbad073a0fe41fe83fb07a207c45d1885314a228644518a97161e2a5456a8b0d111e36d44838b9f174e196c88e907e83e3228c54b8b0f152a2b54586839d086610bc8fd8db3174e2e7c446865b1ed20cbc237869d107a1cb442981f1174917ce58685f2a2cb1ecc44645f3873a10bc17b8c1f0be6445c5d68b0f152e2e8c3d991d31a3b228c4468f69065e11bc34e8d0e99972d24457920c8be70e7419b8ad5199634742f94ccb873a332a852c46f10561aaa2f9d0791122286c4ed83d107a60fec1fe84310866200c19b8a4f22ca4294373907f118e28c486a883f0b3e167445b820911ea43143f484ed0ec214a42f950a591221f244ed83d307f21f943f08bad174a2e9c45187a30d9642928b2cbad161e2a5c5cf88a3228f19848a34247848e0c7c13550ab9206249408381cd024d2956451888685ef307c8b8805715fa2a145628b5d05ee29545a890ab10a217645af50ab87fe0cdc5288d1b19ca3b4c3ab88950c6618d460c90aa94ab2b145428afd07fe0cdc5a88a5516be225490c88931a321f243e687d116b62d648b28a6714c225944bb83db07ba069c471809317f2246c4aa875118ca0dbc8e8839901ca05442cb892f22ba1b045ab51658d960ffc43987790f1a2d5c3b8872f236529565a88ac515fa0ffc19b889514aa299c53089651a3625dc1ed83dd2432224c68c81a70f9a2fe44a788530ea20e7c1b78b3101ba439252ac653158a2a1457e83ff066e3b4c3ab91850c6618d45a98c192156346c42a839f14aa2cc2855c97b07ba486468c81a717f1428e0758dff186a0daa3a8c1e3057e0a7217bc9e916be0bdc3a890ab16a20ffc19b885514a234ac1b580eb21451d46329842f16ba1d441cc839f12422cc2685cded10e51d4633887511be2194c2198a8515fa3b4c3ab86210c6618d45a98c19124a168452a85d1039a2cc408080eb1bfe348409347519be22b145428afd07fe19c476988730eae1e4c6858750a1570e7c851c5db16610bde5af8b5d16a237b45628afd150a0bda6e0c1e70431342e4298c350111015e60f89e900ad268e0758128900f22b4350475193c2196c83f467d92f61d42082c8ad211500ae016802b020a32148f58a808bcf13542dc42f79da61d5c685922080af45c460f88071b82179c02b867d244a0bda33ec5e716522bc455883ff066e19f48c242f78bce0bdc5948af1156246ec2f382f716522bc455883ff066e19c44d1916512c2481a17bc3ff066e0bdc33eca6712ca488a17bc43316522ac41ff83370ce23b4c43987570f262eac31a88c51252176c0e68b9b168e03ac149867d1b59015e6e085e71656015c8518dc10bce2ca45788ab107fe0cdc855865b0cba46145338a6112ca25dc63290ad07b64864449820905ed461632e865b1da61d5c312862718324612855cdc10bce2ca45788ab1215646ee5309165175542ae6e085e716522bc455883ff066e19c44d1916512c20dac14980dd215545961ff833712ee0f7490c8d19034e4732851cdc10bce194c21790a307320e6c4908b46a2571e3440550a39b82179c5948af115620ffc19b90a312c225ac4bb8a6d1da621cc3ab87930efa44ac5dc865b239d44ae30a843116522acc5588653175618d4707894d0b42046c2e7860b0c1a04542478147008e0f840ef829ca147179c1ff833706d603745d582932155179e1ff8337073a214c5288a5719ca34ac4bc8f0d1da621cc3ab91bf06d2486404487790f261df410485e707b6224c3e891648bcf022419b83ff237e223c8cd8e0f09d625342f391ba9b830ffc19b867117c22bb45568b25073a445c83c8a6f14a2339469589791da621cc044852911ca28943cd8c710ea30f6c3a8889298e329446728ed307fe21cc2948d2b073a0224219843120fe196c8de90a2900f45c460f8c712256201c6e09225873641426e0c8071b820ffc19b92239756481e14990518bb62d1a403c39d1b8222544488e71243210cc3e89051100d44ae1ff8be115da2ab4592839d222e41e45378a5119ca34ac7698873112a2244044852920fe23943f08a250f3542ae8728b4698e345c460f8c71112a42ac1ce8b2b00af015c90350ab9b8210c421988911ce21f448559051a2564142855c33707fe0dac4038ffd1d4a2d1c0758baa900f1f5c3e890ad066e321421883ff10a6294452b8ce5128e3b4c43980890f26201c470907f127a00f485552218c6a18cc83f51cf8c4a189c83f512b96522c344298621239d41466328209215a2ca49108853048e294449d833707fe0dac67289791da602248954dc187fe0cdc1e7896112d625dc5368a5b112a22447388ed310e61d5c42987c90fae2f743bc879315622bc45948dc10d8a41fc0ba9050a44302ac0578b2910a6324c1384c7197c2) (q (ReplayFast.packedGroup 6 0x1cfc4fd89eb23862a4a911c4ab0946302a910c7790f1a1bfc551520f8c5621d2903c92d14c148163fa8260a3f7159430851f7806a00cc0e8810d027547be10a8e6ca3d71eb43d5807e9ab7356c27251e9885210ac03f4c5f910a220c214842b18bd35b644288830df6065c6b651e78b2e42628f2ca6710e547761f882d707ed476e40591d3993a214a8e6c2f303d20a6a8dfce9f07ea0c247e751bd845a1bea8ddcd2514694436358910d1de546ce38e89650dc6465e4208368a31b4434370518b845a1eb43d5837906fa064c03f5171962e007400d8a449813083460450919a06224c78cc23b1e31414636590909aff1014505c79910e5265e35a83391325201e3c686af0fa2224c44881ad1416201c3848cdf1afe283446980310a4a34946728a3718b621cc8cd880b03020b2c0358e0f1a6619cc4e488e90b0212a456a48078fa2224c50588910d5e1e3402188070aa6414451b8a350e3a234c6728c5b0dc2355c681887110e611dc29281810596419c4cb899f0989265e292823b03c2346c2178997116e12b42cd8851125e2ca419a835b160241f61d6838ea0cf010c83350518fa222442a988070086224c50581ad0d5e1e348cd880b11d2231c4e189a520a21b846148a6910e214843398580a0a3154c80fc4770989201e3e888910fa2414432987d10f1a41f4405901f0ae215fc6ab8a9d1852295c534885110e22ac430a85d9100d41f602187d10d5e1e3451b8a350e3a339462d86e11aae21c443988930596129c0c08a0b20cf30646e55051a33628dc38e8ea71619407e02187d10d5e1e34405880d0af613543708c2914d2224c43888731416372c0c082c71831282e3e8878d05f20bbc6818a0b10193e861ff8621196f0dac65b85b69e1f1b343678a3a9b97154c665c1ad17f1318e12883b70515305606f833b06d52a6e45591ee94b71adc60a44eb8de61bd42a042619092407a062c261183e296c27580c520a1295600e801f008d03165948ab107fe10cc19b867107362eac075829312c225a44b589771a3e29b476988730c4218cc31a8b9b009a36b409481cd1246249448a8c19018a465a275ca5509d6176c59c4a5587fe0cdc1ce86712146295252dc2f7183e0f3c130886d14b622bc249842f1536318c7878b4698c709842758a9b05ee307c1e7826110da296c457842f1ffa318a638c1db0289318e59c83b103b611c40a282dd032610b254dc2f7183e098445783ff066e0e6c54d90a301d60a4c4b4896b1a3e29b476986150c422e6c5dc8dad038a47a2537c65b1ac5296e665842f05ee307c52d8a6f115e31c2537c26109d70e741ff843108660cdc42b8a5114ae29bc6318ce51a5625e46c68ed310e646fc1b586210c6616b42d8899311724774275875507c1296e665826107fe10cc19b8c1f0ce20e6c85180eb052625ac5368ed310e6296c5cd4d5f896a1c0268ac39d222d295654a8a6f14a933f63f5872499970bdc60f88af085e2a6c9074c71a41a2d1a54dc39b23b62a6a52dc96b14b641e4594839b12d2347c001804d0a5236b40bd81cd124a357c60c4a9b983e0e6c13083ff066e19c48df90ad14ab0e6c5d58b0d15aa2e34026885514a2295c6388ce51b1a224476992051f82473a130c2f7183e07c42ec88a91905091e7728ba483e30bdc19b8c1f03e2091c1fc826117ca0e745d690a30bb62d22130c33704c2109c5d58a55179e084c5958ab3114636d44838bb917ba165c358892d13fe31745cd4a5596562acc52e426187f20cdc1ce9079222e2944695836b04c203ac52a85db167d295613087b3073a0cdc1fc907914a234ac1b580e518c60da41048c85196229bc45184310866109444186150c7a3ba47b48a7514fa2a6c83e865b04d122e605880ab23cd09861fc839d222e2e8c1308d1487a7196c44842618c8a18f47748a9706cd091e2188433085e200c19b867107a62bd45968ab517ca332c1ce907914de294452b8a59196234ac50c8d8d1862347c70f8bad01d6428c123836d07a22f4410488b9156e33f41038ab5165a2bd48928bd91ac61f942a9870f04c229545ce4cfd8ef21e846e58bde94ab13942718d3323ed0f4e217833707a633f45d543d394aa0f4a6e5c7e11122153c3af4a55885e295434d863d1dd21854451846f065e3da454d920d0b2e3fdc54145f38ef21e8c83343d3914610bc52a869b0c7a3ba454b846f065e3da20f8c42f05ee0cdc60f81f107a62acc5958be5114633f41b386450b1a1ee42f94cfd914648345a380eb07362cac5598db5120e2ee45ee859722e22f3c1098cfc87a710bc19b83cf073a0f4c1fc90a31b962cbc5a488af1e1f076c1d8847105ba10b40c98fa09b970cdc1ce83f92146445c78788a309262a8c59f84251b96076c7b490a58b1a1aaa787c8a309260cdc1ce83f9214634543228dcb86ce00cc01a8a8303b60ec40a24d159146343e3d988828be71a84355865308be343a1e9c39d085e0cdc1e991172146332c4519171241a2cfa1e9c39d086210cc2178803066e19c41fe83fb048e0f4c57a8ab517a2332c075907914a229646588d2b1a3e0db410488b90c2a17ca55bd07f0dce14948c985b8917303ac8ab8ead232642aa2f9c42f199603ac19b836d0412081c4578b2f156e17cc8928bd91172224432986a5038a463245ccab5165a2bd419b87db0fca2f7c83f86e70d8a) (ReplayFast.packedGroup 6 0x3acc5288d251962339454b8f3515460dcc523887110ea0b3c3cb924724961b7c2de817d06ca383c54590ed0776082c4f5524b802a006400b883f18ba28b2923ccb113261b642d9515586da1b7c2de43738032005c00a8121148201441cc8a97066a455444283f906e628841d890a313f9455630a83990032005c00a8eb314a2339479a8aa31a4a1de43d18aab0d62491a79ac8490072006400b8015006e1bfc3bc87b310e2291a759c019002e005409088551481014600c8017002a014452441a3873a084c3588e6e80a3006400b8015024229041a08a21109201d401980372492294452b8d25186201441ce8a87066248f439a8349050a1cec54989fb0476093455184a90d5e387438582b30dc23cd451d4051802e005400c924914ae30c45288d25109201d401980370346014439d83310e6a2a8c1428a9313f608ec25486af1c3a1c2c3708a3b0f921de43b883071d65014600b801500320d04510924914a234ac6728335109200e401b89eb00a20fe41b4821315461bfc3bc87b31ebb21cc5234051802e005400c8341144249245288a57128e068c4f5805114b2347c23981c51eba27f407591549ebb005c00a8019068228849248a5114ae251c0d189eb249601466958ce51962349400c8017002a0cd44248a7d14ea00e40148037062a20a437f8aa304260da41b6827307f203ac07280ed210222145238d7f1326265c359915d1166235c70780510c6646220d1c017002a00641a08a21249229446958335109200d40198f5d154648f44f5821306d20db41fc80eb1506068c0ed846d249b0e2409d41a38032005c00a81a31441492e23981db0347068c91b523d806600dc91e52498032005c00a812110a22902923ce03145949161098e6ea47b0cc414752338f421bfa090c121245d477e2ec91ad915a34c28d5d0ed1266085a8a4c21314fa29d401491df247a3172467c6b30d6a22ca090c015002e00644678a471142048233cc2130cf20db2090c015002e00644678a47152e21240908f5d10c6219455185dd07322a4c4fe84a901d646ac8a483b7150d452654983352223084c88841218032005c00a812115461cf44f592330e72009c39789fb119e291c424803700ee23643d48aab0f961adc3bc8a93152e0cd453e8a7500524524075804d235a126c252834919062a3c2ec8a9f0afe491c92289cb13a227546228d8d122625ac3ae84e51b5a3b5c14b84c3038e2fe2923c57f066a185444383f906d6304c4b35245809a03ac53e8a75005216dc8dc924512ce25a46c68c311a3e13943858dad0986071c862524594fa29d4014836d20ca40ea8d6ca93152e45240758019002e00540908aa30e7a27ac9198739004e0cd453e8a7500520d246418a8f0bb22a7c2bf9127135232c469585b90b7a0db483291aca4670e6c8a441219526005400b8019119e291c54b833514fa29d401484a9229203ac91983990736219c54385d90e7e1cdc54f802713f61abc09086150c5a18a444188870ef20fe43708a071412330c4b585b906de48ee2cd8599181104862bf85bd13a232c46c689f109ce0484342523395262a5c8a480eb0952005400b8019119e291c19a8a7f00e601dc8d5911104262a1c39b83c913f6219c35785d90dc21de48a5c8832296192a888c4a918ba0db441f9110a44b006400b80150e661cfc4fd8a5313d5274e4e985bca3570cd45038a09198625ac1b591ab0b793d062ee89cd879a219a467c019002e005451692452466233c54b8335006a00cc00c8017002a27345518f4110ba22b454f862b247603ac5418145038a22ac013878d0afe3fa44384f41952e273455184a9248a48cc46783350032005c00a88671e8245241e480eb13d648ec109886f19561ba27a0ca97139a2a8c2549233119e0cd400c8017002a4894013878d248e1cdc4f582131e82444a923c9cd119e0edc3a149cda48a273489f8a9ea4871f447c049cd8032005c00a88cf0e72009c39789fb0afe490c00c8a970c56212401b807711b21de44e65245a466233c54b83351092006400b8077002a00dc2ee85d9152627f454f80eb0c5648ec55188d90e5e1ce43bc89fb004e15fc4e692439092006401b807711b21de47fc523b8032005c00a84a90b7a27444ea8c2912d60db41098a870e7e1cdc0138ea713f548ce919923b152548ce1cc88cf10ce48cc920d1f5150548ce1cd9233150e1cf455151f5806a00cc8fa52338032005c00a839b150e22ac39b9233004d48ee1cc88cf152e006400b801510b617742ec89fd153e0e6c3158a8706922fbc39f8737151e2a8c01389fb07fe3a9c5fa8874919f2a5c1a988490032005c00a8f5d1546233c1cc886910ca17742ec8a9313fa2a7c25480eb0c5616f41a488ab139e2a3c0138a6715e5233e4248f5d15462a5c54984a9119e259c4b48c29198648ec9208a87076e21a42ec85bd0c562a7a920c8491eba2a8c54b8a930952084c372923f907e16e291dd23b152d48f635986b51815233e54b88cf247703ac54192398bba0f2c43448cf90923d745518a9709520cd40198019002e005401b836d04262a1c65383c9051e2a7c18a83310c56009c2de878d119d48de1a489dc95d72bac1b55235900e291a919c80713f548c63d1876ea45f0d04545522d8952084c763522b900e009a914c2fd1835489e39e8c1ea44b006400b80150e66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31c292bc63310e149560c189e098e300d40198c70a49f177c638444586fa11141bf524988f213ca8acc03500661124222813a97cf165c5f350ff918a260c204506b89a6175a708c05302512f9e0758fa0956f014401a80370db3108c1bf4385a00e2a2a090c40d07dd014600a8019002e1b6455b8e110c2a495454f924914ae3c345288d2b19620484520834114420d24547886d00a2009c19a8a7d14ea00a47d888931dd6097444889d90ca62a5c5f389fd073e03ac70f90a30b7a0fec1c24be7875e0d244258a7f00ea01cc03b91f702222f9c91785d70c26158c0534ab7a4aa2a7c9248a571b1a005400c801706922a3c1a08a2100a2009c0908a41109229f453a87c9156e0e7c1ce8a8724323f143e887d711d22a9c46a8251009e1cac25f906a956f006400b8015156e2922708d15924aa2a7c00a8019002e0d2454783411442014401381211482212453e8a751c220e7454392571f8a493c3e887d7154e094439584bf21fe2a4a927ce1119de493a92bd159150638441cc80150032005c8fb834114420484520839d150e1f24927856d022248bc053524f94fe01cc03a8077002a006400b834922b22a0c1cc91f717ce495454f884b0c1a3bac4ec4e11a2b22a0c4258a9724aa2a7c00c8017002a04841a08a2106922a3c36c886d00a229fc03a807300ee04741da91f717ce2adc7758e1111212ade00a8019002e0d245479255153e49245278fc500a2009c90c81210682288436c886d023a29446958d2510921f243e887d7154e2adc48b924f1545456654b9255153e49245288d2b0032005c00a812114820d045108349151e1b6419a839f01d6387c1b6836b07f20b2c44591591f8b10cc7e25159802a006400b8349151e01440139255153e492452792190ef229446958d25024229041a08a210db229d4014902f23b61f5c55b9158a4ab006400b8015024229041a08a210db20cd454b925524ae221c1fc91fb13fa49661cf90a2a4af229c36c5255a4aa47ec5415255952e006400b8015024229041a08a210db20e7c07588591aee494e00c8017002a185431e89d924a3165c2db506ba0d62a4a927c6d90032005c00a8051004e212401c80370dfe1cc43d489fb0f962aaa55bca7d14ea2fe44748ab6a2e72a8c8ac86fe956f006400b8015156e0144013833514fa29d4014917322ba1e443c7892d1c1e464c076820d06d948de2cb8ff6a3fb1f5c6785173956e0cd453a802922ba24b4371820d232539261f282b28db3005400c8017148e1b6491b4df18252450c0964cad864a0c4a56fc1db23f91b6600c8017002a04845208adf1be245cc36c887295bf45cc1cc924914a2339443983f907fe2b7a55bc0150032005c0908a41249e2a7c7248051004e21645288d2b19620d045108349151e003419a8a7d14ea00a4133925113f632943e888910cae2a5c07291b920ca32b455b5251802a006400b83af024229049278a9f1c920144013885914ae3c341a4884900ea00cc01b825105160a143988315064a2a8c54982b30afe205440987790ef61f243b88a3aa49f392400c8017002a048452085b5152e006400a801723f627f41a08a2101be39241a48a8f066a32c469591b906d618541fc83ff148e492e4538886a4430ffc53151fb80663a92724c0150032005c910812114820d04510839f150639242ed8a9e9c2338444ec4e49802a006400b8399024229041a08a21073e2a0c01a803310a239245288cb124420e6400b8019002a0484520834114420e7c54191f7073a2a1c099922f014e292453f807300ea01dc00a8019002e0d241cc812114820d04510839f150647dc5f3884b2372185430b89d923f61832917c24d087a0e52910c0150032005c1cc812114820d04510839f248145ce00c8017002a014401388491e6b00e401b922095bf2b7c54540518032005c00a80511e6a22945234f3580a23cd44578a9e9e6b006400b801502422904428837314a2339443a8349151e1b661ff922e8b5f0abc3b843738032005c00a862b1491014602883990032005c00a812114820cd44248a7d14ea00e40148037152e0dcc523885514a2293c6588ce51a56493c37f8aa30b5e2a1c1dd83c7144227f46bf80eb1f860db4925820d0c6645ca2d7caa30032005c00a812114820e6442a8a4f14a234ac6588d25066a16bc49692471e6a18d431986b50d660e6419a8a7d14ea00a443787990db61b6470783690b7222cc54580e1077a2a0a923cce5248e21c22d7c019002e00540908a4110aa29446958ce51962349419a925310e221d43cc879724a21b7c2d7836d245d494641f8a7d14ea00a42de86e502fa4942929c83f14fa29d401486330c6a16ac37086e50f3249461058e4aa49f006400b8015024229041cc885514ae30c45288335109229f453a8039005200dc9278aa30dfa1e8439d872d155627ac4fd8e1d0d6e1f6c3848241047e264c44988912326372a927c019002e00540908a41148e0e643bc8a6310aa29446728871030218cc5278d2b1962349419a924b1e6a27aa925c39914fa29d400c8017005200541dd83c7144227f46bf80eb1c1e0db410690ed125a1b742dc4f35866a48bc88982131d6716c41b6437386e6006400b801502422904028894b110628843bc87b30f462a8c55583af034627aa1b9c6150032005c00a805107320cd453e8a750052) (ReplayFast.packedGroup 6 0x3eee1be8a8a9f2f182c7a7c56d0edd3cd60cf81a111292abe075928c8bcf0ec41c2c1111965047608885db023500e601c8037023a2acc1c285e7155e1ecc7a745e7802e005400c811d15663cd42f3842f070a454c55589fb0f96224a7c6c30d04b53cd601c803721dd179e1c2811d156601440398017076622841c7839117de219c432872f04b602841808471026704cc2ec81dc870b005c00a8019023a2acc2f38a2100a201d401c8077006e291c7c68027070a3cd439e872f13d627ec3e8805713ba0ecc21b838f0476096c052830f060e3e5c37f87c300be1ddc1fb86090a1d3e5e356870b07de3e5c5064f8d823a2a6c5594f5d861e096a2f3c051006a00dc233c3ad06f90e1603a803900ee00dc933411d8032005c00a84670032005c00a8fbb154e00dc01c8db722a62aac08e842f0e5a3fb4013411d807200dc7dd8aa71b6e2a4c00c8017002a179c4f58051023a1c641c7839702020e1400c8017002a216452c8d1f24820ec486d8a20823b006400b801508ce3eec5538037007236dc7ae8a8f0e5a179c4278051006a21b408e837d074e04727aecf5d007200dc7dd8aa70d861bfc6db872d00a201d403b83f1241a006400b801522a6119e5238467007200dc7dd8aa70d861bfc3bc8019002e00542f389eb070a298a7aec467007200dc7dd8aa70d861bfc3bc8db70e5a006400b80150bce27ac1c28051109a3e344298a5119ca45cc91991531eb948ce03a8077241b104c3e151738ef2005c00a884f00ea01cc03b8a8f02d6059c30480a105661ddc43987c3084604727c6c017002a00640288035006e0dfc510846700723eec55386c30dfe1de46db872d004e179c4f583850dae01d402b885313ba294452b83ef19ca3c344398a4722a645cc15a880b05d23e32233cfbb154e00dc01c8db71526006400b80150e5a1b0c37f85e713d60e14427805100ea00d41fc837f144248cc51d9153148e0ffc4ee843707de0fc41578333241a22c44298c930032005c00a85e713d60e147dd8aa7006e00e46db872d004e2a4c028803507f20dfc51086c30dfe48cc51d9153148e0ffc4ee843707e20fbc3b38075055e0ccc906805f080e19c44298a591a3e119c6f8c3b103b611a2233c017003200544ee843707f2014453e8a7513fa0134233846924b60e5c11d827104de0c641b28dad025237c40ce8923130a23a494ec4351a31496e1c385cb0e55119e0e2846702560404659520d87f201cc237846b035e0ec40ee885314ae29644a38d1f241948ce00b80150032014401a803707f20dfc5108779004e0e1403a80770e961f0c42c8a5714b23c344a38d1f0f9a203440583150afe2a7c4538e0d241b0fe40288019002e0054906846f13fa0714026812d02560d94080826f04760e5a7ddc019002e00542f389eb070a214c52b8a591862347c92d8fbb0d5a1c2c5498e0d0476005c00a801924822884028838f072e0ec408090db93fa013409480eb14913eee00c8017002a179c4f58385248228844298a571862496c87c8fbb155e294450c8ce5007200dc37f92330ef21ecc5558a4715261adc4388a6307fe1c24385875b080a101c26084c30a36436a92dcfbb155e4a74919925aa53b1b1492dc7db1555494e1fc84131e462a3a7ddc019002e00542f389eb070a4904510885314ae30c4786880314fa29d401c80370fa2015c6528891035a3eec7c6843523b6262c3bc80930dfe154c35687089f77006400b80150bce27ac01c803705f20c64385880d0d5a3eea920c051006a00dc1d3837c870b01441cc839d07093e3653e8a75112634cc44881ad13113bde3e8870e8bcf005c00c8015075e4a84013925b13f601442f381111dee0e422f3c84f0032005400b925b13f64a7451092a1004e214452b8f0d152e179c5498c3114a232c44fe85e101d60e7c92945e7875e490400b8019002a0ebc94e8a2124b627ec6ff8a571e1a4a840138a9318622944658839f01d600e401b929f153e15fc7c686ff0ef21f442f34f8d98623c3401980370d5a1b1455587cb1f1a204a950c3af0e7648f294fc0170032005494e8a2124b627ec6ff8a5718623c345288cb1073e03ac54992538fa2179c3bc8f35148e229c92988828bcf0ebc0198037253e0a1411d870b23b61c3c41f85e6a53f0c543e8880ca53b014401a803725370ea41be50db943229f453a802911c2383c4a689b3239a1d8c27988bb0676436a92dc039006e496a477c6c511dd4a663968db6a52f151c2c252958d0a15242c152938936302a91fc4a9247e380a919c039006e48ca79ac019002e00543be878d1e6a28ec3628aa2a523188443a528f82362762946c5970c4216da945c57f1025032607280c8a51318ac7695287855e0fda942c93704314a0e2a98708a5030c1c3b85173807200dc8b951e1841e478293fc6b3117549f639b8868a4f7225468c903e8cf303ac33c5279804e34ec4fd4c718bbe31c293bc73f247949d63e68c4ca01f2a8c00c8017002a2aac3c1900ea4e71f8447445798e0215e437f5271914a2212937c797222649b62928870a4d702fc0a743d7880a0f5a1b9c373153d49a636286fea4cf1c043e186c50df949961b29080a4c7195444a85f1085e051c1f8526181d629f40148ff70b720604292925f881623144c1525d914a366a08ec019002e005408e8a20a4b71cc46db4c718796)) (q (ReplayFast.packedGroup 6 0x30262118191110d2bbe0c881dc956f15246654ab387320e52555c6cb0e552a9e3e487d115b627ea551c37b06fe0f0c1194953802a0124023834112a5241e00a8906953f12ac2518c08952f09048bc870a95271f9c3854907914e241a547c2110416302a545c3af086e3fba543c20d06720db2541c3af072929fe42b8a7d9aee16e253ac0eb105d163e08b839080731cfc43540298b1e319200ac029002a0ec454140198d961fdc2d74015805200541d38a8a802f0134893929709c5005600c8017002a00e45244a3390321a9a4f5c735122d00e601c8aa3005231c400c8017002a03ac1d983af148227ac109885914a234946588d2b06da0dc44208843066e1b8c2db82cf10de4982417c4a9197a01d21bbc66d0ba10dce2549074814f1f44409407394a2349462e4051809a456201bc62710e900d632e889480670dcc12d402995262a5c00c8017002a00cc5208051006a00dc03991f513fa00a47dd8a9f00722a8c2548c7110b229446588019002e005407580a70b7204042cb928e805300e455184a918e221645288cb11a4a29f453a8019002e00a400a8377148e2adc51080eb247e16f42dc85290c5a20fc91d8c5c86ef339465880391546014401a8019002e005401b862b21de3c4c1bb80eb144101ce5498a970032005c00a8033148201440398391020204444fe85e10ce2014401a8037014e3eea1b9c30f2501029e01c8aa3095231c442c8a591a3e29446588d2514fa00a4075923f0b7a16e40938529107e166c79a817b18ba42ac10a8c1880e700e45518a93152e12a46388019002e0054520885914a232c4039842f086e10f421f8167014e22543298373148e2adc510882f13b21684306863d15561782417c5970caa16e454f80eb0bb62a0a1b9cc7110b2294469280390032005c00a900f19f627642cb81338c423c0203bc46d08d220bc458403380662a4c6388019002e00541b98a49153e00e45518017002a00648038a21095201dc4f58213026628cc5038a09198625ac2d986150c56291c4509253110d28ce01c8aa30952006400b8015244a01d4889802701da03943c8914880ef00e455184a9153e005c00a8019200e288453f807300ee454c93b89fb004e1abc8488a331d4e1b8452387791fe62a3c19b914a946700e455184a9002e005400c90071442281c5048cc312d634144fe80eb0b7a16e430a862b1086291c84f836a92c715742694373915a3eca03ac2132222210462e4033952600cc5598c7900e904ce01c8aa3002e005400c90071442210c33c8d05150501d600a8017003247ec5239007144200e45518a8713d631c40138aef13ba32cc21b807514662a9c028838f04b20ccc09988ad22e6084c434837312c61ab42e48722a2e71f2401c8aa3002e005400c900714422a1c4f5821300a20e4409988a1115a291c54f878d0afe202c51b871d22c62a5a099c07310d611c40d88132950f006400b801522a649dc4fd802714674244432403398e200e455180330032005c00a803710b2295c6188a33150e0a2c128923d047645cc4fd4a3380a200d401b8fbb152628cc63880391546216452b8d8d128e29446928019002e005491a84a91491490621791d4a46b00e455182130032005c00a91130dca325c3bc86ad0d622a9c51d87eb20a21c9425f823b09ba09ac919c571062a20da519c019002e00540138a331491483e24e86b30dc928ce6388039154621645288ce51962349402880350032005c00a80370952483c8898a8b156e0ddc5198a46a41f00e455184a90032005c00a878d0f22291c55b8a210426317441f85b901ca03b48a443a382020e8a906c23b051547de2c58832a2b313042714c6d8fea31b286dc89f1f6531c600c8017002a31c4524509180722a8c00c8017002a228491a4c7198e2299c68d88511566456400b801500320e646388a671a36214455990071442234c01c8aa300a24242638c39900722a8c0288019002e005486d8ab3200e28846388a0d23ee42464fe839b150e454c93b89fb004e1f4484851f7a1b62acc8acc3991a0b17748fa4aab886e2a3c54f8017002a00645108aab00c131c68fb8017002a00641cc90db1566401c5108039154601cc21b843d087e2a3c0b380a718e2291c1ff8ed31c721854315862114762a7c68289d898e3005c00a80190732401c51088a110ca45644f5839b150631c403051f7802e005400c8399200e2884028839123ee27ac1cd8111150547de86d8ab30732014401c8aa30032005c00a8f7522b227ec8fb8027100e291c8fdc8a110c947de1cc923ca00f014480351739a06009a8acc0391546006400a801722a627ec3578cb11a4a0e640288a7d14ea00a439f802715263a9c2548c5d148e1b8416687790f1e401c510820d06c616f42dc861521da220c707889f0c5a2a7a8a9c033006e318e39b8c62a1b7436c54f9153150645641cc8017002a006401b8051006a0ddc510839d150e47ec555d1f700a201cc00c8017002a10bc21b843d02ce029c44a88930caa27640888cfb07262aac12887db13f545668a98a830732006400b801522e628841ce8a8723f600cc01b844722b20e3414251fb80a242ba8b9c3f90032005c00a8ab7241e291a8a9c39900a200d400c8017002a00dc1cf8a8b156e0ddc52390ef87f2483a86dc39900a200d400c8017002a00dc8fd89fd073e) (q (ReplayFast.packedGroup 6 0x21c443986e10dc60fe40c082cb0a4a0fbc83f8b069c43194c6f2cde5112137d65858653108e1ab404c8c4114a234944488b0f1bca2c6c701878316461b2c9614de58d861b147104c418eda39ea5fbc62b17ed28162f7874f1121217e3c68de48f8b1df4502476d90be2c9c3e28b170eda2c6c3618b1f0d8a2c8c3e5807101321b1c288849518811f162ec87c490bf1db458d86c50d8602e405b809701321ce442f8b171152399262fc62110e130ee080920a90bf01c404c876d16361b14363851116461b0c58f84950fb631023b6cb0f1616217c59387c50d5a1db4591825f18ba27fc2ec8c45162e30ec71a8b2f0f064ae261dc7c50bb22c5c5918c3b163e125435687790fb622443ad84e91bf91db642f8b271bea1f1442d86ad017202dc3b688390ef21e8c59792b90bb22c5a3b6c7c5092a1f243b68c5e9beb217c59387c50d5a02e405b85d9162e37d471488370ef21e8c95c8b2e9c5312543e4876d188137d63e285d9162e30ec42f8b270d5a02e405b809701322c8c6fa92b9165e22747324c3b90be2c9c36b87c5092a026403886cb0d9a1ccc61d85110f92317e2ec8b17188337f44484c3b817202dc03780711d6e38aa42fc7c50d5a17645858b0f162e217c58f86cb16461dec61d485f8f8a2c2c2ec8b17161e217c58186ad257e1e346378b2e90bf1b5c3e284950d5a02dc059806f06a6310462f86cb0da62c7c11b8e2916162c3c37086e51d4e1de41098b2f15fe220c42f885b051d317e591825f1db9310658587c51d761f1458784a9141225ac50389af198627fc630835301d616e42de88430bb22c5c2bf862b224e2cbc57f8c5f0d96310412f836e98bf200c36b849500de01c458f8c5f16461f043bd92c11105317e58f86d70f8a01bc36982372202317a3e2c7c5161d34e640088368f8b34e424a88470d5a02647d78b1b23762c9c44e88a9165e2c5c585862b25761f146f3878316464b0e36986d113ae134c08a85d28f8b02e405b806f00e21b2c39987c4a3773ebc58d86ad23762c2c9618b17187730ec72e52c3892a02e405a86a30ca64af2960d2c1162e227c4038b2ea5831ab495fc7d11cb94af661d8890a577211c05c80b5012e025404c80710ca61a8c58b85cf0ba219546fe849120c6144430686d301a6275a8ddcfaf163634e43c688a1165d37f64238dfc9f5f1b1459186c3163e1b1c42380990fb6134c7d74f2982ca184269cc49510c6124c58b8d390d861b1439c86eb163e2c8c593888316162cbc5878e159eca18ac51a8ce51dbd34e65878b1b1a722c9c24a8e15165e220c3bc8c3b09262c5c3568b0b1cbb15fc254880b23761b8270acd39164e30ec58d8493162e1ab43c68807163e1b2c5918b0b0afe2c3c40591bb1c2934e658d8493162e218c43386ad017202dc69c873f163e2bfc5858b0f09523ca459792b90ef21e643cb88390f924aec37282131cb94aee3158b0b0e7e2bfc4ff8a0718c2330c87c87090b7a45842608e369e5334e458f8495108e220c794877919be12fc7d752b98c56379a95bc48d096d48762ec84929d8b0cdc7624c4180de1b3c36186cb012e0ad424a8c4107f201c490e8b2f110e222c45287c0a43b21241fc8097012a02641ff8b0707de0fd40b2842f20c6225444986530caa30ec58b8b27115e487211ec319047a09c288fc339223d4ad63059062a5671b94420836c9ef302dc05a8f78a5631eac259876f0ad6125a957c437255a061c60052ad874e0dea955c3311069454e398915299ef1cfc67b52a98ef61d6a953c5b706b22152952c3931f1a0e42951c1951b864a8601180fca53f0ac43ba526786fa0de40c99266a51f0d0c1bc9281882a105c03f5277868a1b241be83790df61bf40c9853d24cf0b9403f4d0185de3402930c737195d496e43888750f26100c7075253893616c41b8836b059a079419d8c0aa47b1b2437f523b8a7e065c03f50d98b3a436291ac7f10cce15ba603c65510a2294452c8eeb1e0226444fb84ab0952347444a8ddb0cf6069417e8c06a44b47d43238f691aa2106c44251f5910e220c20e8d50a3d7165c5f951e9980610ac44351a78e3a25948cb86e4a3171cd48bbc24f0e49394e3cb8e52a2e70ffc2029167886a261470750bfa17e19ec33f857302f2306a8acc8a5066220f28a9c7350f8d452e018802f0dd145260358a270f35451e36d9196a267214c61b8e30a2232bec00e801f003627f2877c37d01a233a262fc0b701660a244308284802b005462f50ab802a47a2480c0151201295600a8a54927f005449f509f802a47aa7e9c0151fa5424600a9146a0b700548c54d6d802a35b27b6c0151ed940d600a91a69973005465c4daf802a36ba819c01522cd409600a9132a04700548bb501b802a416a807c0152049401e00a9032813b005404e4fef802a408a04dc0150135011e00a804695cf0054573409f802a027a024c01500913f5600a901a809700540254adb802a2b6a7ddc0152069348e00a8d228f6f00543db4f69802a3da27bdc0151ef53ece00a8fd499d300546744dc5802a37126a8c0151aa136ce00a8db294bb005452e4367802a0d9a6dac0151b69308600a8c2098a70054629407f802a01fa60ec0151839300e00a8c029c93065c0c583f29827304c52b4d7785ae3922682c18902cd332e3e4872a997b0b541594aa7802a2a9a638c4a91e01) (ReplayFast.packedGroup 6 0x165c310800b10aa3ab45288a57149e03ac6588ce5128e2c0c2d9929110e21264252849b059e1bfc71b8207045a2bfc026826f03da07ac4964e3d89262cbc55d80a9012e025453d80990ca6198471e4ee9892a124c5978abb017202d40548097012a29ec04c86a70ca619845858e3da0c618842cb88551d5a29440748cb119ca26442d9929110e234742f78891112a129416781a50aa248a2710c49509262cbc05c80b5012e025404c83f91c420fe457d8493165e025c04a80991dd238f442a8a5119623394695929110ea418c31a86330cc22c2c7768b031e42168424a800b0efa2c8c305850d1c813bb655d80a914f6494c45e4e3d87f23bb2709ce1307f238f477487791ddb124c5318b2e9dd32bec1cc839f07422c0c57f822d08960d046e48ce89c7b12542498b2f017202d404b809501323886353866120c637b49484e138ef212542498b2f017202d404b809501323a9c70986a70cc2418c3108eca9c273c845858afb0ef201bc038849310061f0c7108ea7092a2cbc04b8095013221645288cb11c7a2b1c075928d20c619842d0860d0c1614343b58eb7112a48842178e129d6f035c4d6834f13ad38f657d8ea71d6e0e9c71e4eb790b2296468f8a57128e29446728493165e2aec0548a7b040e08b457f804d20560c6418d88711122225431a86330fae482460d4ea795f60e641cf83a116062bfc1168e3c9c430c5c428469186860dfa18bc4950ca6295c786876d14a233942498b2f0ce2025c04a809910e218d4310863320c60c5c2d085bf0d211db62a4855710151a4652c8d1f0016025c04a8099035606847208ac701d60e7c0934317957602a453d865f13ce27b460c88c7062e1f644064493914e124a2dfc50d0c15124e249921d165616fc7768e208b7f4874595876d0ef202e405a86910d4e124c0058ea7163616fc2ed8afb161e2c2c42b8a511a4a32c4798923e9d4f1db405c80b50d221a9c32991189ce71f645fc4beb8e622faa3b6c4930eda1764595476d8d2222341fc8493001639cc2ed8afb161e3bb442a8a51196234ac3b68ef89ce72c6c249885114a232c4348888d07f2176c57d8b0f161612a47534e218bb62bea607c7090e1e1aec122476d81d622f451783708d2318f4774425f83be275a09ec2b113ad002e09e8b2f181e2c7c3658b2304be38840058493114639ca005cb0f0d222c6c58584a90eda2cac09e8b2f092a1ab475b8b27001621645288d250dc21de4452888280173adc593813d165e0e646078b1f0d9e1a4424a80b7016a01bc4528de508e208dc21b8e5700162c1a75bd2bd1c43388412fcc0f163e1b2c3488b1b04be3adc5874df58ef639fa607c69116361db459590a310a229446928c0f027a2cbc24a92bd164e22946fa50a38d222c6c3b68b2b0e062c3c09e8b2f092a211c356809910a229446928b0b0922380c25485d30ef2222c08883f90eda2cac587885114a232c409e8b2f15f63a9e45e8ef89c6b0df40658ce8917b0e7c85180eb117938ae0e3867e981f194c3488b1b0eda2cac3818b0f108e1ab404c885114a234945858c5d0922175c2e78c0f04bd124624884d29c43125495d4dfd81a618326fac8830ef21e8c12f8c5a9bcb22944a54d39872e09e41c84c4190a230dc37246918d861b1409e8b2f1a72388434886150eda2cac3618b1f0d921b1c4eb86c51646211c35686eb188221445938a570f9630c438484bf1c551a4636186c5027a2cbc3488d399a722c9c36186c90d8e275c3628b23108e026473886531c6934e605c80b7012e026469c46918dd61a445938495188301c404c86c50d8e144409e8b2f1106228c58b8dfd1bc91a4624a86ad0d862c7c3b68b2b1882214452b8c310d8a2c8c3e58709097e1bac4f986c90d8e275c09e8b2f108e220c58581150ba6175c32986910d0e2c5a620cd1b188134e63d98d38827b125409e476982ca0fd209ecb0f027a03743b4876d1656211c04b8095013201c46fa86c50d8e14443059063251a39d66588d949beb1db45958769016a02e46fa86a3162e18ac58d8d8f14ce4404438413d8ed202d405c8df50d462c5c3b68b2b10921ab4587862b027a2bec73a8399073e0e845818aff06f60df41fc8207045a2c6c43a8ea714ce2c8c38e8faf8f061b8a73ac76d165616d43b48df5108e173c24885d1027a2bec05a80b90d462c5c587862b012e025404c8ce51cea275c069860d20c63ebc4388b1b22031e0c7538b22827b1da405a80b91bea1a8c58b8847161e18ac3b68b2b0166051409e8399021221545288ce50b9e12444eb8e758d921b4c73a8b1a9ccb328442a4df58ed237d436386c913ae1b0c7324faf8b2e18843628b230eda2cac3618b1f10921ab405c80b710aa3ab45288a5701ba03ac6588ce518622c0c2d9929110e23b7c29383f9059e1de4593837f0dde08b441b8aff0f9243e438484771c6d3b763cb88709d7718944384df59d4e37d275bc76d165621445288d250d5a31745854ea78d961b44369876913ae399642380991c6b134c715c1150bad37d658d876d16561ab471547698eda2cac3568df51c422c6c3b486cb1c572c8c12f87831cfd1da63b68b2b1bea388458d8653017202dc58f880710a22c9c5288d2519ca224444a8d630f921f6c2178b230ed220dc2e387451c5321241d783908ed310bc42486ad157602a453d87790ed2)))) (q (q (ReplayFast.packedGroup 6 0xa3c146820710e2299c4b292cb25a30cd4075836f259f0ffc966c349160d4b2e57d838b027538960678b1b0e7a02dc0598e24a573194c6864e25845a389293fc3ff10e547c61dd8378a2cf0f34434510f801621327fcc13d162e15fc51b8ff8a1bf1abc95c5003891e0982795c1f504653c9620c888a9e2316f4773c0dd07013b1615887709cf732c46928fbe9caf09241c74e0980423822727c02103fa38260f98ce893af16942d189d69beb18ac3c68fbe895b12a4315885e85f71ac46fa40cf9cf6295c4a38a511a56026404b80951c9e2b1c7928b2b015229ec0678afb073e0bec57f82131c1220fc421924518820da41b6868b059e149c23d83f901ce01ac4728f2b1336257c59784ad0f1a01348f8902a9c13026404b80951c9e2b1c17d8aff042604f458b8e7b14a233946928abb015229ec7048b2f1f9635fc937899711c2395c19d88bb241e2c2a72bca7b01523c945958099012e02547278ac7027a2c5c0678afb073e39ec5288ce51c122cbc6bf8fcb1a4a0bec57f926f11c2265c1098d2b15760db44c980df24fd38267928b2b0132025c04a8e4f158e0bec57f8213019e2bec1cf8e7b14a234ac704868b161d38267928b2b0132025c04a8e4f158e04f417d8061160e104c57f80cf15f60e7c4208f2b24890bee73d8a57186229446728099012e02547278ac7027a2c5c55d80a914f60bec1e783371f8a382472b86af132616547628b2f221e3cb44744ec5875e1c0c05b80b51d8a2254448842f0fa23c442384ec5892a04f458b8097012a01b404c86530caa418c306860b02ce04548dd85d69caf2c7c09e8b171e4a2cac73d82fb1c123f1404c8097012a393c5638337019e2bec1cf8a511a56349436b8abb016e02cc054806f14f60ebc6ec8e570e6a081c11b8b0b164e0db490781df2432037c5fd4e09827a2c5c05b80b30cae358c4488b1f0fae376439a8b2685f7026404b80951c9e2b1c09e8b171cf629644fb8a5119ca02a453d8b071c122cbc7e58d7f05f6023c0488d191bb618bc8b344db931610d217dcf251656026404b80951c9e2b1c09e8b17019e2bec1cf8e7b14a233947048b2f1afe3f2c12e8a5913ee347c52b8c311a562aec0548a7b1dce3b143cb806b11ca30644e48941075e10dc1a482fb1eea0fe458f91471e5a2fe40e386590d0622542c1920909b61364620870d041a0912796c7e71df3224c17c92c09d8b0e7c7624ee79e4a2cac04c8097012a393c563839f165e1e34762ca6307f20bea704c41305f702dc05a83af1c11033e5878e7b14a232c47278f25027a2c5c36b80b7016a02cc037806d0762044409d8cb301ba03fc5858b070042033c25482fb046e0e442de8e57051e10bc3158b1f0e82224c59788a51e593aa619a8ec52161393e7278b0e941710045054e4f9c9e0e9c77c4e4f827a01c40368e4f0ca22cbc58b862b1e4a2cac05b80b5160e0e9c75487c9112610bc2348ced99da2142754cf25165604f458b8f27164e002c55d80b9016e02a404b809514f6026473d8a5114b23aa467289f710e2398c897877916460b4441b865520c616843b8920b200539ee7928e7a9c9f02dc05a84231dce393c2118495001601b41a0894b08a20dec07e80d11099393e5878423092a0ef41a0837b01ba393c7928b2b10a229446588d25247e2c2a795c4951c9d3c96587813d162e3cac58f90df165e3c94315887114ce1c744e78b0b09523efe7df85b2a1bf3cac58f88a121be3cac58f88a119f2026404b809518de2b1c05b80b5076611cc20982f7160d48a61cd91609e574b2c59788a11e5648a444952cba452201c59388ab07664b2605b80b51c1a11c2914c6af027a2c5c05c80b70f921f449148b27165e22ac41c877925722c2a963c4ab1e01482e09e8b17012e025404c86530caa418c905860ca58b14a42918684a5870eac1bc520b8a1a482a960c6af0e154afe1a0907c9e4b1e3459387331e494af63c186b11c721b8c1fc820706f14aee0f98232a4a71e4470752298fa22c9c44e8f2ca43b0a3c14681f3046d482e04a806d241600841588166a417025c03789d702ca0aca8ddc48f09a544663d18882a2031f6440950a3817202dc3bc8783106e1cb458d50598c4e189460c4f79957602a44c44f318ffe1dc2790c02102cd04f609e8b0e9df310dc7bc4ea9817202dc05a8ea8827b04f40598ea49ddb18d443a4ee98c6612942d94ea7872241641ca4e3d8df21bfc14087469c431cbc4324e13885e31fa615c0eb06e1124e3ca8873058e203218bc3af1ee9097e2d48c2a827b04f459588ad243907b66a6928c827b2bec09e8b1b1b2a33946588d25092a124c59780b9016e02d458581ed0ef21e3459388af0d4e367c41c41ed8952380c91f887310e21ba435986b50c660b2c71b413d95f638847538ee91c2622bc5938b0b012a025c04c8e3d03da124c597885514a234ac6728cb11df22b1c09e8a6310ea1e4c31a8eec827b29446728493165e0f5c0758cb1012a025c04c90630b42125455d80a914f6101c1ff8b070c1a182c0b2813d062e21bc3be87930b6e2c8c70790ed0a1a097a18bca5119ca124c59780a914f621c418b863300d627b209ec00b112239c43e48b230ee2143409e431794ae3c3433883170eda197c59181ad1fd93be604a80970132418c2d08495135b002c306884d068626b20f6c493165e) (ReplayFast.packedGroup 6 0x21e40598b0304ce2aec0548097012a29ec04c89ad11221f243f38b0720c6186c720c8750cfe0b3c79a90be960f002c2d08bf11c8126b609e8b17012e025404c86530caa418c2d089ac95ff195430d867a93af2cac09e8b1701662c0c2bf88511a3612544eb8b2f10f21df43c987951db22c8a4ebc0cf1636108c771806c81672cac1a989d7184a2bfc0598b2695ff2cbc0678b1b027a02e405b80970132229441c883d0e761cb47d88801160e104c64040b3965e3094133807100da02cc3e49180816704f458b8c25012e025404c8eeb20c62cbc0368803027a12542d0888b08262c1c7d8889101662bfa612c13d162e1de470b8707164e2c8c2bf8c2493af04f458b8b2b10f22aec0548a7b10a2294452b8d1b19ca3c347e589d7164e15fc3c9879523fa39cc707865911d2315e680910093af04f41a98c5700c22c1c74e8353027a018458388790ef2099c0678b1b001602e405b88370e5a2c7c24a8ea10fb62c8c3b882b113ae3cda750c8790ef204f458b800b012e025404c88911dd6194c83185a10c163cf490587709d3b04f458b800b012e025404c87c91dd6418c712c5a11e6d315e09e8b1710f21de413380cf1636002c05c80b7012e025404c873b106e1f244488eeb092a194c83185a10c1618342448eb695ff002c04b80990ffe1dc4905876e84cf002c0678b1b04ce1be470b8b2718ae2bfc5954c2590a2295c7868c2498af04f458b800b019e2c6c13386f91c2e2c9c2bf870716461de437e849518ae2c7c7128c6f1c5a275c51b822722b5389624a80cf163608844eb8c6f8d6e2c9c3e5813d162e025c04a8099101628d450c875b1ce213a432986552569315e1338c6f18ae002c0678b1b0df2385c38386fd012e026485d81f31e2d31be03780710016033c58d82670df2385c3838c6f0f852c3e2ee83c510d12bfe3bc870716463ef409e8e2d162d1c1e0678b1b0ef21ea47124267819e2c6c0058267164e1ce439d872d16562bfc70b870707320e741d08b0315f60d040888e8b0dfe07cc952470784ce2c9c70b80cf16361ce43968b1f0e762bfc0058097161e2c0c37f822704b61c1c745c34102220eac1c94707819e2c6c0058e170dfe081c57d8b2b0682013409e8b17074e0e4c1c78101085e216452b8a59128e363468f826f1126225409587070cee1392587c267164e385c0678b1b0e721cb439d8b0e9c6f04441d88ea6961f0d4c587813d162e2cac58f885714b2347c5278aff019e2c6c0058097012a01bc04c86ff1d3a08c401281f309a638dc2ca85a120c63bfc30b8b231fee1adc57d8ea9125938de71b8111072e4ae42eb4e37961e04f457d85e101d601347504e17819e2c6c3bc87b31c49099e0678b1b1c2e2cac39e872f163e2c3c71b8a371d162bfc04c8097012a2b1c09e8b170afe4584878804d121e363427284c30fa2099c4488893102606b41778f789d172c7c0678b1b012e0d041d68e8a9c6f385c59580cf16361cbc39e915b1c6e0e6458f80cf1636025c1a08e8b9d1648a4113825b254a3a8c3e8837b1ece4b2271bce171656033c58d873d0e5e456c4d58945121a04f458b8b0f163e2bfc2bf916106820eb4745804d224e129424d9229040e089c139826f254a0c6c11f81011c6e04a2914c34119d238d401092a4a2b7243458790f195fe026404b8095158e48a409e916101d601340948101076632cc0308b069c2f363c70b4e2590f22cba70bce250ef2385c597877d16461e543c9813d162e15fc70b8b2f1db3125409e8b170016025c04a80991ce6194c32a90630b42182c306850d1d6f3adc4264e73827a2c5c8fe89f3157602a453d8d970d06224460c8f351ce5385e09e8803092a033c58d8097013221b40368ee31c2e108c20987ff160e1cc47d8406d892a04f458b8097012a01b404c8071164639c432a865320c61684306860b111614442098e4d8046059a712ca37027a2c5c2bf849510f2202c59787c922b6385e0678b1b0016025c03787a90ee23b8c37f81f508260aca705c73918f921e6587813d162e385c5958879077e3894315800b1c9a299c4e78e0b1099385e6f68e4c9c17033c58d859513ae16dc1138e3a90f33b64587813d162e18ac4388879161e0e6404c8097012a2b1c705922915fd382e0678b1b15362c9c5338965139e04f458b862b016e02d439e8c571c2e2c7c10387d1112610bc8b0846901d638141fc884306dd21e604c8097012a2b1c5958ded027a2c5c587862b1da621e458383f91c1502ce0678b1b016e02cc3988dd89c9b2c3c09e8e4c9db33b64587813d162e18ac6fb4ed98132025c04a8ac71c4a2c3c09e8b170c56002c8788ed91c0943c68789161165543c6587813d162e3ad63158eca9c4b4b3404c8097012a38945958341158e3ad457d886d00de01b41e7842d244202dc05a80b300da0e641a6846901fe493275aceb5161e04f458b862b073e3b2a7fcc3ff15d538961a683411c4a2bfc09e8b17161e18ac0678b1b0016025c04a8099158e3a747458afb01d64b2c7fc86fd093243c47128aff1d162bec5878099012e02545638335259e0a4a7fcc0cf16361ce43978b2716163fe458f52cb873603ac09e8b17066a18ac55d80a914f6273c4b28e050b7a4b447e1903b094a2c2a712cb0f027a2c5c315806d019e2c6c05b80b50166025c04a80990e7a389456380ff0792)) (q (ReplayFast.packedGroup 6 0x1834305815d25e7141403f52f1908e1ddc53b84949fa3106c7e84c0b87520d0493343df87c60f7c19e833f0806100460552ef910e220c3dc90aaa5db1de472d51cf94a233941ff8337242e3b4a82cca5119ca486482c91cf07a71f5c1e951cf88661d5c8e788e924b5416690c8a5119ca1d5c44a8d190cba23a45fc905924b54bae3138c1a855b0ab400e52e9885e3382973c6b717e54b9612b82490e8d20b641686a4a5c7110400e52e18822103c03f52df883a106c03f52dd910e220c20e893ea5b713b460d52259146489296cc437071d4b5e1f59172a5ab1fb43f7801aa4772f1430b8bb88017002c91d52678016499a947c00b251d47a600591e8a44b002c91251f5801647d293bc00b24ed241e0058906802b002c00a50ab801642aa480c00b120124fe005893ea13f002c84f4fd380163f4a848c00b2121416e005905a9adb002c6b64f6d80163db281ac00b206936be0058daea067002c81950238016408a80dc00b2035403e005900ea00f002c8034fef80163fba00ec00b0039006e005801a803f002c00f47b780161eda7b5c00b1ed53da60058f689ef7002c7bd4fb380163eca52fc00b14bd37160058dc49aa3002c6a84db3801636ca52ec00b14b90d9e00583669b6b002c6da4c2180163082629c00b18a5015600580549887002c621407f801601fa60ec00b1839300e0058c02a5a70b3c87f52d1842a316c1678368a59f002c059801b003e007402587289f5f1ac47d752cd85c208da965c00b00aa0a12964c3b5215d4ad636386c914814ac6171837ea3f3002c00f91f8a5531e0c597529f801608b48de86fd0a7a499a940c6a50d5214dc2c8526b80164a02926c0fb077a3ffa91ac62b1cc548be0058c030ee1482e00585a700fe3084280860a9467205c51952018016007c9004c8d80160e4c3938c8d0e4947be0c58ea09fb707047ed51c7898615cc27251bb869a008463583ad01962afa8c5c7750ede0c2c15951818016007400d801f13b9240e3b791810ee523ee47d8902a3031b4c8b9c3090565458600586410c8642ac7e9515b801647a44415139832a0dea65cc00b114232e201cc3c9115600e2289c0a5055e144a287c563091e143a887c0250a120ad2880c00b0a0a01fc31f81570c1943c608a8396a05308848144c079dd6185c2cb87d1180d3a860db8ea0a1a713442c59234a18b1abc70150a38e5a1c9281ec4a909b940ee0ae83f4a04f076c3545025929a383a810c5f50bde069c93550118d622fca7ebc32f08e53eee005883510660cbc2c68f6906ce2232089c11301353ede0de80da9f63156c7eb4fa18b221a827bccc1f16c53cce4038b729e2f09346e74cdf85221d72478c5d90b9d19de2548cde857b096439240e38c56398c5348a1d189a3124530898f1e1a299c38e8a6b0f061ac442f8e3f0dc6202c40684a303c60afc2bb82eb205e2fe44a789b5232622dc15e84f3029a038c87084030cee23c2787c56901693c264568b6a9dff1f6c5b84cad83e632b411c4dc7931e225444885ef05fa15446e34efd84b20ecc1c74ed9a40e21c275bcb8104262d32754c0790ca13a8e5c3878d17013a8606981669d3b2e54739c4a91e112956005801b14a9385e35786e09bcf3edc5d08621175d30362cc820d1819164e2c986130c16062c29b86508b27156c29685929b9712ec309860b0316372629d86509aef471c75e4d43849a0e3a65ec00b003a007c00d8a46991b06f46214c7b861e02ca637c1170ba102ce00580b283e30d4c0f84481907e1202062c3530189015e12e80568cf30e6c33c4b2b8b2e2caa030c35300c113ee36884fa984b1d2c80847fb8f0e47ba3fcc34d1b9119363fc80a50ff51926324807b0c992f9e2039172818b09740624b2f8d5e379a547c02f151d2a7e0178a9e96570cdc7d042f786a60bda593c02f20752c8e02090c489f713ec9584b1f866e2f9a58dc39d24892c5e056903c96172a948694b078d624aa2581c56d20412bee4238fba95771fcc8c54ab781622ada4ebc0431b9526b6367902690f31b4c94f4707875e48ba0f7c2c303dd1256183913887d3158c8dd426783ea32f209ec6cb1e1d033e005801d0036007c4fd40b98016006c00f801d15b502de5af825117ad02d60058d428167007481240a99226275204cc413110d025e10384990e010256706838e80e30fe406e837a8017002c585406f8042089c674406d869e2132005c26700e212d40678b1b012a099c00580b7016a025c0378099004a1224059806d015222ac4508b27165e21e43be8b2317e21dd43ff82b31aee1cbc1a183e90df608c41e484688167099c243848b012a12540678b1b027a2c5c04b80990ef2385c3838b2716461ff42bf908918de2c7a054c2670916443a036c025019e2c6c04a82670016025c0378099015201b45f887ff0e5e219437d83bf19f208c2036c13d162e02540548b270afe033c58d8267090e126404b80990ffa422458f806d09ce43a47fa8f3315f501b6591813d162e2c9c4d58a3700da3d9459740a9819e2c6c05c80b71df902565958c2501662c0c4eb8b27012a229463d409593ae2c9c09e8b1704ce025c04a8099165e02a45918f3d092a26b444886530caa418c2d0860a94f744bc83f49ad90f21f243ed90a3163d02a624a8b2b019e2c6c4eb8b27191a2c7c09e8b1710a229644fb8a5119ca) (q (ReplayFast.packedGroup 6 0xea46c4541597ba2f945e28b9b17ae2f849a88f7d9efa3d92a09cdc307d54eb61a093aca8232dec17b8b66a81f4bdc1bd540d84a21caa740c7831d01502e6cc900ca7c71ab43958f42a7b30d2c1a6809e896f12dc30953bb8a7612f29d2c8a119054e2e45090e8a0730cbc9e944b7831606e40b343eba5724e9425b94070c16183c42383eb0ee92b8e63f8770896f4e9425b86ed27864e2c81c81c11606007c57152b78b424f8a81cd3a5096e1bb49c585bf15c53fae2d48feb00352b8ea0393d9096912de9c584b7274912ee5e793bb17c912de25d93bd207212dc9eb860b160615b495b807d120512de25d8ae3003e184425b884727b301f48c55039862240e448153a5a7b24fa49d254098036159479453e98dda3892794c5a91e514e969d293e8a6a32e245ee8be517c24d445ba53ffa3aa2e0c19b83ff0cfa49fa9fcc8750c562e9c7dc8ba8a7e32eac5ee93f917c94fb63be8e2ca7d34fc49ec938b27fe1ce4397873d27d210f4330866b197a4cb49f653e98dda16849f454038ffa02e29ffd2b927e24f6437a938b2806212c2d385a927fe27745208a49148e01240238a2107fe0cdc1c99259076227f2a03c52f091212d2a02c111022a011c2f0848714f9500e9ec938b0dda4fa2a00cea10c1d4ffe9d683a70a5e36249db860ea7fb2e245ba833707b94fee5c582f716ed4fe65cd8bc517ae38545f053f7868238d41c953f580062a029f9cb850efa2e1a9f8c0a31e7a4ef29f7d3b527db4fac17b8b7b170a2de45c18b871c2a2dfa9f5cb7316de2d945b58b711c2a2d9a643cc8715194fa6426860d0c16035c79e8489013d4f9e75b8b629a4f349c8934eff9dfe2dba9f2c8ab19054f8e335801f00363f529f0ca55022a132c02541a3983e2e145c08b8b17122d345b1878303454f7e5ef87db17b14f7600d8026a7b310bc66a84bb27b2182a9edc3411b414f662d384b8a7af169c2d4809ea7ab3ad45bf4ae3803e006c57184b6a7a7229441c53d19a0a222a9e7c20705094ede06693b6a79b169c2d4809ca7933d5c43953bb97ae201c5f053919eae4f245e8538ba72200949dd938b0d921bd49e6801d02c607043078f3d0a0a12d29e6c34f061a4f2e1558204a7932f7c3bd8be2a78f47545e553bba7224eea9e2cb8916f6496459a53c386220c243b853c196be2e2402b8b74a77f22bc41c53bb804a12e425a86c90dea01ec29793bb277b07040dc860ea777008400e80b502ce0c24308884b04094e860308b8b169a2e049d08b84a7734ed460f8b811706201c5c353b7830e059a9dacc1f17154ece5e893b317c535ce19b8d72a76738c45ef4a7d8b42173a0a0ca7d10a103fe0a08143031a03fa9d8c6b70e154ebe1b3888aa75b4bdc9d5c3a706f14ea66528be2a74f21445ee5383a7062e8a9d2c88b0896220a9d1cf430dca30945b8821316b54e863c18b1aa73f2f748ea8bd6a3db47b45ee539d97961f6c5e45391a5724e429cdcbdd1dca2f5a9ccc3c306f14e5e367884ca03340645a1539597963b945e44f439e862f2c35b8bc8a7272f7c7728bd8a72300942d0860b09fa12d29c7cbdb16ba2f345f081a316e54e3619582e6a717009425c53898826222a9c3c807177d4e161248204a70718ac5de538186f20dfc1e080fca6ff1ac4620537d97c639c45ef537b9de62d429bcc62b1de12a9e29a84b4827b2a9c3e887cd027a27ea915d22b13f14dde03f85051fdd40ee935903aa6eb2f643108bb2a30f01ec03e842ca04f22bc8134e659cca4b022dfc5a70b7d2976453918714b94dce42386c30ba617442b48490a6e3071c33f81ab835604aa3efc2410fbe1c2a852c8af214935de35b8d76a6df0c949b6c43d08e14dae19887350519303662e91b90b7a30342d9536988521eec44252fb80fe4bdc97d416b8b4216940c58dd302d614fc2988878a6cf14ec97b53659ae2173a9b1c33f12594d86424837ca6bf0884628535d84520e029adc8d7009d4d6636187310e4941be0a4906ea0132d245f19009178d4d5e1a5809aa6a74d4c1fb535582220ec41ca5353860e0e5a9a8c3ff1f714d3e1268394a69b04341ca534b8a1a1dba9a4c4cf00953dae2688f6b0882110c98e534798f61c9a5f5c6c317d54d1608b843f072d4cae268843f087a4caa7e6c04d1f994d0e0e28a5913ee1a0a9a0c3af25f14cfe21b83f0a67b09441d78735266d4cee4898f91072d4ce608a9314a66f323418b5335831a0772999c8390ef2380a998c56d03820c4400e532f822a16942eb532d887e02d41a083a7087a29541c9532b803a4c82994c7f70fea2952993c93711c14c96286918a99bf337c1f7532386820ea47ba5321899e134400d804aa63f0d041d492f8a63b4b3c05c8713108e175a98dc2592066175a98cc19501f94a5e271929709cd4c5e1a083a91a854c5636786cd008d4c4e67480fd00f208ca988c3a1009a2164690812894db244c536530f8742013466e530d85b60cca985c22f24ce1bfa984cb7b174a2a2c5a851018cca4402983c30106654c1629f88a1260a11bc2358191079601fc16c83f307de3e240d783510c7a05a2982c53f05be01fc0c58e4907e20bfc1a783330f460ad2981c3c908d611b4195819100fd4c063b9876f04060aca939c7e324e54bfe1d88cb2a5fb1cd48ac52fb81f60dea97cc251072517d631085f4a5ef108420f807ea5eb) (ReplayFast.packedGroup 6 0x19ac1c185f9034617ec329853b097a1bb439794df2a01404e5c994dd17793bc697083f29b5f22846d745f98706068c29d87390979123645588668707404ca6795110706123424394bf0ca6544a1c1cdb52026533c0d185fd0bf2194c29d861507d619843288197070654449be848d090e5104a4f87311e7e52649e093fb1de2525aa20c3f3060e0c2ca7f4383834614ec25e86612026533ca8881a30a7619440cb819100f2123401285f907d6389415b8382a6fb4e449be8def2229404ea678d9f17e13bf61a782a507ed068ea6785a70912182ca209013299e12242468f9703460fac77e548da72254345f14efdaa22194c2449503097a01ec7a2948d1dfa1d0aa89c2591b3a1caaa88c66b0cda007aa86cbdf173a2eb45e8950d178d539ea738bc0a87750ec8068b70a91b1cdca4f543ba01a444c5ad542187de0bfc23553d1865211ba809c1a307d6533c24494410e7222ac25e807b1e8a320c43085c7072109de1d782771b9d20b624385a7004a508213cc82d0d45068ea6784890b4e182ca6784890b4e008ca2081a30c2205c49e841a3a99e12242d38611288212347cb817107d609e40d18023202606146828749287622c4a46543b8cc6007c192943a83470faca6794410b4e12240b8848d1f2e18440118d052026061413c951300ee544439a83a70345544e457866308de0ca400f55118e8a543e198943b875e11a213cc025004612242d38611202601e415b818502e23414329943b04f21cc479f94991ce2525a13cc64d0e8e19ac00f832508d209e4189543b804a008c24485a70c22404c03c82b7030a05c4682866b003e0e0e194846f08d2207418983832875543635887cd1cb9542e5b3821316a1445688a8bdc8647103c1508322aa133b945e5550790de16f2a82c21316bd5106a2094ce8abf157c2b688389f2f169c0b88f9728da007aa81c6532a031cbca4f54ff8e56527aa04c849072d49e66ce93769f270d3c7c94f31aa02181ca758f970ca60f941fb82a9055e01fc0c9927929fe50221f2c35107ca027479854f58ca6537c30394f507e1540630883e70ee953ae1a794eaa9ff06fc06d54fd96b21f6c5ad54fb84920e3c1408204a9f327ec7728a3a9567011c0248ab2a9ef1b2c79b54f586a253ce013813d112153c63768f36988f1df46238fb8a89351245b05403813a027c04d94029cfb294452b8ce514323c3473e54ef8f9a2f8a73ecfb91dbe1df40c0880d0eba1d7c16386bd1cf95306a608ba8a9db28643ae54eb85620fdaa74c6cf1f15533ea6784b8a9cf18ac5d354e58c563c9aa71cf2d18353b3e7678fb8a99f4fa4a6753cba7960072a70c879013e537e3b7946d0ffd53767168bcaa9b73fb45ef54d9813a027c04d922aa9af201c5c054d585ee2db2a69c259071d5346a3892a4a99f532425c4ecda8da3e5c76654c98dea1bb4a6488d8a99b50042e854c9a80e370c37694c8a997177c8d654c980f63d147c554c797ea1b82a62c341075a362442681f9157d530ea378ba4a9832f8c3158bc2a8df51bc5ec4f45909618440b88f44a97f194ca4f54bd8b9e52ee25f8ca8a97337b443a54b79d3652d61d7846aa96715ac26954b1821a2952a57c5a10cc2182a571c29115c552b61a090af245152ae3ed8ca91c3a224402194a985f2154c0d6903ea94f2e245af939f018a2dd2a52c0b314aa0e52a51c5d10ad2134a64ac851192a449aa50c77d1019527ea218890a93b2d143be8b42a9074fd4a41549b970a38745c15499970e0bdc5b95497970a0bdc5b840d381a6011aa4ac9af1479524e60f8b7e99b7168466d549197162dfc3158b7aa91f207440f86a6a91b01dc141846e9f2f142c7cb548b85460c8e19182e69e9f142c7a75489868247c2a43c2dd08595216020870ea90702244f0544f8b42028ca27866d0c1951ee1a5947aa903142c331860aa8ff0f6c0d281508593204c164880a853b0f841ee82f5053951f66428a88a8f70d34a3cc3af15cd23ae0c488ea84ef09dc23454779782296c5df547581d60502a39d06916294f169e28b6295b74c9c10b49ad828205fc78040b9817226b456d54718196011aa37c62b177d51665d19459175951b63b7830b0ee948ae00d8cbd019e0074915546b8ee602941595469843a0812a27c0a10ffe513aa33c0a10ffd51965c38ed316e5518e0b0809aa6af0d349ab54618f1a49faa2fd3a714cd51761148378a8b70dec140837ea8b32ea44038ba4a70f2ef49c38bc2a8af0ffc1f054558ba6032c7ea54538da60ab43b854518da60a9c3ba544f82ae058403f913b013551361c8838f008e094c52a544b8fe60ca49df544984262ddaa23c01b02cd4e9e38e8d1b184a4e9aa22c8932887510c3e887cd17a5510e5ea87db17b5504e1df837a87d70faca0994418b4e123479b543f972e449c5a1543d85521dd2a1dc6ed109950e69e182a9286f1dc43ba850b0ffd50d6610841b206950ce2fd876f0ada1ffaa18cc1f230150be5c48ed316e912de2d380230a1a12daa16c8a11b6550ae5c68ba10d0e2ea2a14c63f00fd0fae95c83eaa84f508c9f9887087d70faca0980230b4e122425b54258d2e15baa0dd41b174d508e7698b731dbe2dc2a0ecb8916ea0ffca0e5421a80a175aa0fc37f06f20eac07e541d97562e245af8b4716ea03ac1cd833713a5506e8ea8ba4a83306540cb837ea82f))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c36486ef29a24d82971c5a1283e3c72378c6f10705495603b873b0bc649545968bd917ca2f7c5b08b77276a0e7433892e310a54956a5385e324aa2c045b18b7116de307c338885125c7295c61894aaa4ab21442f18a5114ae346c6728d2b12f230c49ff8c1f1da649fc338852925c6495457e94ab16b549561ff8337018a42dc1ce91d51126225468c8c8501122c845749254a7ff295c6188a5119ca346c5468b0516f22e0c5a68b8529361f6c9ff8ca9112212fc2a984c10ca606b459185a10676175c52181010222030c9888b34a5c72d649718bd2a86b0e6c094533f818a4752971c0c527fd49a697a860f10961dac1fa5115881e0b641f74f4f8ca64452798cf0d1ec93c962748a190eb52076217944480ef01dc3758e248ed34b84303c349267d10765ce841b971a18ac5c843e58b1220e203bc1a300ee106c36286ff0bf6181c3b4822507ca3084771841d00fe141479494e087cb1b14170943907ca3b8a3b4c6c50e76207453987708c0f50d4441441b8ed2181ca2180772712308420d8e0d10920fc40b28acb8d921b1ca7c86531d3d232e22192e28ed301dc0d186ff0ed208ac61093888ed31d1c303cdb500ed18161a887688bf73c941178c2085570d241fa42258b4e4fc203bcacb0d8a0aac0d188cb15961b14155807725723d3ca6f850d0c0e18142fd850529d63cc4a7a407795961b1415581a324d201dc2d385a929c2142c3048225056253ac3b893c30ffd08962d385a929c2142c425809d008e27ec01387ff0fa21dc44498a73085e34e203bc1a305562b2c93486c527e2544ca7080770a0a142c15882250ee24bd403f87ff27863922a89c35102ca49e412f861328724f0c282850b00fe546c00d407783464fc404f809d29c227ec01387ff0a0a1f443b88893055229cc21792f500fe50a41408197032201da9f8c50d092e1dbc2b594de95970aac56594bf1092211ca218e9f1c1a49e274fc6c90d8e211ca894acb8556510ca5f8e0d06923a7c15581a31596547c37f822127e2097c52095238b4e1834305815d0a0201fa9f8d42927e12b2e74f82ab0c9a068ca8f8acb044209fc13a952507ee0fbc189816502ba058c1fc807f28f2169ca918da4aa4b0ad49e6884caa4714043058615297154865ef8ebd17c5547e74f81a304561bfa6d2ccbd148e141c6d2551d8efa3b7c3af94c98c2a13a4305527982ca097c8ee83f10c2650a40cb85310ca13a7e15587469597068c37f42aba9920aac362873b03462b2c37f822f0ca61b1466a842f24f2057420b8e9ea5f70ef497d4acb8d8a2b2c6cf8770aa3706f4a8d51f9803647e2a8dc19501b516be3f785aea85318eca1455198bb6409aa64c5a12991545e1f485d6aa2b007c52a906aa7a3142c3f6876ea0e310e49e85053880a41c2155c2ab0ca619848298353079e4e6c4288a5114b2346c67289f7112251cc72087db154a2f645ca8ba5177e365ca378e4721d654069698874a0a74e6c4288a5114b233944fb8891112a51cc17e8eff1c821f6c5728aa517b22e945df88df28de414a720c89511220bf4a398ae915522f7c5cb8ba7178218ac7208e46a9ff1f9c47454c99c4a1b1c36494c9283f4cbca8b4be791d2256418f4a7d8fce1c22155c5a105560e9c78e86ef1af123d61048339047e23d2155d41f0e76178c1558ab116522f5c5d58b5f17362f945ee8b75178a1adc3ed862b086e29f45068a1319ca28644d789f71f96391c43a91d51122376c3c4878b035a2f9c03582e905ea26f471b876324922d1c02884f294fb2f745eb93e91c3a12fc11d8a7d26aa1782155c5a1283e1cec0d182ab2a293e76283801e8557214452c89f714ae30c45288ce50c2a3aa41a4843729fe21d41fc83f1055605947ce54ff956a2cb45e38bad17b22f7c5b08b9d16ee376c3ed8ca91c3a0e748ab88910982196459142ab886e0d242d083f107de0594301950105563e7c71b83970bc20404a7f85ceaa030ad4183809d072e4d5424b810129ff12fca7f8ca92a013aa603e8ea89f3b1b1c364809d1f39545630583e92a29545ea0285d6aa2b175c2e781110bc1544ea02804b0bad543674f83f506120ad2a55d4ab23a95406a808b6ea9ff2e5c5ad8ba729fe2dc2a81c5db03b609e2a6ed0d100fd507ea6e85a1295e0fa412f941f0bad53fea7f8b42aa032d645ca8ba5168253fe0759310a9bb1684a6e85cf02360fa43098165283d537631d92e1086e5402a64c3e909be012aa0fce25280b1b1c3648046a7d32f5c6548bdca7774bdc17343eb8b4e007c0b18612834753fc9dd81a28707068c29d84bd03460fac9f494c90706169c24386430912537430943eb87d6068c29d93e92992121c24485a7070623c43288b138316184a416d0ab283d0fae0d193e9299212241f586430b4e0e0c3098ea116250fae9f494c9090e169c012838303460fac41687470bae173ca02853b0c7e1a6c34c807f065650761d78470905b4fa4a64838303460fac39d853b090e169c2e78615093220b431f86990d2e176ca80807f21a20fe497b87c9112650745bb8b8b018a2d82a0ec8751bda5072a80c63f0d361a6488e807ea9ff4fa4a6484890b4e0e0c0d184870c26062ca6ecea10bad533e5d0857f17193bf634e846e87cb50f415486030a163bf48ee83e507e5510602580470ba94df619792e105cd17e639784bc8707) (ReplayFast.packedGroup 6 0x160c25585230dc152966b1907f112951ee066837ea86f2dfca0ad07f223718d488d53e99f66537295ec3f107de057495e5179a2f2224c17782f904d54ebe3d281a325694d460808126957b1b4455e530b84821f9c96052e58a521b8295ec2a900fd4ad63d285050c761502936cce51a4a1e5c9368e16a4ab010c020870ca4171abc52b8c311e5a223c0d692c10e1201042a9903e9ddb14142a04edd880e3bb274cc62f1db90e0e24c8e9907053cae16a8f2aa2e7391c3158d9705a2540282dc4ab0f2e1b827b2c54f249137f679c884b1bf93d3e5288a571a4a33946188faf184a398c71c8ca91e5a475416585250302419a79ccd2519ca4af2792c4131119136e65485531c3a214c5288d251a561fec71f91d5035a0be4833809320ca136a767d1cd0ec539f61098fae9bfb28646728e63299231226d2c10102552b2e080839290fb2f5470e8bda85734cb41c842b7809a06aa13bc07d261508965c187db170901de15c887c80cb1bc403282770f521b1437f82b7044a01dc6d2822104560a048c58c210a0a3b8c03f818915961f243b891730ff22b9a565c8911126194c217860d0b522b9a43ec22f18423b8a15cc2e10f521b1411390ab0a0a462a13bc2b700ca1bc413b8be11b66229c5e282b9173615fc1d78db317ba2f5c35b8be12886527c4498653085e16843fc92b51f1651ec43e877910f6202c3058f25146921f637f822b1842482c03d93ae857309dc03282b9056e01dc9e042b986820e9c21183790de608bc610888a84ef0adc03b80651b4a36cc4539443288a527c217865305721de449f887b10fa09dc274885114a2295c50c8f0d15961d6c35b8b9517aa396c5df42778c16183c425827695972f6c5e090a710150ae66d986f10572222c213842524162b2c13a92e50dfe51e44238dfd1c512b2e5418ea10c1a212c7b342b99b661904610887f04560cac37f82e70d9238a456582b9014a3ce26d2c2b70e8d2b5e274875a856f36d403241f18c6a18cc70740659b4a0ebc2d08da500ca1b1415b8bd703e22f843e886f11126224421786530ff239f4a3d8ad729f651e273ec6c50a1a4fc42df8c778c26062c84f4065856e2f5c0f88be10fa22f9403b85e317ba36947a78065045a0d041d4837907f23b3c63b406597362f5c5f087d117122ca45789351282a299c33888d327d2527c44992190986019215bc2b7068207c43788da5075239f474fc22d0d8a416c37f4e7da88a527c21786531eca53d2084c109008d36e61a086ff06fa1b1c36494d098ef1684a7a8c77283d36960f887469a0b1bcc3d59266962703ec1c042538eda154c51b88d3195100ce01994a704a650da15bc85100ee07c415b87471b4a1bc436285a1109a0cd4682842f28f614349f88497213e36e4589860a9b7317343839510985b1de46164da58d8a1bc45c58851170e2e0c3e88a5119ca224432985a1109a0d2c1a689dd0b7e4fc430a8db89a0b224c8d8910515c729446728d1b07fe49fc3bc8ae2871752942838ae6856f01dc0f8864d0e8e39f415b825d28860e2c57a8b2d173a2ddc5f1839f169204745e3857f10a2295c78682c9102648647e291fd1eed0e2e03b81f10c9a1d1c73e82b7073221442d094430c9a1bc4528889319ca25e450c842f2846527c3fc86150ca63a7c305860d1b4a34141f481470ef221bc19a834b15ce175c1f086ff0a0e0e2c08b829104fe0c4ca8a4e3d898632a2682c42f1a72045c08a94230c2a18347508d0504ef061413b42b7a886214c449842f14a228646958ce51122194c2d08f65056e1de46d28e3d17393d964248e9f022a34e271ec5a110a6224c219843114ae3c345288a1919ca224432985e31b4a2bd45968be323b61db42bf903e9b4b49fc4398b7316e20f44a8e42b78b4221341a6834b0de21bfc71e8207045609d413f8ae7056e0e5418981171b4a5454a118c650a0e1854a5793ea9cfb510c2f18a8d159a2c145c58b7917062e1c5c28b631cfa0e7c59a811d16fe214464e8f649cfb1df4429889123b6224c2bf857b0aea06b473e82f5207d07c60f892552a271b14a7a54f9813602741d394a4a9eb168478e4acf82b618320f8c07724aa1e8439d86f103e22b3aa1cc8c7139250e2567cb7517122d7c36280c5159e224a571c97b15c60f6a0f8c07724aa1e8436293d10e761bc40f854ab81be2c8aa53c1fb0065520e1ff833707b507c62f1948315ea2cb45ec8b8b16c22e745bb93b503e20e743388853023a29645a48d1f009a224c44a8d190fce40fc0d5cf350355520e2f194a7163a2d645b78b8307fe0cdc1ce8c1f10a619c408e8a5114b22d046728d2b1a3e4964769927f215a14a4a4154a78b421b142f194ab183e19c4330811d29ea529c3e4876f0a1a0fa499785d7022e514c02354f596962cc41ff833724b22d42a53c893018a529c5b254e1873a0e8459954a7886210cc0628b0115922ccc1d0804d10b2224452b903f1b1a529aa55c6c5159e2d8c5a6839d10a6295c6c6894716f22c1456685a11122224c329842f29562dfca708b350222175c1f4946d1c6d538632b81ad073a214c52b8947009a120c4c454ab835a2c1456685e30ce2047459a804d090640fca53cd3309861392241c24109052b3e3e48acea873138c272851f0b094956a1c9254a937100420183d1225a41faa1cc73b074e4ffe1a085a11e3a)) (q (ReplayFast.packedGroup 6 0x21c41fc82cf0f2e2634a299481a8d2055c7a654698da64f4489dd13b003929166928bbf17222a745d08b1515ba2914357926d0952077c7018c5d0f32085c8d5893928b726b447252d594a233945bc8b7b16fe52445c190df25aa21d29ddd4dd055605845288ce5264a194c30a93bb10ea0d1c1fc8281a8b6141403f819505025062a2dc3470b52184c066945a85030a041bd4ee7840e3b9a992c0250da24c929ddc2ab14a2339430a887529ba0d4c0b091a110e24b542018797059e0fe49dd86570cb2263410f83452832514e1a2821f2701263652b8c3113f600ec4e0898d29c54eee5c88a9d17422c5456e8a450952383c0ef90ed1e014b563cb8a5119622de45bd8a8d160a49a625485bd24cb05f49694acf8b522b3a8d0c653034649ac03f94290b4218340c4818502cd44ee3f7945282cf22bc66941618556194c03294dd02ce2f4489d885114a233940328b8117a24e0c0b08ed316d944ee5c08b1915420aec3a58803174621445288ce51fd62db4769927f1dba18cc8a44feb865a01e411492650c2a3a6c1dd88af19a64e141c092d501f90a9e43a88710f2e1a4432b8659054e3b4c2018b6f16022a2456494e2854f2a34153469196fe3b4c5b542a796c62b3458286911705059e03c82ab0ca6059c151cea90b4218343058ea12a2d058675485bf29ba0cb403e8229054e16a430681611fd60a8c9dd42a7a27640ec36982a7068a51a289dc2291d3608748d044b7a1da287a0b3c4b705565374428926900f2194c52781670b521834a408ea102c21c1ca2341678ca616fc03c88af02ce1b4c89d93d1103e1fbc35381d30039059e510809b13ba27ec19b81670d5e24b42ca860c843b087415382e6a4d3194c932c229065a01e403e83bb115e4bdc934938529160e047f580fc896f0aec155874b29ba0974401861524ca51ec6f684b6a8f72ad457a8bd9173a2eb45bb86af09523a144288f01041a294452b859b0b3222ec8768cb11cf6363451188d50b7a1e74075952aa5af013c27344b78c2a0cb43298875115e0fe496b86d10a1a12dc9e8946d08de074c00f52d78c2a0cb4a3d81d30d3a4b549df92d70fda1fbc00e547b865a1854457887507f20ebc23952d583a61a7496a93bea70b0f1c0ed8472a5af27747698a20a4cb37b42f194dd04ba0aac15d867106a64ad4114832d1d36499417386d105464f44934801ea56b2ad457a8b2d17b22e745d68b8b0d5e12a474288511e02294452b884312f230c48d581e103c64b0444785570fce0f8c0d3903ea4cb08a419686531d360b9c15382a3234216a493286130a16006c934c8af03a6334a932c34728f54686022804907760a12155c65300ca0aac3bc87a71f6605744288a511a4a3394559860917a12ace3bc887110e618541fc92688c132f645ce90c51759137e0ae942924d2063c35342ab80ca137c5e894dd0ca60fac0d1885114a23394304938310ea16841fc8ab325ea0aac15882af13f24ad40b286510a0a184a155c2ab0c0a19444fc850510f12ace03e82a9156518265288ce517a20fac9358609285201fc12f92f502ba54a44fc460987d60aa43048ab30c2a097c306948113f2058ca964ab390ea0fe49be8605043a27e2348cfcb29c5137e9c2885114a234946588ce509be2e545d28bd928de12a443a85b30b7a0fe406e9081040e0d943488b6e89bf5374329938510a229446928cb119ca499426f8ab32a6540ee524862b1489182642588470ee21dd43e48609112610bc1fb4ab390a2295c61886af24aa29446928d5719ca32c432983eb20760ac415785a1256a1944282861302ca4b5c5108a49148a28b44e08a471566195c32c8e851e5a35fc10691a0a56b06540ae86130a160fa47db9279808e175a7dbc35124f23edc00d503b8ca60aac32885050ee61dd43f687ef108e184c0b19514855705740cb82aa89bf5374329938510a229446928cb119ca49941f584df2a650fae368850d27a216bc1f544dfa9ba0cc435794dd0ca64e144288a511a4a32c4672926507762844206903b05624ad4282952f0b52137aa97ca2d008a01249e7d3cf1d094ad62068343227201fa81dc34320760fbc282842f18fe1dca81dc343207601fa932cea9065a549c2df92b5172a2e945ec946f16de12a42d9887524ca16f295ac2a900fa1abc95a53858346194ca6e926b2a5e4e14a14807f0b7e097c97a815d13f654a64239530a70b2e945ca8bd909520aa41968c112a52097c9c289faa8d30924a345529855230444288a51196218542d9883f2a5154be0d1865329ba54bca1495338b424bd2a98c2b129d6384c3b8552f8d5e49ac154832d18224ad29c2c6d3043a0d3c9c2552d8da616bc00e52b5a5c24ad4508552b809e148c273552999da4ad61738605040e08747428a2c8507068c141926b8b1a4ad2141d26b04fe0a0c9475527882a0cb4a93526b868649aca93807f285205742df825f07ea0ac40238049198d549e154822905cd4d2e8038a410da24d2aa92c5a102ca0d4493c8cfb07ee19b4157801aa00f1b4c1a79006aa3f225421783a70ff153ee1ec879929f5547643c81651481546ea648e0d16522bc455887c90fce2fe460c816d00fe194489d825f148154063cb905b29f72fd472354dd80ca1d12a68c5e716c553261a1926b2579529e60f8b80a403006c90045838cfe19ec79a88e91386) (q (ReplayFast.packedGroup 6 0x53740b08b9b00ca2f3c5d58be517ae1abc3298283178a540486f879906c126363d39526923f195c32c912f14f6383c471d4ff112518161548605043a2902304d26b00fe52045678a4089b712a43578edd041a383c87689b3125a0cec45984c1123e153c27b43618ca60fac1418bc50cae19642d0951b0a0a547430942ab96e20ffc5c24279845252220b0c16100ca3d0c2f1827915422c645708bc9273a2e4c5e58bd1174621445288a5719ca28646188e1d1952475417c8553098206b44eb903f129e26d43158e4710ea1e2c3c4949b09e63b3a140cd990c1109e603281611e8653742f18279050221445288a57055634946188ab515ea2cb45ec8bdf173a2eb45c586091c3a32a48ea8e85095238fc3c3836085573d0c12e880314a2295c8eb8d25196233946c684db1e86294469291d720b6295c6188ce519620d4c47192d50556195c32c912f246a391c67a8b2115d22f4c3cc94e291c70d4c5288ce51a4a475c7a1825d0ce2238c7d78e391cc60b2c78848e38ce2294469291d71e862e5c7428e03040e0b34905428182c201947a194dd04ba200c4288a5114ae0a046928c31156a2bd45968bd917be2e745d686091c3a32a48ea8e85095238fc3c391a08503294452b8d25196233946c691d70502136e25e84db0c562e5c5b88e031afe2912140ca511a4a475c82d8ce519620f3c1a98281055648d43158e4719ea2c845cb887509524994a8342ab977e2f0454e8b151e9d0a061a98a511a4a0f3c14086350556136e3c1914b1c062c247a78b9485572944692905b0ca650a412f8b2115522e5c7428e03059a238449b821703be548c51d42799e86200c15d82ab04f22ad457a8b2d17b22f7c5ce8bad17163a14254885114a2295c6928c311c7e387465491d506c30be40f0855320ce4314373427985763d0c2f1836110a2294452b8c3104f23d345df8bc1162a238a13cc85114ae30c45288ce505760d4c11492d52416333c897862b04f10d8615d8f4304ba200c2f1867124d221445288a57131a34946588ce5097a36346188a450dc6452c93f887306c22e145bd8acd160a136c5c152698ce20aec2f1822910a2482e1a98f4304ba29446678f1123af2e945d38b0d152a3d3a788ca511a4a3c448a58e0316122e547a78b969e2318d45288d2520b6295c61889790f0621bc5908aa917a62e5c5c28e0f11c2482c7968c5d129a24dc3a88217067a0f6a667cce51962398c74d8b97174e0eec2548f1085570aec7a18653055619c4754885114a2295c6928c31199e3d3455a8af5165a2f645ef8b9d175a387465491d51c7e317425491a185f2078483389d7218b464c4d64f4d897a18ac3188279952a09e2667c25f00f20d0c20a822927010aae2f182ab15ea2cb45ec8bdf10a2295c6188e1d195252a48ea42ab85763d0c12e85e3055621445288a571a4a32c467284bd1b1a263452288730dc6452c370818106b614944c985ab17ef2c344f04a458f061e5c4378b2115522e5c5d384a90c6a22f460c89fd91ae27140279296931b2dbc5b88b0111c7482c8ea44bd9a4a32c46728e6310ea2e5c5d38b7118ba12a41b285bc85570f3c03c86530686105411482ab14a20a0430a825f27010aae03e885307324a3a140c35319623394731887110ea2c845548b97174e1e5c93441618ca601940b08779104a209c3d38fb305022f445d181b910a22fdc5de428182c21e947d987a7104e20943bc82ab00ca537412e816d0ca612f40dc885114a2349467282810c120a9e438927f29210a064288a511a4a452c52b8c3119ca0a9c96a887310e2100420e8279177e43145d042798cae1964315862f174a2b5458694e2837350a435381851e990586155806503722e045e881610346194c5d1885114a233941408b6d066e0ffc76992590c2a4e0c59f926b00fe075c2ed8278850306e41558161264a194c03285a105021834305850500fe055c0ad946913f10a06a6e806510a229446728bd1264a238c9c183bb10ea0fe44c683470501263699289f9043e0e040ca945291c7068c935942900fe520456789f8837305840d182ab0e96537412e880303722ad457a8bd9173a2eb45c586af1d0a21445288a4f1a4a182416682a706a60cdc106947b125a43b42948a1f0f390a9e5d68b9d17b21abc742885114a2349430482cd14ae30c44bc8cb109522e2c5968af5156a1d2c40185e3054e2f1c32b865907c6413c4d690d687c7210c2cd91ab03c2078c960888f0fce0f8c1ed88e302e6475a153cbad173a2f643578e85059a2cb455a874b1006178c338926b256a01fc294816d21ad06e642882ab02c24c9432994dd04ba294452b8ce5186206e44fe82a70c2a52444c68a5718622944672903b0da651a40cc8a450cae44bc315862f174a2b545868a9516ce3cb44748ae39afe383a522ca510bc62efc58a8a45066e482c57142a790ea21c416782a693fb4c940d1865324d650a403f8acf02da19c43298ccf2902294465886531492288451684a907fe540c45e89fc999f295c6188a5119ca178c5b18a8d159a2c145c189dd1afe49b479694691c1e482c0cc8d1911d106e60b082ab0ca653748d093bb037226362d4860d0c16056c97941b986a64b5452893250ca6097452286570cb2263481d85a128d2183430581b9035e141497b8cce931b2944672825d264a0d4c522912f10ea) (ReplayFast.packedGroup 6 0x4e6c0dc816129ba01949ca93931e860cb420e8b9517a62e943c18e00883b3d0c2f18891112a358c3e487db085e2c845748aa9172e2e9c2548851274e29444f98a671a4a10747208e0316e252bc3bc83310c1214b49df432d8c2a4e4c1968b9517a62e9473184a928bd0cb630a8f43112222543ed842f172e2e9c2548851274e29444f98a67097a390419694288707072483f42a38696395a141c349086e4b8495e42818da23e2a0dcc16100ca53741408ab115e22ca45eb8bcf17362f945d586af0952358c1c18b75112222543e4842f03722e242198283178a540431590df1da61e6453382a3139e03b42de4283875e0cc42c188af08e211ac0ec81d303b601fc9f4805505c2162c142824d016506e62178bab17ca2e6c0dc8bc521be1de414141b9885e549433081b92695107625486af1a4a339462e905b1afe3b741068e0f11c226cc87684f713260cec45d84c109090e0e5f28bab17362254217841d2a3e0d0469c8dcf178a4c5c08b82490092437c05986d10ef24f42141d52526950a063a5816100ca537412e88030706152c141828117a22e8c5c08b6d07fe0cdc428925914a22cfc6728ed3023a4e0a140c74b0a961abc4718ab515ea2e745d6828117162ddc74282cd066e2144106947b14a214a44c984b70f39238e3a5897b1ac6238c56a8b0d152a2dec5b38851066e0ffc5288ce51a5625e49368ed314162254373907f129e05fc0ba836f041a0a72471c6af1ac612a47428851005e294452b8a4f1a4a32c4672926d1b1a30c470188b924aa22543cc88e3282a2d8a4bdca9115a22c245bc8b8d16ca21445288ce524da282c76e94a48a972c745528b9517922e945ec8b6f10a2294452b8d25196233946c68d7f1dba224444a82fd07be383c51487e90aaa152c81e43df9ca620fc774428385062f444288a5119ca224444a87c9085e401ca9289f90da2143453b8fef0ede1ddc0ae82af2a222aca141c74b04ba200c3578283156a2bd45968b9d175a0a045bb84a91d0a0854106947b0a521e7450f8a2521da516a141c6af10060f7c4288a5114ae293c52c8d1b1a4a30c44fb8d571e5a49546b19473050628449368ce51962349435784a91d0a380c16688e322e62daa141c28317190f7e2c183df1129238e76e820d1c1e43b4496882586be16e21efc42f25c20d2495e43838e96058403294dd10060e0c1ef8af5165a2f645e88b9d175a0a045c586af1ac63a1442882cd14b227dc44a842f0dce10744df8bc721d61e721efc38302c20194a6e882507be2c745728aa5172a2e945c1885114a2296467289f71416224444a842f05fa10cc20e946f177e42fc43a482586a62a8458c8ae117262e8c4288a5114b2346c67289f7112a10bc20e8bbd21d645ca20ec5830c110f7e1c1835302c21abc20e8d6307be21445288a5714b2346c6928ce524da30c44fb8d5724aa2254a39882517422dec413ca0b14f5209644a926d19ca34943578e030f3245cca1b43df82c22094a6e432d865a0f7a20ec6af06a60584a6e841d104b160c44a842f0c130cc41dd88af25ee11aa2c1c58d275d10765c68b0915a22a444288b9114a2296468d950119ca27dc8b943df8776107c457846a870753744c6816100ca0f7c1c18891112a1f242179007299201ec9bb86d12a4a27ea1efc891112a1f242179007299201ec9bb86d12a4a27e21c1d4dd0706284435783431d0a081c20691f0870705844288b8d16122b44357880314a2295c52c8d25186227dc1c18f2d1ac6225421794c924d60a0e20e85831721058603285e302c22e6c14183df1755137e3fd8bf51afd136e6fe8a0d07d73874449823b085e0f8e1a0838e87bf2f5c5ee87db179e2f943c18b2915e212a486f8677273e30942a981ad13fe40fc63082f91c390a8e707907f11c50a0e0b08be500ca2f3c5eb86af17362eac254828305462dd41ef8d7f0f32531a1efcab115e22ca45c483370d5e0f7c533871d139e24bc7298c5d0b36166410688bb11c218d40768f1287bf2e2419b83ff09521abc43a863307be1b944ff8a09125a25ac2d6836e87bf2ca476e8ab11c1e253448a833707fe12a43a586af15e2178c26d820d139643b4497897b053a069c8b68150854705841418b8917562f94a6e8b9b00ca2f3c5eb8b2915e22ac4329825d0bc60d4c1ef8bc5037205842f194dd04ba01945588af116522f5c5e78b9b17ca2eac1418b8906a60f7c5e2865305464c941f143df89521abca80862b21be1e6448f8a6714c21c744e788d312ee31741ef85b287c7068ca148608854705841418be50ca601e415182bb06a62e24a6e8b9b00ca2f3c5d584a917ae1abc5948af11562194c12e85e31fd6299c530871d139e234c4bb8e5318ba0f7c2d9892f0c6a0cf456d43dfa35616640f081e32582223c2ab83df034e0f8a141c16117562f945cd8065179e2f5c5948af11562194c1418b7514822f141f581b9904a209c3d381b91f650fae26f83ea948312a435786570cb2540431590df14821e64533871d139e3032520c6af1afe3b7470788e90fce18145068ef88c0b12a46928cb118190fae1f581a324d650a403f92f504be05744238a4129d60ac4a3481b3291e1dc226fc3eb29ba0cb4207860486c316f42d980ed1c950a0e0b08bab17ca53745cd8065179e2f5c329898d05061de441288271f66437c26f8bc48507)))) (q (q (ReplayFast.packedGroup 6 0x36bc1b3832b1e2211cc21f81dc8dab377c36a49e3983e2e0a36ac6d500ca37d439f8ba9179a2dcc5ea86af173212a403280330bc61684720904910b603ac7b686151e26274461489e30dc137d60198df51b6a2f526fac0651b4e168436a80330e86046c44e8f6d0c2a37d4a535171a3fe16ca6fac6af183e3de45bd8b4d16f24f9c5bf8b35095219e44218ec693c71de46d7482d89523b1a36acdf50682019401985a11c823e2c42d89e31eda1b543208643184208a44164df580ca00cc3a1889d26d2308497743eb8e7a0eb43758f1c80674ddc8b88b8317b200cc5b783eb174a2f5403294c31da6299c38e89cf1bea489c5e44df59bea2efa019c3eb22e22f54032803317a6510c8ef8bd90efa2efca618a030afe2e526facb95095237d2019c06507d600cc9cd8742a2e34e7c2d0806522e21cf41f589e927df3de403093ef0d8a3044426834b069a2772a0ac46d08e610f419953d9a92a13928b8d17113d201928b8c3eb1e6245c49ec4f319e625304a4688072705503e5d48bcd173253048248b7328ca12a40758a67139e16f29ecc5bf07d64f649d3c5bf0b42182c42683e90da6175c9978046a2e345c430a937707d63cc69c8948d10e24e9c5348bcd17262ef47988bcaa7ff1f445f153e98fa22f329eec0a328cd4f0e36985a10f62175c248856b28d545c6032917107d60edc08d93c2a7b30d2c1a694d8a7873aa473585a1264a18e49e186d329b24cbc1f484910ad6240a9e1c84d27864d5c9ec95149cd714fc3e34db98136027c04e8e6a8dd71bbc3758db8a0fb0d04050843f04b641f29e8c01d27b94e7e032939f0e7a0eb49ff4d5b9ab61c229d7c55b0a5a1642037c34500dd00ce362873d0de20eb41a08f1d1a0a16a42d386ff0066089c0238c6aa73f0fac03285a1273e2f8c5e88bad0fa245c45ce939b272219dc25f88f129194e7e03283eb275e2f345d18b93273e2f2c70a8bbd1b7e46b29ddd471157d4ebe1f58065273e4e448ef93a7900e392c5cc90df17854e7e8b8939b80ca168480283eb0682213436894d9265e04541f484d318d6184c0518275276e505a8b8c3eb0e85391600d91709483081c722491fa9ae2e1a1f5ca4100ca2e0c39f83eb0236307a1f5c3eb00ca1cfc39c891e9483019408d8a4100ca1ce45c583eb0e7e247c60f4a4180ca046c52053958bbe41729c9c39b1d554e062548d5d066a24b44ff89cb18ba3b9c2dc4d5d89520dec1bc80dd040e3572612c1f3009129065208c24a6c70d04996944c9c8316849b185d09483019439c83eb0e7e247c60f8a8d160a2d345bd8acd16fe52445b193e716f21816a7d86af2a0212a4520860518ba3b1c6b189f1141a1c74421867f261622546cb8679033e2c5a612c0650e720fac39f8b81183e019448fc5a111130efc8028341298a213495286d128e10fae03288ab1112019439c83eb17922efc5e98ba5172a2f643c184a909b748d45fa900c87d7222403287391e861cfc26d8b8b17be4f7c5e88b9d175a43a41d98c1f2452081c62e89ff18c20faa26dc0650e72222439f84db184a2a845708b1917962e045de939d183e0ecc7208e470f12391c3c5891f1dc9390653388d307d5309603287390e7e222426d8c25172e2e445bc87831c8e307c53383b30e3a43a491482071f5d309603287390e7e222426d85a11e86200c6128b8515522ba45908b5b1782307ca7d95011a620efc2ee9229040e31745038c2913ee29a448f8e40984b12a43c187db184a19dc4ff8a071852010c25f84c30982318462289af14d2173c70e8c490eba391c2ee81e916aa2a745bf93811679136e5bd8ba717464c5c60f83bf09b522264448064a703449c6cc85178a2e270c2c2537780ca046e2ec85a102364d8e2e783e90f614d2e3ed8b96a62f1f6c5d351ef85b60b842374ef98f7a3be23d8c60b23de184a173c22b05cd17fe61085ff0f62514254fc0ed153d4bd62b38510a5e708b4a0b52e5831201fa96bc52525c94b565b686af16dd4af62b58567092e027a608c5bf1d5231da16ac2d5182131de28685bf18ee4c9295ac22b225149ae2749014a4d30eec74f50158d6e4052932cb0521fd050e0d981bd0285482e1dd940ea3e32f545e494c31e75475e195846884d30a6413451ab8d8a4f420c2c6a7035e0614a2351a1958e0ffc8c05173873a2b0a8b8c01d003e27e28b6d4e717bd39aea23801f1cd545860ec86a69f2f1b442868f96957b169c55e50f78f1e383c543836d21da1b7c2dc4de98faa20146f48bf8953f039454f50c58f1e0d82848c3fb058a3c8a7f5c6af18b62a7c3704f4f914e42427a6cb63073e2cd2788cc2110f60cac2354ef98c82220a0c1c8951a32060a767cc031115278e8b0915a8c731fe415194d8840b01ac4f1863882c30ac4102406582c201943a04e57831a063c1bd4e4b9752201c5d64e01818603c26fec8a5111a11cc0ea8d509b3343b49b188b29aaf12fc6a34d418476399269cc34f07e9333e219889a981b10bc44d4acf86120fc2559c337125929ee3dd84251119291600f917093f74b8421c846e937f349469590f71325263601080fc92f737fc0758d4114a1238e1dd82290509160e58684a91171152e4a789b5239a389a27bc8d725ad12f61af814082c336d40b044b7875e1216151841d8ff251e2196cb7f066e2daa0dcc0b1015a1a120b0c1610372) (ReplayFast.packedGroup 6 0x11c4455841c9d13228444080989bbf0ecc6598117086e1fe49f58349215e16847448d43054602cca3c85070996184c305815d1bbe194429b853b0a7e15bc55e864d11560cc439f883ca8a304441dc9451215d0c9e193824d0519468e5ec91a317a151ee39f8f6c80db1b240364acf959e0fd2a35c84314e918161098604a8d31e0c5b85467822e2952926c87510e645b43c19382a2eb0d3c8ba4e89876e350c92683b71a863a22a2fc0eb025947c68f88bd8a8b72ef45e18b91242a2f02a10cc6b016a33fa798d4bf00651076a2c8f4328423cc4a21841c9b4b36942eb4e898cd619b42e380b31d114936335866d003a49326a1c3490882350aa2bc3b71fe1514e17082389b2704446c95451816a0e4aa27c04700920e4aa26c47108d6063c0ee46818d0221d2a23c6af1ab950de4558c88a8674c0c44054278a164f5c3085421979a2f245de8bd1172638545e553f1a8862262766c5a70a1a3b349f8946d2866372aa0fc07b00f21f0aa07c079045e314a94fc73d07864a7a2fdc6c50f5217ec9f7c6ff03461bea8eed1dd05694fae1a4838ea7b71be43bc8a02a06b12642714ef9a06a3be496f53cb839219fa744c3491d113cce5b78b6d1e662dda9e1cea91cd54ee644a8891085e1f2480353a78e7a46f26d4c6c51b513c466588ce51e22264a9d1cec30d0d4e7e45783290f421fbc41a534f876a4d3a9c3cd3b1799423639f908c8d3f0f2434f80389d8320ec7608834a6fb006c00f937c945b006c00f801d14594df600e8a48a6df03b431685b6a56f03b42db525b8f22085462d48df8fc6237a6fac75724b5377e31e8dde995b32b411b46ed804237d2375c6ed0dd5493633692b6a1e319c4030488191023fca834c421249917d62cb85f481930cec0645033869a43c220bc4172065373645193691ed24bba52ec8a714ba37341b342d1a0d20b4287bc79121ed42fe83490be8d3f22bc34f4fb782ca3eda240c0430901035e1d380d69bbf22846ef43eb9e7e0faa9b1c5a129994cbe36b93a2995b292c6564df5869a37d2375c6c30dd54c761d39362a4cb2a349324be7815e2f9a982c43928414b8e1a1950ca457007c91552af94aa4c72440c8812609493603c924ca37f0d0c8df405786a6015a121c6bb0485492603e937ca40f027ca7c51ab869e4f2a3efc6b70fbd3eee4578fba9ff30cdc7fc40c98b360322811c2592045238e19588e291eb1aec47a51a9908e507a81cc7bb2071460e19b94569cf31b3c73c511f875e4dba872c5db21c940a63649028a21f0e7488f503386824aba604c4571811403e12c90329ecb1b4c8074a7b914a29ea28cc5191ec943d61d393daa0d7029488750198a3249227c0c8a721e9002e172800a9efb0cdc31592071da53dde3d4918284871f54121870a9d7b1f4c5fc4cfb8f4246aa623c0bf0539304636287a90df22b9e1c186fa883b2efc5ea8bd307162e5206acf43132500ce06a88a1006632221c5c77b1cb90e268d4883c82370dac559896081ab00cc65383b3023600cc43280d5244e21a42ee80550682035c95285c925c5035e116948908c20a3a06ac11b0066219445580d52886035c5c58bd915ea2cb45e38b7717c62e749da8bdf0afe015c1c4944311a628dca4f8fc52432204c16486571eed0e2643485dd00aa168475e93b1097e08eca0f932f0bae0a2c146884d07121ec408b8221064a0e2a06bc11b0066219445580d5288621a42ee8f7d27d6035c54e8add16fe2efc1968bc317820ffc3be86b71f72311c02b8f8114ce0a6414b8295063a24bc8c9895a81af10749c38b8281ab046c0198865115621a42ee80550b421b14608884d18a207dc06a8c2515ce115414693ee81ab168406b80d519f641aa20ec62b00aa4faca21942707fe0cdc5338a69139e2594786901901d60dbc2de820709320bdc449828b0dfa10bc12486c708393df6019811b10ca22ac2d08b7b174a2e845b38b8d07fe3df43628c11109a31440fb834d14913df65d48ba71efa4fe29cdc2991c4d4e1e5c38b851c2a2de2788ce9b1e214dde1169488a4ef1b1478e5227844e49da906c53b0df144e62ef908d879a21aa776c207070128fe4688a3e9c97089c6284383a80e099ea3682670ee9046e08d838298f322b42ef908c94eb0e6c53a469f86620a3414781f3259a08dc23982e30d3d18e6103920c870731e431c8c790706369e9c38bc68c730efc1e493b887070e0c63c8bd9174a2f24a618bd5172a164e256883f18450e0e63c913927720e0c5e893ff0d5e2eb463c85a117c62f44a468b9d1cba372c2c987791b4e16fc3058eed0c72142ca27843d1979369e75493251c1a18e21c1d13918f2392c315891f0bc6369ca0787d115e6201c5338a6914d62a845708b1917262cfc5b689cf1e1a27dc2bf80eb112616f46ed8685059212941c1513998f23cc489c8341274d44e62d0900518f23aa4735932529b20d1c42693c30a62194497b91389c97392c5d1516785c201fa63cc3b3006631e2824c0cd030e03f27b6c5dd22cd3c4619a8843185e0dea720c6af095245c26dcc53f0a6e20f242dcd8d09cd1b563208c2121560b8c44240338066019436a873d0de21684720886110b640d477c8f6d0c86308444082e1225248f437f88490d8e36e46fac11525491b56032811b00ca1b5401985a11b4e390442d8f6d1bbf30843218641076e)) (q (ReplayFast.packedGroup 6 0x383c462806b11fe266c51395b32b6a03bc1ae958d2b1e264aadac00f0182491c25755b39962165c2d98527132212a424d879b2b1a03bc06080bf13261d4c2fa558d996216cc29391b92b1a22caad8c00f017e17d468e854f09e92fd64388bf5222547968d991e4aa5319545dd52cf8d9e54a4a97809f259d2afe55f80cb262556be4e49296ab5b2e845fe85b2ab572ec45dd8783176956a694685b92b4f2e742548bd0ab4b03f40ca888cab47133c8444dbb860a36eaad0c73318f9567e946959d815204b2657c73f195d566e0b992d2ab33195434354d7869e535aa2ed45d00fd565e5bf8b790d0e2e1a929c78f24a503fe08880fe88af3afc22b90aeab2b08bc03f559384261e348d953cb8982130c5fd461d8c3a4f2aac8cde717762f1c30b8bacab1f233c35e879aab1b265c19c879b0d7e264aac5c73710c9562636595878e6e4cda520ca410b711446a4d851085170a34145832b046d5616361891717d610fc62155838d5e39faac0c53f0c9555fe8eb807e849f093c192828ca6bb4bdc9ae807eaafb087c124828aaaf7167c4c95579873e0cec06f836caaef34947d7820d0ff633943588e631c724b5c1ad84071326238486c89e0aaeb108c4508884aae71914855540d90925032ab8cb7d24fe2da2ab7cb891ff22dd2992c6c5213e1bfc1178227231614c403f42d585aa4c92ab6c6c3109955ae33585c5268d552eaa58baa95ef1e9c57b8834aad30b7c172846ea7a3007c9e84cc794aa02cc663556782a20a728dec73123795596148937caac71e243c588e09477007c00d801d1475495e3c99256aac31cdc741555f975a2ea4a678a02aabb1b0c3968722aab712642de55599d5239ae73593249d3b2f5474e8bc8aa9355245c35557970e2e045c594911e4d52a600d94a89beb05440f183e083e31d5c0f88df49bdf4e446f755558d62421aaa9c15107c14a6e3678abea107037494d43c1845a0f041bc47cf8f9e420a9acc25126b155463c0831b1019553e2548140aa9b129460d554b973612a45e74bfd97422ff45de50a38d86428a9bccb7b16fe2e2c5c29379170d55265bd8b7f170239cc5bc554798a608ac03f55458e5e1b0ca524cc7958e331c90055438d961cdc8bb418f88d611c497092f705ca063c21654cfa99e2ea2a2dd45b174155060958af8aa7f2c049088afcaa7b2d843c68b5ca563002c958553b97a235245ec553997b22dbc9108b82aa6f08ac143523d844e48f2a9acbe316e60ffc5c35487a90e2e0aa99c5250a3e19eaa98cbdf0d622f42a97c6cd0d9e0272894c22f225144de4749136a16b42d441b4da5897e13646d24fdf86563f7a748c5711d2154b67fe813aaa57214461b8e16a90f2dbc1ff8bd89e7b11b4a4384709bbf1b0ca4d8f3d0df2507c6ef55298d9a1b3c04d4c138ef6304c4284f0583a23c12a93cbdd179e1e0c5f25525891e4002a91c6cd1099547e1a59396aa3b1c541c9551b8f963dfa8bbc7f722ed545e62890bb046201f425a533784a20edc99b45f9a936123ca5241a3a89a17e40d15313a6262afaa8ac7f70eed01260258049013a531439486cb0ff90e2e358838aaa231ccca1b4e25a89a389436586cf0d9a212421b83b329a6513c0b291dcaa1b028404d835123b937466e8801caa0f0b4c15a45698ad215b439145f98a7a17e28eed1dd07ed0c1618283010e4953fe183830b0e4953ee5e68b4516ba29d45cc54f989a223c2a6ec2a90f4e1dc2a6ccb990f9a2e5aa6bc2a507e953362668496a993169c2d494c4a98f529405a8c430e493ede5678fb6a98b01240258726a987228467c45638ace158c73c54af91420262a54c01f003a49e29a3c7270e460c3c3fe40b9a68e02e2a53cba90f9a2e9aa52c72718f61c8aa4dc5670ac61c8aa47c7250ad61c9a9a5d34b172944e6454873f227151364f48032a86341241fa5421991e2d229e1cbd517b64df635b875ca4573eb43db469f91521cfc34f913900a946061718236a0772e045c18b87100e2e2a7eec18d08e53cc636282a9213e1dd2766c055051d377e44486f90a6601fa2bdc7930af6280a647cb41168a201c59f4a218f1a2cba444c6fd05c61be2302c3cd1fe1107657994648503084c4df4033850236d444488ab21d23dcc20e80330cda19ac1d98c830dda1ffc2e380b32a2228b400e8cbd148a4df490080cf1c8a50841c98c8f1382288401d903b0c09222654d8281883a0a0479846f181d60dba140ccb9083a00cc336866b0b420ecc378828111563dcc87488890ffe460456383370f8d1ffe194843d28991f1e5168a4526fa48048888ac70cf23912140d22b087a1fe46c894d905021b442868ecd27863d1403d80790f8d1bc61d9841d006619b433585a124ee1b14426919f06961ffc6ef86f12862027421e850d157a17347ee4ddf8ffe1684362884d0696467c65c927715360ecc20e80330cd621a485d85c7280e537c3d58ddf087a3f761ca8307061e1dda3ffc5a10d8a21341a5919f19722a6c1d9841d006619ac7f8873d0b8e1c1c3ff8fdd1bbd522e98b8ba4a9032aa45748b21183550165508ae11632306a3e1c53f0f8549e602592789ee70f244558f72a7b71abc72e4ddf8cda19aca888cbd145a2914013903b096a15fc09e93da883b10dc6ef8e8906920ecc85793eb0ff232cc2d08f37280a07fca27825b05020c0418383f71f12) (q (ReplayFast.packedGroup 6 0x3fcc29f8413260610bcae387792b92165c32488a1079218545c88cc117de37846df55c98caa389432488a11fe614fc2098d0d2605571e5df8ce1176550ce97088a1286544561f89115031601faae2c41307dd44de32c913684bf16fc12f809aab872e845cf94cf15fd57061d69227045a0d049528d692b7f170c78e554583da317aa79d2270682362483e92a5026238d283ec6c31b6e1bec29e926690c3218483e54a9840e48a2430c25d07d71774430806f0e5e0d0491492a50dea170c1f55479a60e11c2975ce5703b941f612e8ffd11a60efc69883410dd6115c83e823b07260e3c7b3932d06f20dec11386f528e2168c265901d0b9d41f639783bf0dda1bac5df906128ee1c3c25f9229044e1bd483e809b0b46125c55e85cf0a1219ba949c597251a16cc77480e901c24a4a8b0ca5114ae33949368c3110e621d4796879925d533462d38cd09a730ac469c47e78fce10c444950c9915e4582156c6b92191095600d8255055a1fdc189544f8b9e199c2e995bf0b9d51063e68b42a8730b8c11954318ad25292877c84b21dd1d9636585330a1e1d92a0cc6551721500e5de865517614f462259322a297452c5504d4d9a9a16ea9a3cbe3176e2ea472fd28d0c42397a99fcbb1267b2edcac68b8ea63b10ec1f753158fea1fdc00d52e381f643d2931d2e324c54af69a48723257a4d1a7a3d3490e563d1c05a52e382224c7a957c07f0c960cac9c252798e4a523c3fe526387760d04128931f264643d4995809d022a331c98a80fd0e561fd499e8f6ea4bf16a4903c5a701353d1e0e08f46a40b1b2c00d85f9240948064248345068e500a8fcc7372383228466c409f8f9a2f8204ed32d2645026e04d809f013a006a3b2c7650e4546860ab8610a2231e942c68832a1ef4b8421d846ea17f060487b508384a21cd467e4fd5879617744354fa5975618845dc4e458fe61fc400d4da39202175a6b6c8a706ce11b267ec6cb19f904d609a805486670b4c1994d65875642ba502ca5113222812683cc67217d33be24a8776998f4d64814825117d6310c0de8393099e4d5a3a9c61b107e33944c888710ea617ba65ec73d17d61b0c99b834d06964d22633c89105fa2252589c7330e6e0bda57dc3c71a0d05364a788b7029a0a72563c57f0c36280a549c6c50f52220c37c8a558a7635b2524c8870c8e3f4a523c4a9166d29161bd8f2b286128ee21790ae945b263c93149f99322498a4efc61713bb1a1c4a9cc671ea11efe1a18419110a221c640893f0f7e062ca0c822725c510a649f86f31625033e3c68f98816710a4442403b97261dec5cb401f9f4a2e8a00ec6330f1221c200dc0b30f8e0114900801f003a006c4ee803b085e03149038ac6807700ec0678953112527061b6836902fa0b3c92f49538f92225432992ae850354cc2d94183809a50e201dc01f0036007401d80b313b900ee3e391f9008a480400d801f003a00ec5238953158e0e7442b8a5121e20cdc5228183267e28ea0c1cf81149227e4357828080771f1c8fc801f003a006c4288a4901664c7401d40b394aa02cc09e403b8f8e47e45288ce5158e3b740229201073a25e4695801f003a006c4e0803b13ba468406291cf0306224a4eccd630fca154c387463790820ce419d88bb16462a4c476413d886e3592099cce3183d02e63d486c52381012e4ef85291c1e18dc1668c2a808b0114522801f003a006ca3c842f13b101266ed8b170cfd01163e391f904ba007c00e801b008a51042ed9111009229446ff8cc68093007c022801b003a49e44258595288229242ed9111145a1f1c8fc804b019e01249e883311a4a32c4a27873b13f21abc2548c5d28ea16e41039083158d011602493d106620114722873b289d01163309063145a09743e391f9003e007400d80450bb6444452484a90b2e02e2022ca2d0f8e47e412e801f003a006c0228a551b463f548888595149212a405cd475198d012e02493d1115e0cc400e801f0036012c0228a5501661cd49b58afb01720a241dd88470d8608dca5482e30d1e20f2024ca2d003e007400d880329e6033c09e80490e6227e467788030f8e47e400f801d00364abc93c87fd0b2a1684524890720c612a40998cbca9e71f4400f801d0036224c2179478a89f007c00e801b008a02cc146c3af05191f1e52a80b318d653cc2ec85dd003a007c00d95c100960ecca27884b066a52a4337944d0092551439b87c6a9e7007c00d801d009629542ea86532b8253ca666c73f1999570652a801f003a02cc00d8c6b158e22ac1d98a9b289e27e419a8c891ee61ccc9008a2d019e084c3578a4918ba51344ff90630b2e24b257dcafb0e4d3f9e4528fe693b3007c00e801b112a338432989d90b4249e229ac5350a761a9a085d5a70eb22eea023c10f0216374402355bf8b9a06fca5250cf8f02433aaddd5612b7556f607485b6ab77237432a95b99a1a56de1a083bf257e338cadac257157d56ce1fc9290ab1f185c2cb84a90b6632c44f895989a4f12a42bf8d27242956365cf8baf177656442c954c58e6e0d0498f9339266d52f661894bca067210c1cf836aa0532fac26782510e621b0ca479359206653141a58f712052519a76dcedb10a11f7627787dd0eb5122600581970da21bfc29d848900fe0b5c3ba4c3790ae30dc7d74a2799ca32c42cb929110e216cc167817d0a4e) (ReplayFast.packedGroup 6 0x3f765de8bc10ef62f0a60bc2f716fd227639e86c926bd22068f3859723fd15be5a08bb3177e42645b7437589de4b6a015c89d21d215bc4408b7b06ea58045d196050e7e542c5b38733174a2d445c68b0d152a00ac4018b390736013419b86af20be24b44a18a0d13fe2584139930b0dca42b470f831f094e305a440d6050e7e227421b888123e90dd61d9889d1906583cb02873f2c0243d42118fdd111a390c3768ce9257631ac8dd813106e93d2e19b8930981b30341c8491da08a17ba376c69b1fad15be1d99605113a3d2c44288830ade172632283668adf2274b0283b31e96220c641960f0e661cfc87487ff213a30f429b86ed1d4e171c08b85c900362bbc2b7882108e11bb6b00960500562274874873f07661ccc37683752c1e3d2c7f988830c2a10bc21f891d0f92575c7a1889b280652ac498917119864c5c5fe54aba36a0cb432a8b8f2c062da298bc4a9148e2e3c8f38b649e971ee441483671a4611ca565c32927a52476b07889d110a220c84e84471e9517ce00d810d087e3a9a015d60f113a43a4b0996050e7e5854b0c804d0e66586cb0096171086213c64183b30bb21bb43ff83752c1633a41cd802b042658745868b9f17424c0c2cf859d0be6250c4d48acb04de471c424834906962c8c5bd82b30866226c3e493170f461dc22f9d60f173e2b5458696050e7e5854b00961704260e6c399961b2c32210c41f880310da349469588b50dca0da41b684a70be60b3c0738ff316f6210c41f90d711c2436411f891c95970e6c026890b128626a413791c704762b2ca55561d9086165c33c8baeac372ecc2cb8ba4ac332e3c2cb8b8cac2f2ec42cb8ba2ac2b2d4c2cb8b50ac272ce42cb8b3a99d301f403c864b14f50dd687a83411fba0dd4674561189522e52b07d6050e665132b06c61722e1582e5b4859716cd582605180a1100146d65a683371695036e06d809a9c9346d45b64201831639241f882010569581e5d98b8f1bc22e7ab02c89d1911580e19b8b7b14ea2cd2b00c89d0e721eccb00886508b2221252aca55110558063d98739113a20f443188830d2e36e41c45281861e0c0441a4bff8e6e2ffa4ddc54f053625544dd80930cba1462730ce61146d3e86940807b03223e82affc1db115e11ca811c3411d1604447af90228fff02843ff4d0986820e4468495f983624baa09dc13b1696307c5a6843707320e7cafc8b30abfb534c1c78257056957de41b8461106544565ad878316ad358629f800b222934fe4288d3f1ac104ee5a5839f16620e6409d88af2bee0bdcafc8b4c9a171de468555fb869211a4afd82d307dd57ee1a49307071d04ee59881db169604ecafb847108da0b7498395f705ee4fac5a655f7886e0bdc5a6413b9662076c09d95f71faf3f5c7b455f79662076c9b695f70036162cafd846d085e22543299518abf72cc40ed936d2bee006c2c5813b001657ec217844718fe4efaafdc1971662076cafd8470abef2cc409d81db087e57dc2368471032e57ee16e842d2bf30d24857413b83b64db4afd95f9003610fc086846d08e20b747fe813b03264bfc21655f983b657e2afdc1db26da57dc00d95f98b161aae2ed86aa9faf10947eb455f911a111c2af55f783b610fc6b686452beb1ee4441536d86524db2af9c92d13fe272c62e95f186c616e2af7c1db114a0ef42118cd308e641a41978d511ed257aa523ca47167157b637d87010d8e370c44555eb8846576e453888cab03221cac088848913576c24455e991ba0f14ad2c34108ad392e01286c91c950dd61ba95a4a94712cc03f4fff8e7a3a0a7eec4231aa21eec4148fdd1ffd4276441909d1109515698c80230196528ca2a4eef8d863bbaaf3d59b1e6d0d161a2834701354c9640194cf23b51efe07d83ab06f500563df87a922b6320400a81972649579632a949ea9570e6c0958129038e52aaaf1c8a11fe95786aca8378abbf22b466c5093a24e36344fa95c291b31b143d09092831b0634a0a44898d8a1ea46408883032e01fc170848911b1577639b8f6cabb71ebc4419339987a02e629d80b886a30d4404d4f7584a21cd47ba92f9267232329a6c3b5269957667c9818929d503ce095812d017a03caaebc7ed0fde006a880d10102e15756acd956ca17f37fc5288d2b196203ac1cf87912baa050445e8843217d5756075839f150e1b7cabc83710302488a250c8b709423062ae9c6152191574642395cf8ee2159c3ba559b8b4a168c04d5573875e32ca943c441250d2fbe8ad9573149101c64f989f1139e3394ad480712521042e5f78e25079e0f24a57810b0e7a3d6c6b78a8916022da45b98b7716ca2ccc2cb86550d0e27cc4f889cf19ca16dc7748871252203a4969410b97de52bc1e48e25079e042c5cc8b8f173a2d945c9859706861034067837b14ce03744e795a882174cf4ae5810b0d0e43aca398aad17c6571c4e78a671b2e21c496992908217165c4f989f1139e33944c8810b1ea231d47748871252217c458c959aa67b195499e9402ab9b2e645ce8b93100e2e52ae5cbb72b1a2ec2490c42f124157264e585b693bb2f545ca89dd1791571e5cc8f5117994f6e3438b64a6072e8432a8b9e97df38943248a110792104c7f988a10ef214fc9818cf90c9610bc0c884730662571cae48baf176e1f4444a8b8f17de4f6ca0155c99c4a192450888a119f2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1de414883352bfa510c9e18a1b1a3637fc8578b449d0710dc20980991d0622124a5c4230f7a24fc11681d91ada277c23946d58846252c44281950daa24fc1718c030a7e37143254e89907e21c42d586e09d0714fc236846b03220b7c03f4dcb8846498c44249df86064c3231bc5dd0c6e0ee46604637a4722fa41e5811119662e1c89f8bc321d218dc39e8ffd2b4a307a31bd44d176e19545d48b9917c618842cb8bd5164a2ab45e687432b8e18dc35795010952437c12e89df139e0cf476387991b2e2b6a6d7cffd249d306e0a58c1a9a4f023404787e898a32f6c0b886b12c1a2eda616c3f90d012fa61dc811117d2212c6c1959a97d30ee42ee90cd17da13445f481c1185a2124a284be98ff22fa2616c5dd17da134486681c128a2310c1a5834d1e8d3096995843f0e4e50c41c6931a97eb10842344be9a69217347b84aa38382531a4efcba917d22d1455180eb0e6e1cf45ea944d17322f343578bb70952479c30b8597198637ec7a58779170e3fcc4ef8be297d32ea42888bb70b2e185c2ee8605179a0d4c33895c71396330caee8bd50d5e24b47a58335170e4b2407f8bed219a110c8c74aa3876e0d4c5d48671168a47ec5f194c1173201544ef8bb7289a38945c3953528ca0cdc53389650de2081c63149df95da2ab432a91e71962273c4f88a670cfe4a440e384051a0d22768f38ba88f83375c22a9322846f460411b807d071103f639b83b701f90dde2d085dd021e0dda065c0cb0a235774a2640cba89a032c2d083478e6e0edca8f805501fb318c6eb82db046d032ea2687372b424984065889d2ad6032c07e944d13be183c98c87c10b4e184a07ed44d2b421cdc288834700f603f43e049dfa89a032c82487c10b4e00944ef889d2b421cdc0b88dcb25791f06ad092010f82026a4efd44d0bb249821a3c5010a21032ea2689df00420d1c5f48aa301964c7a5f4d44d0e6e4f4474149df8786513439b822913be0d1c9cc82dd1d99277e03c807d01fa4d7238ac3ad0682547c989884d0e2a46ea0b8d38b02e2190431e8c211b5e22841b382df15de0efc0b8863d27162284015944d19f250b471289de95df11cc23581b315dd2c4e1db927c8bf30944394417182e216a4015944d1c4a50b46d788a11ede221c1b38c3d0c223d1475085f91099277e60f8863970a2dec59a8b7f170e2e045a68d2716f117e61d9951d191105c6a2685f910c605c4012889d0e5e3e2c0fb8c5082e31cbc44e809b299205c430584cf2861218e01585f910c63dbc44581890b42184244ec6cd0d9e026a431c5f9289a38947a288630136169ca914863a89a17e47128f4529d11f061e18be88bf336bc015944d0a66144439787c105ca228444345118bf2549496785108ffb133c80045f98ace1ff497a80a12a5e17e231bc7030ce25644ae6933d1c824e1a2d2cb8f1c2a2ed22d1cd4516f903fe0b7959b10960ee407f8d931ff91146254845081ff17742d283b901fd11463c68bf482df16842d285a32b36212c2ca884713d205bc59e8ba1175e2e445b580eb0c6e2efc8fa8b55073629d45de872f18a230940fa87270b82218c43488a108ba11445e383ef16562dfa31bc9e902de2e845b58b3d01d652ac2d1959b0b2a1c0c4ef889d0c6e369a4efd4ab13d205bc5e187d117422dac59e80eb0b42566c2ca8c1f16fe277cac88bc70b6e273c533889310ea3b7c21783f91f262f024efc4371d1118de5d08bfd177a16e435789cb1bf624b43bc8ff30659092e18c954d224d05be2ca959b0b461684a5589df13d205bc5d4824b0f92529c3e88ba50c6e1854ac888a1203518de5cf93030b2a211ca1589f1132217bc2748c4f25e22dec589872484974c0c448416f8b2a566c2d185a12956277c4f4816f176e2cec5c7824b0c2a5644450901b110e220c5da83670f9a1ef4822424b8b422e3c5db857f16222b6454c85a32b3616544238e05139627446588c611e1a27c433d86850cb2195c0e4819b16a60f2444e824b28062eccb0387d11a06494c86e8812833715fc7028cb113e21a140e4867b0cae19644e88d8d1e1a272c6308b1115b22a641cd8a75009a13948938bb108ee1264252819b134a43cc3e88637101630b483b419b80d6231c3ec82c882df1654acd85a30b4252ac4ef89e91e3e195430b81df25b605bc5608af915022d1459886870afe27cc4f889f5139e2644786936f0b6646e42f7849b094a004c45989bd219e383a0b7c6550c2e03ac8f389cb13aa32c44c7891313e217bc2f881b90cf619fc343854503362bb45ae839b009a04a460f8c67208605ba96dc6170caa2cdc8f38cb113e22e6460f8e712b2e4ee45cb4f1f8caa185c2d1959b0b2a211c1e4889d25b6272c4c785ef09d2092c32a861713ba4e1c4488f1f0fa22e62125d59b0496170493e4f1f8caa185c4ee8de11122527c3bc8f1e93bf077c5808ac915122dcc5998b6916ce2d942bf86170caa1a1c4ef89f313e227d45b689cf13223c342d985b70bde126c25280e901c2004c45989bd1c1e433c44e8b4aa19f433c16487d709e952ae54d93e50b863dcc4f48595076632cc7bc8c1f262d4d7e5aa8a7517794c5e5bd8b3516f22d3453a8b80a5b738142d98a47167d42665a48bad21322e728ffcb6f05ee2e0a8fac84b108e561a856cb3305ee2cd284ccb7716c229d45e8504587162ec2761cec32521) (ReplayFast.packedGroup 6 0x2fa4a6291f50766331c1a34f09ac2a5864893961298572d849878b9c97d72ce459d929116912bae5a9862116a11a8e5a48b6126222e720f6c1ed2521088611092ca8a3f165c30f84a51e010c167de8e5a858f1e843d4804521521ea43d0814517ca2f649d487a10f524ffc022909f03b22eb45f18bbb165a2bd455a816d0ef210bc1828b4910a234ec5288a570cba196c6958f0d1016203418a8d0117f2147c60c831b058a0b1c5b086a316ee0e7c61546a387762fd228fc5970c3e147c7804305885e1e843d493ff213e07645f187790bb6214469d8a570ca63c34405880d0ae20c54351800b1be1051602287a90f423c2485487a9008a3c240a283050f421de4ac8873d1eda21c45338a6914d6273c78689f72b8631dc5f5928d01d62baa784c1451ceb1764a2b4d0b9a762e524a5cb6905ee2df20a2c7a9060a427c3d086c5028a2f649ff93fb1e6e224c21795d92b3505163d48045060a1eac3d08779028a2dcc5b491b116ce317c4498a69085e3c344068891062a19541d98f09031d075e2ca85971e6e2df20a2c045060a1eb484f87ab0f421de40a28ba9174a50445cf8b8d0fa22b1c5d083b3115a07649709414828b1e847fe87a9008a0c1484f87790d8a05144a58cef18be299c53488d31e1a075c17b8ded1a162d3407f8f369bdb18dc5a24d0b8fa2342a0ebcb4103ae3afa685d19b101a0c646858cd11681342e53782f7112622440d684351316024c021948499df2cec668c5df227d252e3bc8045060a1b14075954516a60e6c07f8f3712950516ac8887114ce29a44e78f0d028a03ac9468beb97d62eda0a2d59110e229ac4fb8a691e1a31dc31b814517d72ecc5f58bae98ef2cdc59e87af21cd051653389cf077217740ea8145184303749464beba0da2e3a575d1b11dd62daa4efc1171d4d252e5b48ff916f90c161a083048ff319545d947af967a195459d43058f561b141d68d052b82499a141d3751749097e23989df08d90116a89804483fb10bc23641cfa33e45ec04d404583fa1ea412f87ad0f561de402281cf05062f945c48b7517562d1c1ff833701d62bac1cd8b5f22a6561481442838f521e8412f830527f61b143bc87a904be0a0c0e781fd0e5e0c143fc949116f62d8c59a887101d6299c4e78e050b7a16543d748c9a4fe391c5b347f985060c1460f47afaa3e42f21bbc62b1c090c1612f81fd0d8a1eb439787af2a861f1c2d08f8b0cda31dc9ab425596fe2dac5e38b3d174203ac7fc83990736331c5aa41cf839e01143d0825f2782073c0fe825f0f5a1b1439783770f5e531c3e394ff060a545412a850d2a2d1ebe28587f519de523a0e7c7f903f901163d482830ef201145bb8b6b16ce37b4723404585061ea43d0884f116207f412f87ad213e1eac36287af17162eb49fd833722a62fac48b91770ad601143fc8b492b0a073c1d791cb24b11fe61da8cc68f5f1ea4141877904be37b415341fd8f521e84141825f213e1eac3bc81fd0f5e2f8ca9a94c11db51ebe0b687790ff223244a58b7716d61ebc5b1494b90a2296468f8a571e1a294467282a715ea2f1c5c58bad27fe48647e2880b16920cdc1cf800324b20fec81748c996822dbc1cf95388ff31de43fc8ba517b251bca438eda8ff31fe442788b10ef2329421788c907320f1c60f93d5282123263bc81d5031e11b418a83f924851fe642788b10ef24ffc9fd885114ae3c344068893062a0f1c217818e8f5f2b245448b010b53214469d8a510cae339490c91368b4f37fc5a041fd8f420a0c0fe803317c107f63d0825f0f5a169ca268bd7278216843e8889111260f1c329842f0ff242bc63b935503fa026a2d3c7a90f42097c3d68779289a2eac5f28bd727822dd45a385a10fa203ac44888932ade194c217839918ee12121a8d42922010b6652b8f0d101648644488ab71125056e0ad809a85070a0c2d0917a85071eb4a148283013619842df42838d8a467a12fce2504be0a0c3328663213e05743d6942900360d4432982d886a30d449e6861085071e8412f86530ef20a0c2d38be1178a2eac723862b14d627dc8db45a784be194c44a909f02ba10bc2d383f91191169e685828286a353ac9988c4e85b314343b580f91a1a0fda141c7a90f42097c84f86c517c62f1c5f2865302ba0a0c16c94270c2a38645ce42d982ba0d24943801b1fb6110c0cb83f70ed646847949206850753ac15893310eee1594465425fa13e057412f94eb1a72065c307850b1195097e84f815d19a203e43d687a904be0a0c04d800b032a16a47db428384be4f5c28586130316059403f84fb013503e61a78350804f2f84420833505062dcc2118379040e0b6401388a72bd61de44a587ae804f0a0c5b982d9066a108c1bc82071b4203745f0884117862ea46108a5119623bec30b8bb711161de473f8bcd044e3b8c49f818701f2009c2d3860d1e7e52fa610c85117c11ebe73f8bcc85b32ea419a828316e6368430a80dd17c239d477d428397c20cd419b8b87082610dc52695c5028e3a0c4538bc305060b641698469215e3e2216cc615108630845db8ba90caa34744ed89cf1a364a9a141c335066e2e1c74188a7178629340a384372b8a104c19d833917c2210c5768aad11160b643a587af18060a0c7c982af02aa05645db809b0036195423a8543117626dc6c789db0bee435427a42d985b2)) (q (ReplayFast.packedGroup 6 0x199c33492bd9c8a006c1948834a50f133c26881171ba20452023c4cf09a2011a921d2bd1779472e78d8bcb0f32520278dc78b0f0650120fcc1f9248617fc78d81f923964a1ca939243085e3ff494190231d4a56ac6f385971e0233845fe43e5a5ee111c1f24f1ba4864a1c1a081f907324e443bc85ff1d163e340f98f1b1d1617fc7c681f324020d04963844706f14b1e3a28560a57b1e0c5e052a78f061e6459090d517a54a1e0fc92072721490e8e581f92722445492191baa5072e9c3c18ba2a4cf2e5c3c18b92a39707e49c88b6123962ddc921c39d2a4e481e45590e8a40b10f421f801a85730d0415c5201a65a17fa8e5c1f9272246e47fe91cb2a4e2f7c7529023178e56acac8952910a22eb42cb8a04a39707e45ef8bd9248217fa8dcc8ab11b907e68dc9115236e0e84a93939107360e640fc91bba8d22db28dcc39927222d845a4839b07422ddca9381f9ab4222ac69891b924520d0411992bb03f231ac2e1884ca37356841a0807d275a088c55f92a4a36f2d0c3c18b3ea34322bc97b846d08d607648cfc32f00fd433e86781b70041433e06981b700453d3e08a85d089ef358c3f29282894329bc8b0406996f6023c5c484f7094201a44288a511962349407594750b7a20fc96b406989ee12840478b8910a2295c6c68a511a4a2a345828acd1e9e3c040a080e500d22de2822cc8d071d3d3e27b808f1712214452b8d8d14a232c46928a8d160a2b347598b7889ef023c5c4885114a232c41a980ed135a16f442185970c5a06045be8b7f023a4f12250c08f171221445288d2b1a4a2a3458284a1042a1fec37286e9170a1ab4357879909ed12860478b89151a2c145668e0f094220fc86788ce89432c145468e0f011e2e244288a51159a310410690ed0942050227bc79117062e1c82287eb13d62d32250c35f132501a603485290a42128488984f69d6712a441f8c411c06084c10a820d21da235470785290a4616f427380eb009d33de79a81cc9933339476e4c7d90a2339c76e4af78bb62fb2431c7e51931168e67e8af70929164639a8331255620dc4578fb0895b076c4578afa891b1b74759408f93d212345f4808f095a47d41a3d4c5068d12b65bd8b79011e2e041538b8716fe12345f485a3169a218c67b86cb03ae12b463e408f891a1b0c3978b79054e2e1c5bf857f0b223d3c5c5808f23412ffe2179028811f0a9c5c38b7916f6195404745a3891a2ffc5c0872f0b462de45ff8b81091a1cbc35682a7170e16442bf8f4f1716467c32a91a196fa168416a8b850efa1f34501519f854e2e1c5ff8b8116f22dec246872f0d5a3d3c5c58e71011e2e145be90bd8b420b5602281cf05aa1bea7a7c2a7170e12343978c11170a05c47a74bff97fe2dfc5bd8b790952123435686d70d622e148c0883f054e16448cf85b3139e299c85e8b8b113e2fba8cfc48d16c62fa498b51818e6e4cdc63c834b068246025ffc6ad091a467c5a68737266e05642678bfea33f20fc5bc8cf7854e2e1c5bd8591091a12a42bf85b313a236348938cf698fb05a45c542a7854e3bd424642a78bba176459a8b79233e299c5bd848d0e6631f45b180eb11562dfc0158b8b054e1de48d089d118522a6c5c09235170a1fac9558b4d073601d28d0cb7b0b2212342de8f13093242145c0519f96f612343998c7d16c603ac2c889cf1e262a6c5c041cf8d96073a8c7c49909cd3e8699487728b2316445bd4f4f8f9a463a71dc1f3046133de5f48b348b2316443388617292205a45be45918b22477c5bf4591891a168c39787330e6e2d8c5bf86150bb203fc4568cf7171618845be866129f21a847d085910a5a4d8a67bcf4f27162df42cb93168b47329c5bf408f8c2e1a1c4f989f1139e33944c8808e891b12342d18a9b170d168e2d189e916fd168e2d18b82923f081c71d448da89a2df448f8b7f0caa2dec30b848d1706165c5c086af07662de42548d3b1d8e2e1c10388ab19ee48a49f3491f891a51345be8b8307662dec2cb85d923be33045b18b8b262e1a7c48f448d97060f2c2ee8cc11716123448f45a3a89a168a8c7ceeb16f9460602a80fca2ef08344df8996a2a7076c1d88470a28f4b5c96351018f2208448b150f38b2e3c02873c50323152406acd8e8b1fb60934480408f951a165c30b85b710ea05f42d988710a4e2c141678e0f136624542f885ef017e11e40a7808f034a1d3c44d408f8b2e17c42f795b1029e023c27a50dd8c6a435e0748eaca1ab49b4a7150cf81ca050285ecea310e142a632c90779e6a19fa715c6591c5541b63989585062d289e6588a27251941161ce91130dca4dfc86b82cf228d410e19d80e506d926fe41f8843137d12868ae86e30dc2083425050018d9a1b3ca3847138e2612420d3c1a7035a4ff2563c77d0f9a2b1a7edc5db2199135626a85b29f6f56742db4f8b978e15fc5f1410b8ce2042a7b7d59b28a93d1e01292049b47566c6d14f45909e031276dc62b1db53ca61a293ba8fbb1adc3ee4d938696364a6b2c15f2a191efe1a087be997350cca57416b82d6566a2ffc3411ac90d362ff925e82d332e40b84159869605a204dc1590135054e0a9809a82bf057c04d4115822a026a07ac0f5013503de07b809a82cb059404d40d981b2026a068c0d101350336066809a82d30d3404d40bb8176026a011c02302d1008601081689e3f) (q (ReplayFast.packedGroup 6 0x130483389d7225e152a05acf5724ce030419880b50ca6499c44a842f11221f240608f57115e1de49df8693283902d605a80c124cd03be3c58ee523aa419c65440c180d221b40fc885314ae30c47a185c109ee49546c6894714a2445406091b71eae22bc338884f1b0205dc3bc804d0e8a03bc18a832f065240ac13881e104820aac41987c91122224c38481ad239601649e5903f13120cfcabd42ab859a15c42c6858b224e01fc00d86df02da0664a0240ef818246dc4298a57186201a47a185c109ee296468f8f57115e05dc3bc883d106a20042c687c905d20c444488893035a472c38f91bb074e468205ac0ef03a60764304842f1eae0cc443680c1115e213c2e080691e8636043bc805510a2295c6189255112622548ea87c9273a2c8495593bf00ca16342c595ab00fe006c05a865d0872238c15584a08c133d5c198886d018246dc457884f0b8201a47a181770ef218241cc839f08d646ec1fc92f7081a163439493bf107a1f2403295ab24ce21445288a5719ca30c443a88630fce224c31384332395182607781d903a63d5c19880c1115e19c42e080691e8636040bb8fc10b1a162c03f860900aa006c15d91bb10b20ba45288a5719ca30c492a84f724662c845e58e2f14ae30c40348f4310da170427b9255109e36047ab928100ca56ac8b0924f00694a06198877925020a32927c5c11b0245842198729075e350a919c7831dca47546548b19035a419c81f8fc98c4e3f222e0c0690b813f067ab8331115e213c0348779277e20f442987c900ca29449338ce525b61a8430a94b69c5f0fe4a5a40ef9eae0cc445780ef2839336e30a8e0681df10bc7ab83310ef2224c3e493bf0b164812060d28301de046406086531eae22bc42780690ef20194332866300360ca46ce883481df076c08c8f57115e213c034877901820194077832f100220d4188915281df046406094290bb61a92060d26710da01a44288a5119ca32c47a18d812b564a443108597251a421c780817d01820d7425480ef17962c6447e9562904712a41e585970bbe44e47fe924f01ba16ec4e88c291a624cba3a9c1d3115e208c2c690f68e532e143c18b808e3f101c0738e0702f636b20bbc7970f122f2a034c069099e05643948177022e0e5c12891150e360e4425f8cdb24ce0ecc0ac8117072e08ec1c883991eae1de4436952710ae295c4a38d8d0e3e3d7c8db471f809a09c491984e482ef1c7c3948069099e056426884bf24ce3d5c436900f00360e5c1c782e902024a1c08883990e661cd48db9527222a013442b931114ae29646c68d1f09ca04ac90485231a6605da38fc72900d2133c0ac84d1097e499c7ab886d0e3e403c00d8397071e0ba4080928702220e643998735236e549c88a804d10ae4c4452b8a591b1a347c2728d19112a04ac29181ab02ef05dc8e5471f80d21ca408b8f712b361c7a394d32b00d11a3e73c8115071a1b3439546758cce19a400d45f99cf21ff408a8728838f1cd42fc406999b639e49338f5710da01a40808117022204548db86cd0ffa27ac3958fa30e6644540fc823b070e0e3400d9527009a150c42b8a5714b2251c68f8271025204ac18a81c502ee11c423488af07f2490c70381c70a5219d463391ca80d3336c73c959b1eae1de443685d70ba61a3c9218069085e48143358ce12b5501a63bc8f5719b639e4acd85d70ba61a3c921865310da338c8dd8e2f124256ac034801b1f822124a0683490e4607e4399952721e2215c9d08b850ea629427e0c19919c646ec933886d26823d7c9a28391222a07e48db823b0766549c42b930f14ae296468d8891042636344fb8d971f822f2c633931280d31de47ab8cdb1cf2566c2eb85d30d1e490c4368e2f124256ac30d8ce32376194c933854300d24d041c88397222a07e41d983b10476549c8db8857009a4c3c52c8d1b0426347c4fb8d971796319c9b89313a1823c6a034c849281a05641a4901d093243c40348b809c5f0964a048fa28d1f19a4333868f2896006a66dcf570fe2391408b8cdb248619a471785d72b3648147b84e2f899e05647ab8e45022e1f247174cdb90da3d5c72281170f924c4c77595ab19b638be44987211c5d4c4e08b8159099e336c77595aa8e531ca412c8da2a5eb01549b552f18f061e5c5748b211552209c5c252db90a2346c43695ab1dd6490c2ed9283236e18842cb8f0109524b6a905d20b032a1942490c66d0cd6006a400c8350ac220022e0cbc90f062f4a153cf57054e1ccc2e042a7a50621b4a2695ab0c42585c49091b70ce23d5c1d992671b7e477c01c91bb03f244540758b1f009a16dc15389d51966244c7c852db93b64a0c5e48f432c2e21b4ad58bcb0f121e2c58c8aa115c24b6ca938851210e294452b8cb118624a4c94681eb067a03a438588c50e9e246c81052db94ce21d41fc83b31eae22ac9419617179621b48ea8ee5085e500c23691df0d3e07148dd81f9222a03ac967c04d1f6d4b1e7ab95a1124317741dc939d1122224c3298920a57b1d3c2f751f7915e39148fb92bc8b833d5c3bc88af259e134495e92c70b824a1c38fc4cf2656056438f83968b83074c0cc8f57115e2f2c3c4878b16322a84570886d0b8216842e586a90d4a1634327816d0316383c0e192731c194b3e9678e772b354b3e3bc8f57258e175c08b8e771c8a1ff408a52c7915e) (ReplayFast.packedGroup 6 0x100413244d58bb203340478a67139e29ac4fb95c3183e16dc2d980dd093221741f584d48b8b19542f78aff0d0e54cc23c8545095e315427a41a38bb200cc2e281a3039e3aa416a8e6a84ab17645e182550f1a1df46df8bc10d8a2cac5d780330b4238940d182d4965717645e182550efa2f043c68dbf0d8a2d542ee8b3d17422fd407f8b6b18663cdc1cd8b2b011d2fd62ec8bc304aa1df45e0878d1b7e1b143c987950ef22b7454e8b150bba0d041d6806f2b363cdc0478bf518862efc9529229022a08bc1f586f9096629bc449807f02da41fa621c6c51e6e0eb41a0872f20fa1be41179407184a4afc67f8495022e3e825fac3ad17861f243e89061177e1ff4391811509a20ae212ac5d917862d5406685dd10e2299c4b282550fa234dc5df8c4317ea2eba621cb55167a310c5d042558bb203344388a6712ca2f0c5aa85dd167a2e8412a8bf5175e00cc621ce25011e1c541968b6b18660ffc1cd836a97eb21c453389cf1742165caa285b32b5a037461984990d8a217443084d58df2108484f42558bb22f0c066887114d23c346de8b55101a0c548e48a0314ce234c4e7871d15ba2a7458a85dd167a2e844368bc128b609545d785972a8a152c26a8c3303be32a41a0959b2ada2efa12ac3b30bb2177401985a11c4a1b0c39782550682489c61294f3157a33fc11787c3022e045437c92eb09662fd43284abd87662af4051811705712af61a083b300664bac55e920529a6006a55ec341076638942d080a50cd613442eb8e35261a2af434785670c1e4124750842110b92af61d98e252b6e2fd43978ddf280103362ee85d910da310ca608abd29ce03346f38e25011e2b4c1d98add162a00cc2f18c1f24320d047f68e71085e10cc67f94d3022e006c2a1903e957b17642ee8ad31bce389404780330e2a307a2e2c5a10bb200cc0d185c50fee24842df81ce834716842ec80330346073c2678abc8b8b1b2c2d087250ffa1c8c12b85c5201e518c3064c438bb2379c01995a10bba1ca4569cde70b420d1c01947158d9653d2066c5d91bce168401986150bba0d1c5698c430e2a0eb401983410b420d1cadb932b184a481473b86cd253619ac0664c438c5617742ec8de700661684ad08ba9299e185443686c324ee1cbcab594e71bbe529c3be860f1efe4124579c3f910b92b4e3948de6868f32f41a34a2789461b92066c0cd0c19275e3e68b0691c7108c12f8378919303c40068c4690bb0d04a094823a6220e8c98747d58f221b8a394cc1f0e3f38940474713976e37b48f38b728d2b2f8c93a8bde84f709ec2ec86950c0a3ff4af4469597d209ec1e28b0f0e8618266c9890084f731e434a8737079a17644e680ff054e044457b8fdb0c120fa4329866704f61c4c00d8395085e310c184877727e11a5663c869517d21d0a34acc790bb218147fe80ff272a217408886098d2a17422b9c62711c1155e3ea8ebc89131abc2548cc51e95005600a84888a97188494944a1967603ac5cf42d996e60f3c2b9855716e615cc2508c1f16ea2dcc5b6878d10e6100c5798a0b1e662c045648a8916ce18cc62f8c1916d2168433085cf099e214416c81cf235d12865b6878d16022b24544854b16ea214460f8a510bb634946588b6716ca2ccc70181f1094248fa2a5c5d90a9515ce5338d1b0ae621445ba85d9183d15ce5338d1b169615cc5ba8853183e53842e0cffd1d4915ce89f8c1e8aaf2db43c6808f13d2152e4648b6a8943038446744658c42289a155c6311c0d0a9e3348c6e82ef03047ab886d016a549c45585c100d205dc941944d2b56188415383bf0556490c9338465258e46dc7ac911503f20134250890b128626a44f89371238e18748e58241295209ba250c86d016a549c1539283077e01a4a2695ab0b2e18847a18f1088cb1e0c59087990556490c43680b52a4e0a9c9418069289a56ac2cb862101823d5c45585c11b0205dc2548f5122a2272c4e88cb1139e263c6c689f111823d642f7867b136644542b9805109e90aae43680b52a4e477c153d1bb250621b405a952700d25134ad585970c4203042e08f431eae1de4153911524ce48b4a8442a791561cfc6ce92aa81833d5c43680b52a4e22ac0349283289a56ac32a86210b2e490c15391df24ce46ec34f8823222a29d48db40b5855603042ab85c1016a490c933885114ae30c45288ce5196201a40bb939d1e5a19648e5863110ea05f4789928281830aac0348f430b8202d4921926710a2295c618925514a233940bb870909860304796865911261e0c8e58b21225e2622155c5c124ce214452b8c3100d23d0c43182ab236e02d4921926710a2294467280c1112a10bc978834921610aae0348f430b8202d4921926710a2295c618925514b227dc5288ce51a36213c6c08f570ef20aac3c184a10a9622446cb88950f924a9c21792f11e6a38ac1a48683202e15c403295f7106620dc1f7832f0652119456982b48a97170443680b52486499c4288a5718620aac7968a5913ee1e0c2508b2100d23d0c92a8d1f14a233944278d811eae1de432a86592b564a9c0328631039244bc43a868502fa15c42a587c9106e0cc488a81f91b55152e92a8989112512862e080691e86218a155c0b52486499c060cbcb0f162c644288a571862294450c8ce50b8201a47a18d8102ee218c9ce8e1d19523b948ea8eeb05f2)))) (q (q (ReplayFast.packedGroup 6 0xca08fc19b28861f243fe40d1a886066c36183ad244e0d0466c811f01a2504c225811519c50346a3880d1184a338a067c0cf17d2510a067c7cd019e2f04456819b1911053e2ec886a819f510c78f944303361f243e6845117be5104a5380cf235e1ff40758b5b0736053c03486c322163c540f99516829f55147fc871f1769033e3e694430336015466c83bf019e1f045ad40cf84ba066ca2083bf10d21f342288bdf29b2429c026814f1352363467289f515fe033c5da44d586361e5472c40cf8ce21f342288bdf22da033a0a7c7cd214e5364a2187c9029e139425f9089229a12a4a5344519916066e228819b02e212c42cb94a689632edc3e68bb488a3529c258819b08a246bc42094430e5e453426a94d88aef34946588a410dc913561d68423270112c6a5394430e5e453439b819b02e211448d784b109aa2f6c5748aa916422ed45ad8b97168612a42bb8d251962264c88085b90d661ad407088bb0b6603a430f88e08aef510c39b8b5b172e12c45a1804d0e5e4534254819b02e22ed45ed87c9128626a427384e31012201425f8c5927c608ec13682070846390a26ad4a728861cbc8a68737033605c43e686b1155a2c946f68bb716ba2e644c98c59009a12a44d487870f0a31448b892970c46478a258c6370f9a066c08c88a122a11146a2187370e5e529c22887cd16b645345cb8a7517d22d0a228c63729f5075e1a08d0911c610fc975419ba8861cbc8a6845127221f345cc819b08a21f34a21872f29de4e445038c29135e29a40eb94c110e1075e0eb84510f9a1684a21873716ba2e646f6804d0e5e453433088f1294e12fc8d24451a8861cbc0eb914d27221cdc2288bc1294e12c413d8b4289632e5c2548b5b009a17642d0866111e212fc27189a91a4a46b4a1d4451a8861cbc8a68bdf172e19c4a738bdb0b262e9a0ebd4430e5e4e4439b81d717be2d6c5ed8bcb176a2e5c2588b7109aa11445d344d58c422e9a258cbdb176a2e5c12a91df1781095630d88710caa4e8a0ebd4ef28861cbc9c8914d0f9a2e645db819b185229a443881a38c422ea20cdd00d09522ea208fc7c92b46510a071c0cd0bba513436181711c4a32f412a8033019e12645338a6914d6273c4d58f0d143a27dc0eb811f034500ce06680131c4a033c53589f714d228747868a671356273c38e808f0bb200cc12a886d0bba12c4071872f0d8655ac01986c30e5e38941328ddf1112507c3e18abd0c1e42ec7508f71277a3c82071c1b910da05dc809914b0c32066c5238e2b01c6529caaf40e389522e5c3e680e289633894019886d17522e64a4c8bdb157a3aa43e1826502ee2f34134c4a920190996397908483af3894047886d0932066c0d1cba9293216f406e8abd26ce21720cdc1b9029e38b45688a91171a2cdc71587cd0b6616f441f859b01d21d746ed9219052a09a20a7cb5b214e50fa08fc86d0ef21df49c88b5b214e2e5c5a1872f009a463c37c40cf9c4a023c2ec803310da177443a887107f21de4067942327222af442e83eb0d864a8c37c40cf9c4a16842ec80330d96068a009c0cd00262e7c5db811f1dbe033c5da89f30335047e0098b8f176e2e7c12a8a6914d63c344fb819b27da2ed2067c013176e2e3c5a982550afe177459d804d1356139c24c85d910da572c56c8b11173e03344388edf0ef22ed4362819b0df227d43978f0d176623dc3e88cf304ca34ec60f88930cb22622009c255019a17642ee801309aa033c3d78a47168a2ce43438b3f13e627c456389cf19ca2d0c94688750d8a03741fc885d01fe3cdc85640cf8bba176406682550026033c5ae8ba90caa01340a789cf128a4a3438980dd075a21746c483f9040e4a4453589f7112a19fc217811f1aaa4afa0a7c9f314ce075a067c5dd0bb2033412a801309aa15fc32a8aff13e627c44e789ab19ca264443a88711dbe033c1678793029e1674b0a8597112212c43e887d7132a267468b414f87f200c42f885ef02e611e40a78b0d218d053e2bf91e7251a037442e8b01169601ac02689bd09ca153427a401390da19245cc94192c322e3459b814f002627cc4f889cf19ca479c946887516ca150606e8af280270ecc009414f971a58645cc87c5029d004e33d85770afa15c45488ad109321bf44e791e7251a2d9406e80e1068221741be83f925ee081c9488a61131e17bc27485410ef239c423c86fd0e3a171427a86e3137a1ad400946fd93b6299c76f80cf0b89053e26a8ad1173250645488b092c322e3459b85b3139632c44e7898f13e2299c6cb8d1d0bde19ec715887510e2495c2a28805059e383c44c8915136641fc27a800f029d135626a8b39299e424c5a844d58b2e16cc65889cf13e2299c63b81d790ea21c41678e2b0caa1a1c5768aad1a0d066e06685dd0bb231dc12a81b910da2d4c5db8a9915b22e3cae5857f0d0e1b1432b819b224e26a44d58cb119ca28dc2d988f7226e075a0cdc255019a17742ec8c77176e2e3c2bf8685039221b4ae586c515b22d4c0dc8499094a099407f8b691e6e066c1cd8b270052023a132c3b30d8a03342ee806f07d6566c37c8f370ef221c40478255019a17642ee8a6714d229ac4e789ab13ee06e4ae18cf518ee307c26a85990b3658542cb96191f8a376c5db8ad90afe4864784868507d623a45fc8499094a072437e86f91c1e22dc10387790636) (ReplayFast.packedGroup 6 0x21d40bf927f1e460b7468389790b5a030c1c182c313720f840d285e902a2246447e88c28707030c2d6817f0a5200b446288ff118507be695833707fe0dbc672887502fe00b479182dd03de16b40618383118703c41cf8baa870733941ff887524fe14a46838979066e23e447f8915118a0b0c4dc83e1086617a40a841ef9a560cdc1ff836f19ca21d40bf927f0a5200b479182dd1a0e264c0f7839f01be2bc45e788cf15c507be19b899319ca49fc0bb874b1a560ffc1b7887502fe14a46d7802d1e46334416e8d0712f20d4c1c18bcf15c245241ce82c3137204ec84183e1179202fc35d86b9117e230c48d88ff12aa07bc464d29101e10e0e67283ff10ea05fc93f8529005a341c4bc83371afe265c46288e5123623fc4aa88c9053a18841c14daf99a20ffc6958f2305ba2f841cf8b45066e0dbc672886d10ea037487294c099ff19c44f04cd199ca341c16e8cff1562200c5d581f1129a245476e8cd107fe21d493f89791a560cdc02b8dc11b5e0dba67fccd119ca200c93f878d07ae0ffc7dc887512f236f402b8dc102ea460c67f81e3250a25426e0c02f19ca49fc3c683ff10ea14a41eb8fb91a0e25e419b88c511ca1b6c48d893912aa264c10c8cff018e078ca3f438399ca3b741ff887524fe25e419b85ad01ca264c0a881a5070536f667283ff10ea49fc29483d71f72341c4bc8d2b066e3c8c1b7839f005a05fc46288e5123623fc4aa88c91b5f16b40728993070607be218843303de554a1c1d4831ae60e0c0f74cd199ca0ffc16e880310ea49fc29483d71f72341c4bc8d2b066e178c94886271f4a2a5456a88c511ca238447f895500ae2b0c791836f073e2322561cce507fe21d4313927f0a52341c4bc8337158633423a8c751290533fe1ff833707ba460c17a875099a31b6c4c94aa39a0e33941ff927f10ea189cab185291a0e25e41ff833715462b0c4c94aa38d7e1e2c5514bfb95e22ac45fd4c6594862f5a60dc2dd15622bc46838979290635cc14b81491835318e39d8331075e0a3a551c97921961d545514ac38bd243640f19182954741bc1f046db859a4c9c67f45a38ad22a8a1c1c08d02a10b7667283ff079e0b74a2686db1586168c9448bbd18c61b0c5e18fb924fe2f043bc826507064fba631ca9b1779168e36d8ce528c2318c4558ce50db6518463186d705ba51341ff886d0b461b2c9264c6390da530476945a3866e0ffc69582dd289a2b0c672946118c61b5c36d83ff10da0f3c93f924d0ef21fac2d14ac38db60b74a268ce507fe21b41e78ba124fe1de456186d728c249345d486cb0fd622ac39985a38b461dc2561cce507fe49fc3bc944d1a560f3c5d182650e5e1b0c37d82071e460e6471088ab07064fe236dc2dd289a22b456186db21162e8a36dcac305ba51346958ce506a61b5ca308ba90e6631e434f8b390db60e6c5a84ac385ba51346728ac328c234ac1d988ad066e0ffc4328c638e661cdc6f6829316b92b0e45682dd289a34ac1d98e2106a62b0c399873729a92b0e4568e2107fe0cdc63c8b3f0de20a4c02a820718c62d5a16ecce51b7e0ecc16e46db87fe0cdc1b58c6506a62b0c871950a85bb33946688daf115a0ffc7108dbd28c241cc67283ff17520b745568aed0c421b6a6decce525222e8a6d7c8ad1a5633946d783cb18f238843998bb128c22eda6d7cb9f07fe0cdc59d84a105260dac5a983992b1533466958ce507fe0cdc6d78dbd173e2ec46df88ad19a22cec1498ff516a536fe43695911da536f66d78ce507fe0d4c1e78dbd17462a6c4368875282239d4ac84dbd99ca0ffc9484daf99ca0ffc4368daf154a2e945728bb30506586c36dc8770f061e5c3cc8d0712f234ac1ff833720be265c35986db20de0a748e890249b5f33941ff8337100e1abc4c982dd173e2edc6d79615007203347694daf9a563494109908106dd0b76672859717523b4c455859712f234ac1ff886d066e0d4c1e795910bd203341ee8039085e542c57582dd1e460e6c59c4d079a0e2c326c4c49910a6355652b8d8d1171341e6728ed31a5618ac3108b151622341c594944d1aaa03ac6c0cbe915f13556a2680850106020402e805900b60ffc19b836b06de0e646c08af90bbe1b04a0282131aaa2bf26c0d44d07362bf473a8d558196342636591809a0f1884588862b162a0ffc19b9259023a2be267fc6db1b8111ee23d917c8a4b149c2928876998b013489392970a46148443b4c9d8c4e381a644c3f91c0d31be1a08e8b1f1a42ba62ac72d00c9314639a8064988f0d049d54c4390a2302664e881497eb1ad4595c33d12590a1e1288286958f32c48628e7a957b2314470891b117611e48104a41a9a652c41c849958bb6566c15348e382f205f40964889a40a37c2077c78901dd21760ac884c90131e5c6f1905a900b201c3c6937510e11f166d394030f821954a94880717651f0e21795b68f832edc32a8bc28e3f03e442646fd811e19e61ff86808c9351ac33c45c583a643da16ec3cb03b611c4236918705ba01fc0c98dae89730fbc228c4430882006a0eec8a1077e108c08fc46b08e606cc60481dc81a31df47cc40cf81d639a2019c19b019e00cc6458be28067529c0678ded006646bc075886d28861f2406894992a6a4d649c880cb268d03461d994431c4a2a2c009819b10d100cea21819b1ad2034408f94c50972)) (q (ReplayFast.packedGroup 6 0xffc43a8529059a341c707833706a62a8c4c98c1f21da33fa004cce524fe0ffc43a8529016e0b340178d0711c20b7457883370db62b0c0048992811b02dc0178ce524fe0ffc43a8529059a341c0458007011223144b988ff05ba04646958337018a1b6c1d2836b132616b4700408985ba33445f089791a560ffc436833706a60f3c0b6863102ea02245e283dd073222bc0ed842f1e79001e04589791a5633941ff833706a621d406180070c623b740ba808901e20f7409d842f06622b8c5d0400799ca49fc1ff88750a5202dc166802f1a0e25e419b88c511c2239448d893712aa0474030825d0db6264c0038209001200340f183db07c210cc0a84009816e339493f82cd07fe21d42948d07005e23944aa88e1126e231448d8979066e086471c829d018e054404681a50ea1001e003808700122b7410c8c9b1c72559a08ec0b7005e339493f83ff10ea14a41668d07118a246c70780c3011625e419b83530ce222bc0ed80f10db6052c4c9813b15f610bca418d7303c6031c2f489e102a2021c87640c381163344576805704122edc061811d1785030e668886d19ca0ffc43a86712981022e05b802f19a20b7468389791a5633941ff833701162f845768b4500ae49fc43a8209073e49647e18c15059a14a446288e102fe2782045c08b018633946df417f82fe246c49b8e39041d030e0458061016e081c061828780aa318a107c2191f8a37d2061c5e3018633941ff808b10ea49fc05b8cb102ee1d2c9c186df041e18ac45e8b3c841f34ac1ff8b39073e30540bfcce524fe0ffc43a8529016e0b340178cd11a0e25e46958337073e3f0c46288e513c2452448d8955041a0a747e281508187339416e808b07fe21d405b8207206e0dbc061817f16bd07be1d7828681870d4c12e8c1e81170b741ff8337041e022c5a38d2b05262eaa045c2dd041e022c0f78b5f115e0ebc061420f811607bc3388d2b19ca0ffc43a80f1041e02240a5420f915e0d4c1cc80c30275052e19b8d07016e00bc67283ff10ea49fc29486db13260b343388d2b06d616b44f08ad5041103c605b8ce524fe0b341ff88750a5200bc6688d0712f234ac19b91731e8a0e746b9836b0112452416185ad01e1022e33880b7005e33446838d2b19ca0ffc19b814b24fe21d429482cd011645cc7a2839d0112214c8a48d1b0cf9022e16e808b15822cc41048c511675082605b8ce524fe0b341ff88750a5200bc6838ac30ae5022e05b8ce524fe0b341ff88750a5200bc6838d2b066e0e7c92c8fc307062784470808b1585052e05b802f05ba341c4bc8ce51a4a0ffc19b8af1168e0dbc5dc814b16be1cec39a8bcf17362f5c10a820d055a1abc4c98e5321b241bc4a888e1053a189c728414b85ba02dc1b78bb91a0e34ac67283ff066e084c1cd8bcf1f863054396835117362f5c2928625009a21dc291851d0296130c32d87e50ab2269c270414b85ba02dc1b78d2b066e0ffc1098bcf19ca2ee4683839b1f8630541a8862510ee1e24107802f15e208243968bd7055a22ec4a88979053a052c45989c3116e2e6c02685250ce233443738b2317f6520c1758271129226bc662436f98aa3144a828bce86a32bc4017821323c22f3c39682ad17ad07be457858b03de0dbc16e8af10a86028c05b802f19a2341c67283ff24fe21d43bc8529059a0d445dc862720fe306c5ee91492bae084c41c833116bd0dbe2a182dd19ca49fc1a8836e870702dc672927f059a0ffc43a8529005e0b746838d2b066e0e7c7e1885313c2295c90b8c310866031483f84310db64954562873516150dbe05b8ce524fe0b341ff88750a5200bc6838d2b10da0cdc5f5839f24b23f0c4298ad5173e41fc90b43518ef231540328fe102ed07be2c580a3115e19c405b820719ca0ffc1e781ef24fe21d43bc86150ac220cc198832f0fda15b42b3856b02ee4324380807f09660d4430785a11e42034c2eb4351816e339493f82cd07fe21d4294802f1a0e34ac436833717d62bac1cf92591bfe3d147e191cf13c107be05b820705ba34ac1ff8337168e2eac075829306d62d7c1cc83311d9905fe19883af1d99002e0ed800b2bfd03c62f489e081870cc4902847103a6006c02a83268017162c2b0883b1fc6002c51940b79a560cdc1ff836f005a3c8c6688d0712f2339493f88750a5205fc0f786d7018603c44629149123623fc05b839f13261d541ed83e1034a02fc4648150816f0cdc16e80c31a0e334467283ff10ea49fc2948d2b06de00b40f786d702fe03c48a48c650e0636bc791839906a22d1c1cd8b5f016e4bd21a8c11919ca0ffc43a927f0a5234ac19b836f005a05fc68380f1183225bc66881ef0dae45240618f23074a0b0e672927f05ba25e419b8993018a1d54a4140f19a560cdc1ff836f19ca21d40bf927f1e460b744bc82c313720f840d280bf01e218843788151123225c41c18d2b066e0ffc672887512f249fc4dc80f10de218ac3c582bb03de1de46d78f2310da0d4c1ce813b0e76230c59e8b4317d633ec2d0939f06a2006a461c42f095a18ac217861510da56445e08f9702b24b22078cd2b066e0ffc1b7897919ca49fc16183e1017e26e40d2842f10ea05fc6d78f2310da0d4c461839d073e04ec07888f9122a05442f18b39095a5642571c8af22a5230e16e8baa870703141d240c39a560cdc1ff836f19ca) (q (ReplayFast.packedGroup 6 0x6f403b80dd015602b44288a591a3e04b457c8423258506f61cc842306f101de03b86d9165901de0de8af90742011442a8a5119ca016c042805d01060164040948106fe0fe45318fb90ef201dc0bb41bd877a0df2098d02d10a101de8928b24808b01dc5968131008a14bc59480ab0162214452b8f0d1b1a45ac36590510e4606f4592452f815e02c41df95a12bbe21a459282c313e627d44d58f0d102a1de43c68b1904ca0e0e24c88b885872c5406681b885674494103834c853b02bc058834d10a6081c52b86fb1e1a359a022c077165a02bc04280830102017402c80b100b60b0c5928045280a1e3440a8077165a2c0402d805d0102020c0428059008a501410981310d9602bc0558a37146a2514683921104da2c141cc823b291e48149f54045853a04c436582b3008a1bec1c182d7213e1c9420884948a1f302442942b3856601161618b25053a01dc59681310d9602bc058850f0df61f243bc80451622204451a8ce518be2c32287c29d02621b2c37d80450eca1dda159c1310d960e0c159872487070a7409886cb1f8d0ace365813129fe0a740fd82b30552181c1c187f50ece31ec380815f02aa528a1c1c6cb0e460e0c84f809b02aa133400d43838e021dbc243852f02ca143a159c1fb05661eb437d42c3853a0b0c8918b1885870b0c5808077165a04c467e823b0706250c6838b05128e295c21b860720f22ca471283b3115632cc16ec8eb219d0b0e161829d16020214041808100ba016402d9123280a0b5c0988cfd092a04c403b8b2d07f233f411d8383128e295c4a18ce520f22ca47128b1125222c32161c7eb160201dc59681310d960214041808100ba016402d8559280a15cc16e858305860e0a2c1c9431a0e2c142088c1c8ae7016c02e80810106021402c81310ab2501403b8b2d20a233f4625848f047603e41c18b050012250a16ec05b00ba0204041808500b204c42ac94050fd62c0403b8b2d0d960b7411d83831286341c58283f518961dc47d9815d0ec90e0e10980af015609b216ec13119f90a7658086cb04ba0214041808100ba016402d820714e615cca0282350472514c0fb81f305c60b7414e8b2485bb01dc59681310d9602bc058878d07062ca4392948f0f921fdc40787c7146a0b7498e8b048ab31e842ac457384ba29cc09885730b0636a45924583960209745398573040e01dc59681310d9602bc0588383165242ec13290b903ee1de4392948f0f921fdc3e38811146a339416e8873160a0fe498e45738dee1b2ca0387748ab31b2c14ec7eb0ee101de09886cb053a2c647bb87a91526081c37c849911422ca403b855596020e0e1ce834d90a6324c75c4077884601dc7718b110c2a43cc58640778bf601da14ec131053a322c594429d853a2c9436b825d015e02c41a6838310a6295c7868947102a54fc3bc8525884622121c1c3a1073a2be458092e308463f4a1a6c6d70d960974453838307320e841ce8af916024b8c1a0842318063b3c4268379069a3cac32585310ee90e0e4538b15053a2c9436b825d015e02c44298a5714b23c344a389f7102a54fc3bc8423111618540dc429d8262229414e42c3847633f214ec6cb0fd61e8c3b788330a5a0d9c7f34131870604c459489070a4904c61c1813107320a74365825d07420e7457c8b01084643d4834834106f2300c7af8f2b05860bac38b922e8a4b0e0c365852516020d0442685a1084655d445090f52b0206548f44525826214761cd8d8089c32c541f0c85114b227dc0dc83db8c562c321c1cb2d00b601740408083010a016414e9405015602c41c18b2910a22c245868a570952216a1c1c05b00ba0204041808500b20a74a0280af01621ccc592878d102a28dc4d58583161104c6584805b00ba0204041808500b20a74a02825d02620e0ca9f41319612016c02e80810106021402c829d280a02bc0558131047609c41c1c949135e160a1b7c4a9161904c61c18b2916121ccc59286cb015602c40988949128a26bc51b84e5097e0dba0dec7c9233504c61c18b2916123ae410380ab015a02c41a08e43257e0eb463581bd06fa040417584bf09ca26c4489812b15f204c47b38c8287070a7412e80af0156213c4298a57128e3634138823b0e921b2c05580b10fd60d468b5872a853b0a743968b250e5e2ca436580af01560d44580839d10ae295c786894704e208ec1b7cccb23350d463978b090e5a0dbc3978b2907420d4457c436f964a2ca436580af015602c442b8a571e1a251c6c68eb909ce081c24c8d670dfd0d4614e8399068234147af82eb0e32095c12c82c300360df41bd822f081a4bdc15984ff0ee50bae365872b26520e4a161c6cb0e32095c12c80f7003614243b7429d8e3612fc584872d0e5e1b2c594829d07420e7457c8e8b16010a765928b29015e02ac058885714ae3c344a38d8d102a3ae42708779145d08de680831c841f4f7ca9d420990e6316c744840308022fd456d417f801246120bac3412559054687c823f1a8e1554262414ba52a19fa08ec1d30d3a575c9df40f1877a57fa063c129033a04b2061c32b00fd02de0758488811b0f2445583310e7e33347ac828f03e608da045c6c51e6d02262c5902680130b74668800715e2022c05b802f1a0e25e467283ff24fe21d4166852901120234a4181e30012097410991490eaa02dc0178ce524fe) (ReplayFast.packedGroup 6 0x474c8cd40a780ee2ca463980a71602108c055807716520d0475c8207015a0de41bf83ab01ba34bc57c40a98682108c9d540a784ba0d4c0538a5714b2251c6c68d1f13ee3ae4a9f8207114a09740548b1521e22c1477c8b110caa51ca054c077165202a457c80fb01a303ac58640a98f66176c08888b926e644f2053d1d900ef01dc596802b164a0204041805b010a016402e804516161f4403b8b2d00562c9405780b1014e034458080a90a1d0346040808300b6021402c805d008a2c2ca268b1100ee2cb40158b251a8a477c58a40a780ee4e945964077814e2c048ef8077164a0204041805b010a016402e8045161602c458a87d1233628f44fb8aff289a2c42053c077164a0204041805b010a016402e8045161602bc05880a704ba3ff403b8353008a02a4068944d01fe433413d8ebf21662fb2068c90d161202b457c917f161902a648680ab015a177457c8b0d0736517a053ca37014d01de4558045015a01dc5808b0921d22be4586944d01d62c446d680a9251901de022834115364f941df886d23be033458a8b0d289a06e458880718b2e01c2031c3431c864afc0f9825b014a0c1c25c4045878a2c0403b805b010a0174041805901020114a40825d01a22ca40828b2504da50140318b2d024a07dc11a426d820a2c941e28b0101a22ca403b884b109209b43d98b2d02fe3cdc582426d820a2c940688b2904da0aca082c3c516020344594826d00ee212402d808500ba020c02c8081008a520405780b1020a214c1a68a57040e3c346c68815232a22e2068c3c5160209b403b884900b6021402e808300b202040229481015e02c4a888b250066041439780d11d72081c6db86fb09321de445c9495101d119e4559072878b0d0403b426d80ee09b403b829d0a3a2ca214ec39d04db0d04580407780b6021402e808300b202040229481015e02c403b8207078a5014358826d164a1dec3718d25146a0a72136c26d165201dc103855508ce2cb41e2826d165201dc103834d07422be487a8db52bde03745888b15161a14be42886170b2e37ca233c05b00ba0204041808500b20f14a02826d165201dc10380451d025202136c04500b601740408083010a01641e2940500ee081c136805b010a017404180590102520405780b11d72250c4a28d25146e3ebc596802b164a00cc3bd880e84db016c042805d01060164040804529020f14a0286b100ee081c05780b104da1ccc59280330ef63984407426d8732016c02e80810106021402c83c5280a01dc1038045290221944568b1504da250c4a48d2513ee51cc7d78b2d02e21954588426d87320f1403b820704ba02bc055826d0476119c36786cd046a3ca4635446780b601740408083010a01641e2940500ee081c0229481015602c43938725097e1f248a280af016226a44d58d25146e3ebc4098b2d00562c921e2c077040e011405780ab01621b0c58483c516521cbc2338b2500660344136823b0e4e12fc9ec919a8a1f28dc4094467878a2ca43978c69078a2ca4ad08b0100562cb458480ad1dea0b0c2ee89f3161a2be4486917e878b01dc103805b010a0174041805901020114a4080af01560f1459287cd233628dc4a28eb904da3fb41cc8f18878b01dc103834d0e5a01dc3618399073a0e845808af9045e089c7af92fb1c8a37543da87232bee1be41bd848701ed0e0e8f7823081a328fc8cd407780b6021402e808300b20204022948100ee2c040688b2907062cb403183c51631018e1ce82131cfa018c75c43c580b6021402e808300b20204022948101a22ca403b8b01073a0e0c59683c5164a1cb46db80d1165201dc580839d1b110f1605780b10efa143a1c1c07716020344594839d00b6021402e808300b202040229481015e02c40928b25020a1b0c4298a571e1a363445c84990dfe1de414ec7cd101d04961ce805b010a0174041805901024674a0282130699041604280830102017402c805b280a48440318ef281a30344596802b164a011403b8b0100b6021402e808300b20204a40829d146e1c744d58ef316321cbc1c18db681a3011403b8b0100b6021402e808300b20204a4080ab015a049428e8105162a034439988ab1faa2be458680eb0c5604b4536887081a3011402d808500ba020c02c8081290202bc0588b250066204451a8ce51a0e03441e2410580b6021402e808300b202040229481024a147405780b108ce2c940198811146e1c7477981051631119e39980ab015a31e457c8b0d01d604b44858cb11a0e4a341e2cb051c4a2c42092c0850106020402e80590ef23c6c361904680ef01dc594846700ee2ca40228125053a5684592429d900600cc8cd4125853a2be406e80771652016c042805d010601640408045290202ac0568a37146a2434672812d024a0e64080837919c60fe4211844b165a388471c9404853b011403b8b2900b6021402e808300b20204a4080af01620f14ad08b09161a2c940198813146e1c7490a8b190e5e41f2098c3a11a5a03ee05580ad074204b203bc05b00ba0204041808500b203eca0280450a5e2cb403b948110a204c452c83f91a3e0de406e80ab015a0e6409683ab15f103ee2978b2d00ee037402d808500ba020c02c8081008a520405580ad0d8615cc83e839910aa0a7452c8b251a3e314c09680fb15f115ce05780b10e5a2c943be8c428a5f))))) (q (q (q (ReplayFast.packedGroup 6 0x31545688ad90caa186c4288ee514a2296468d8ce513ee365c438887521820b3c8a4430782462bc4020803d0086214452b8d8d1862138c38884991b522ba2161c22d29120eec39d822d06620a3c913842118a61b1c9b080f700a90ace3638f1c853b1abc7c341b99a8e2b820a6c04100863bda091c123115a2b72091c7030246513456c41238caa34ec068c8ab15d902e61a0825126460ea498f8c8d20020dea057c2b10552057c0aa850300fd021605780850f46229444287eb0f461b2c3b788a5187a0d9a057c7a3114a14940158bcf1106320454983670e7614c405c408580561e8c4528b9b110a00ac4528bab09522f5c35787a30a4a2dd44018413171236d419b80830b2e02bc0428331125a2d7c4ff8a52815f00ac2098b8910060d9c6da8083114a2eac2cb87a30a4a2dd419b84a917ae1abc2c6923b22e10216005802b08262e2440183671b6a020c4528bab0b2e1e8c2928b75066e14541fc8bd709521abc3a58ab115e24f4c3e4905f125a211450689ff12fe218c384870b0dca13040f0821520de053437383dc81072edc0158bb881033b042ae883a80bb26f427a405b9da60ffc53389650de1016634f808c808b0d24ac440398c664132005c00b16520204041805b010a016402e80d11616011457e8123165a02bc2ec8e75007250144038b24815f048c596804515fa002c59483c9015e2c9439f88ab1faa3fd402a808c815f2c540058b290102020c02d808500b201740688b0b008a2bf405788070fa22c647f88b09058628e49454123808a2bf40058b2907920214041808100ba016402d802b2bc605a46608b25280a2c3458885d91612563c58a40d1808a2bf40058f1f165102f62098fe6816329446728df910e502b6423959b03e61bea055c58b0035026e3bd91da81131ee41b34077813601fa005c04515fa0ebc0448b01001602ac0568077165a02f442a8b0514b232cc1c28d1f0202550203bc077162a002c0588854817b002c68385b480ef0204041805b010a016402e8077008a2bf41d78cc716160224580800b01a22cb409180bd06922c14003c0070b6902f60228afd01122c0400580ab015a0e44964810115f202f4095412380ee011457e842f240a329459291d50e760cc445785610f422c82068ca5d00ed02f66908dfe80ef016c02e80810106021402c940500ee2c22058ca5914ae048c59289f7015a02c445280bd15f20d3434140bd9a3e0224580800b015602b4068812c81130214041808100ba016402d8b090112501403bc077161902260228afd075202f40448b15045a522405483f9161a2cb4315829c817b002c57c80ad0156011457e80bd16324bcc06e8d2e817b2be41a9800b015602040568059161201dc42b8a591a3e04b409580f3017a23ec0834125845a02a2005c12500162c540dc8b01073e2be41838b2d114a0acc1a6c0850106020402e80590162016c329865516222c3408885a11b66175ca0284bf1612361c81e430783722c041cf8af900162c541cc8b0d070a18ac58283ff05390ace05680b1141e1a0a14ec0ad01623fa443a41bd80aa375a0dcc04515fa0e6400581bd053a2cb458a83db001606e458a429d866243d421188a524ba11cc21f9334837b002c58a804515fa0cc41cc834107c22cb4054842325c6229492e82291aa2481497d8589037906e650781b8837b213c0228afd107220f43e48c511dd62c42082ccd50d4d002e1cc80af0162002c57c839f160204140de8b251f7a204a136c7bd2bd507de3be951a837b04140228afd037a2cb40fb8851018322bc1988a5119ca224c448842f1afa468423581d307f2575c43980c1046b1cec6a941f7915e011457e81bd165a0cc4082885114a23394449842f234211ac2c683f91ab220e2082c04515fa041459287c916120d0405580850106020402e80590162016c4288a571b1a22e42728499097e071c58587db16423a7c1b79404837b22bc19880a9084608a472a8f6903b23544af541059b0e0412005c00b024b2c944288a5702473c346c6919b020b1f240228afd015602c43e687d116422c7412886cb06a103ee36582510e562a2c18b82a3014f400c0ac400b87320224580884f008a2bf404280830102017402c805b066222bc25695ff085e10dc90283f9160a002c19b873b0e6a3144428940516162c4452886af12f2417c1ee85ed11290226022860915f901de42884a91aa9011603b8b29014e0e8457c839d16020a741cc80810106016c042805900ba0114585825d1d1617fc9008c6f085e07cc0de8b2d112a224c32987d109c22c942ed8088814f0204041805b010a016402e8045161604143ed8b210f9202bc0558077165203ec0538b2d10a6295c4a382710476097409183a7160254fc0bf87a10d8a2c141a48437200e3dec3b79345072e045415785090035048e0928af9015e02ac03b8b2901f6029c596885314ae251c138823b14b2347c1a68207015a04c4582817f16020d041c783930202048c06e844482630d2496c4125815e02ac03b8b2901f6029c596885314ae251c138823b07623a2c1c28b0102fe2c12082c0771652214c449842f015e02ac52b894704e208ec586935515f202bc05580771652214c52b894704e208ec52c8d1f015a04c409580eb02022c041a0839681f70204041805b010a016402e8045161601dc5948b250fa2) (ReplayFast.packedGroup 6 0x5cea768a34809327cc024405d93223394ac88edf10e221d42f885ef0f2a1e4c0b9847f0a9a01ac02e49159f562e92486c4e1066523fe5e6802b17a123ee2548c5d0dc20b3445c420987ba0cca005c00b041123e60058bfa91db002c8a448e98016415201ec00b007a2b1a472c03d00162af2470c03d00163aca232c03d00161192077c00b01dd237e01e800b24f5155e01e800b0aad16a601e800b0b510dd6005803d06e9092e005803d0495237601e800b13112366005803d21a9233e01e800b1375232601e800b217d231e0059252918b00f400591369187002c01e91e0918300f400593ca8a9700f4005854a917f00f400592228097002c02548bd801600f4abb48bb801627020c1c03d0016060a45cc00b15b507c600581f0898f00f426348b780163ea2459c03d1b31209e005803d104d21de005803d153d219e01e800b1bd10816005820490cb002c01e8fea90b7002c87f4847807a2f9a422c00b007a40fa1b0c00b007a0d8240bc03d001641ba408c03d119d1f9601e800b24e51f1e005803d20b11ef600592d28ecf00f40058dc68ecb002c01e8c068eab00f40058a8e8ea300f455b47278016230238dc00b20cd1bf601e800b12f91b9e01e91928db700f487646d9801643ea34fc00b1dad1a0e01e915c8cfb00f400591688c33002c01e916e8bf700f400586e68bdb00f40058b268bd3002c01e907e8b1300f40058d348b0700f458b4573807a40ba168c03d05a1155601e88be8a3b00f445b450f807a22ea270c03d1165111601e800b17f10f8601e800b11d90f76005803d11d10f6e01e800b118d024e01e800b01250f1600588c486ff002c472406b801601aa1b7c00b11c10d460058c188667002c707430780162c8a17fc00b007a237a16fc03d00163772162cb5916ae201c5ae406980d23b2a13ecfaf04f90a766928ce504fa01a4438427d97a22eb4a9895a70dc909c65dd8bd1175a165cad38ec684df0d1413740b38846505401f80b284df03dc1bd41a385fe0cca0b8c00b10ea495c87f4049807a319c6cb8048829b39c45da412383462eda068c0252315021e2cb86171d5900fe23982df282900f601e803f15c100f656a80d115e200f4428403f807e2b140918ae500870ebc663403d94ae3634568803d00864692020c6c30e6a09444f59585269a391201fc0d115e2048c572803f07420e745608ac90222408c9008e8b0bfe2b6405284d104ae10bc6d18ce115b900fe0688af110a6097456a8041007a294452b8a59128e347c1378207010e2b2490f803f1582179c566812315ca002417b919d15e900fe01e803f1345021e005803d0082295c4a3826f040e09c41628a591a3e29446728ad501a22bc40918ae5010e00fc53883a701522bd40a68ad920462b04094812b01d203741c083f925ee381c28a862b118a47120a6c34115aa38cc94840d182462b940688cf902e22b040918ae501a22b440a68ae1007a010c562827d0bb22b7456a84a90c92138c56489a92b423494576921515d21c54add8ad884fb0344568814d15c205c45608d3115920e6c90f89431a4a2b540dcc0eb00e905c60918be915c9034645080d115ea0534570878d115a2b7430c89a919ca391c56a414d8766048c57281b915925684397814d15b238942d086c10bb21b0c16a80e302e22bd20dcc12315ca1cbc0a68ad91c4a2b342d086c10bb22b746b78ac115aa1b0c0758337197a0b54562817107362bd431586fc829b048c57286c10bb22b745688e210e5e1b0c01e8043197a0534271861909322bb413295a1102e42e4851414d82462b9465e872f15aa1b042ec8add0c2e165c2f18d6f158226a465891e70b6e2b2406e95a1068236840098af48247053409187030082010c14e86ad0d6e1abc5748ae1028a06e438787c90fa22bb439c88d9106a219413e8e0b0df21beca038a730ee50a7692a81b915c2284c4d7803d00862b448d28ad483732854468814d02461c0c020803d03722b247ff8ac5053a09bc10382a791ba0eb4914429d824605347ff839910ca0fac43341b99426347c56a814d024600f401f90e91fea2b0456280eb2869053657887030372044414e884b2b360d345628ffd029a0c1c1cc80a51d4e10bc752836f15b90a760dc82a706fe2b741b7842f053a0d2c1a690af158a0e640a6429d854e06e41bf8add06de10bc0528351158a0ed4857834905390dfe3338fda86df0104021885123aa295c5748d8d186218646a38ce115da2b8467d8ad8853b044442481590996175c3298b0305390d460dc870304ba053412d839d1d162b22153c2a7158a0534183839d06822b22153cad10246010401e8043054e2b744288a571b1a30c427286190e22351c387857115da2ba457087c90f421cec41942a7837204442ed8fdb054e194c00d8d0d269d0d361da8d92860f06e40a68399240a42ba14ecee515d106e656081b9158a0e840a6c123008200f4021885714ae251c6c68c3104e205343888d470e1e0c545768ae915c21f243d0883915a215c427241b9958206e4564839f008200f40218f611bfe2b8452b8d8d186205343888aed15d21cec56890351b5106e642880410086295c618814d15da0b0c0dc412382462bc414e8e2302990a760918af10082010c183829d15c10c1e576834d060e2b421a6c00b0dae048c5788aed114a2bd44578add14e2)) (q (ReplayFast.packedGroup 6 0x4bb216ac9f5173a2f8c4f4889f0f6238942d086c30e5e0b54a6d489f978e5644a9486868f6310bc71287b127f521ae97992a4909f2834a9d480f83e6096a3fcc7b524191f067fa8c1e839f47d40e745bfaab216fa3d7c94f08891bc607280ed12190206198873501021c8a2a2d0410a8a1f022efd091046d169659d8b7d073e387a22ec42508c2117490e45458fa21fe22a0c4cb1f0506e61ce81b8879b08eca3b41b9842633220cdca390989020e03188511771018e2a08baf0bbe0f345cf8bb70a822ebc0cd8b5300c62ec40418bb30e66169463c8967171e2cec614814f873606e2041c14f011e213c1e6808317760ffc19b819b16a6018c5d88b9f0a822ebc5c791c3073633ba1e6c14f0336200c4a5854123be2eba0a7c7af07f2066c5a9806317621bc45b48213079a2eec2a08baf115a103c0a78bb70f1a47941cc839b167604c421b930722a5053e3d7841125c215045d788ad0a8a066c407886b08b2053c8888f650e660ca412d8130829f22b4410814e90d71e942c688ad277e575c0e98ed4901f4b843d2843b0872111caeb85c5a77e162c2c685c500351ebe2a08baf115a0b761d98cb3086e0b7430346f180c6066c2a08baf06860efc2068f8f299629122a2c541175e15142efd1df16d115165da806317620f345dd819b16a615045d78545176e39f4504896b13fe31842d28bb31c3a08ec1d981308b4b066c5a980631762084c3998b8f173e31e459d839b28d61a2a2a2c06317620f345dd83cf03362d4c54c87cd1de6137c4ff8c291a4a31145348a35189a275c76f8fb9294244ac28d840706321514199894d13660a6c00884f2841318bc31882088a830f0c5cf452b8fae111227cc02b11420efc21180b322b60644ac043cd909e29b21e1c67107862eec1e68b3b2b22018c5d8819b16a60ecc27c8467171e2ecc254864916d248a41038c97140e30a46618a690b7a150443a44f980c64cfa1e6c063176217745f4905d1766201c29543c387864e2c1d6867103ae47ea1e1cb69171e066c5a98063176219249c58b3a83370f0c015884f01062e7c0a2861504ba018c5d88a990792228466091fb0132406cac5808f176a066c7a18b8f242a1dec4ff8d25188a28d42ec875b189a2ebc28d8297052a15fc31688b7101d0f0e0a28bbb019a0f0c0a295911776018c5d88807176e1cfc45480cd076e21aa1e1cb13176505165cf8063028a2cec27c8b8f07860f34ae585dd211913e627c852b91562eda27cc3cd17760f0c5d780631762164c5c743cd914205147a08b3a8787051459d85df0786227c4e643c3828a2cec89c8bb70bbe0f340318bb11776201c93e8bb2828b05145b483c309f22eec29590db175d14ae0a28b6909f22eec8fc814516d213e45dd884f0106018c5d88bb30d5e2e3c3e88e5d0ef255d227ccb8f09f23dcc5db44f980c62ec427c886d0bb2563227cc14516d2018c5d88caf24c22edc5108bb2828b018c5d880eb171e3c4c27c8145177513e60318bb101d62e3c78989d118523dcc5db9215176a32c44f88d8d13963184254825d109e22844838cf9175e29b45d98e73011e1abc26186e51c56340c1069219147d05164e78a671ee6018c5d88f3b176d018e0a280631eb603fc0458063151e22ac5db88ad175e2e3c4508b9f17762ed470a8cbd1765127e2478a7080c72a3c4558b8f028a2e7c4568baf176e22845dd83b3086e004c3608bb31c2a2ed43628f3701fe10340314145951e051424f80d78e7a3db402a80d6893f2a3c4568baf0b4a196432b8b9f171e22ac5db857f011e2284ac88bbb15322d4c7fe9219118a0f742228a6714d229ac4da89cf1e1a27dc342849f09aa071419981c91d7e2cea24fcf0d0afe1e4c24f84a50a5638b427c45a5951e22b45d78145077e2e3c450959111562edc5dd868713e2339443a83f91c8608b400986c1213505165cf8a8f115a2ebc4558bb711422eec5498cbd176616943628a9f151e22845dd808f115a56445b48ed314ce259419b83ff173e22ac5db8bb3028a1f4437d82f71122081c7b686f10f5d2a7e54788ab0e7a252a547c84f17723fd454783eb99b20fac6984a8f97723fd45478a93811e307c653873912952a3e5dc8ff514da2eec54d8013190529c626594de94db10ac5dc4a539fda2ed2215d4af1fe614fc21b8cb882430d0c0904195832a10ac1bd4a3f87c224f41224719892a1dcc38c8f5c947b0d9caed427f86ce4e320eec297052a0dd20ebc02b075a02a445081dd04fe075a51cc9a107c128ce035899a945f056408a92a4944b270427a4a0f93660cca3cfc37f144a1e7a4f5c6cb0fea1dda4f0c423249527064da8444937705641c380da936356549d649a79ae21be24c4cd851c8a0af400d46f78da61dd2131c53d0dee4eb2002c00504a71f441298890800b39c40028d8f143500160b98ca5035a0f8449e83db137a11143e8901526fa00145338a6911a6346c7868e1d10a620340f4826304890016439887103020b0428d85e506a2001427941738d6e1f447f68d0105ea05cca50497f8fa2295c786897d9a02203204fc033013d25ce36386c901ed25c63e493592885252605283af240a35ea490c3491242006a4a2c2cb128706045fb49218886477248cc17710e1027e04f8bdc8f630e9c1a085a119c60e3ca69811704ae248408a8f9d0f6115363c587890665) (q (ReplayFast.packedGroup 6 0x2e6213ec04510da18ac07f827d10e221d416782d5068e513403186550772425c5ca43b9808a513403186550b2e18ac1dc8aad17aa37b43898cb1139e27c43938cf318ce38ac1ee43b98d0e27cc4e783b79a7615ba16ac86d17d218dc2ee8511100a1814a0182959a762f2213eca6b13ee09f45f486370bba144430295cd0f8a1a1a13eca6b13ee299c4e780ff068e51340a2c0630e2631dc32a91e727b5033653983f2811b03ac2324045811a481c022808d10da2fa46d34045811a17741e586c110d2513439c804500c5023613e8bc3028a09f40468b6b052a018ca2682d506fa032c5aa8bc1107e16545e18b3d17222ef45fe945b10be39c450380cd0ca626bc85085ce8197558406b80ca86fb1c54a2642d5852a018ca26808d16d61c5413e8bc305aa2ef43c68b91011a2dac5e0945b0d6230a47348a6901ba2bcc43942d584fa05145e1429584fa01160228bc284fb02345b58b3d17222a744018e0b2b423dcc5de8bfd289a2efc5aa80631bce1abc02685972b5a3b1c6f089cb13a2081c10587971b1a3e3c94b8051011e09c645989c2811b2cf45c8835304e209f4031944d1c4a023c19683ff15363c7c5de808d16aa20fc9c9427d84e2165c54d808c84e32f0c022829500c638940478f1f05ed023602a8b3d172202349af417180d656ba022c6210b2e01140b88a67139e09c40a295ac84e301140b88a6704e248e439e886116a909c6310859704e22e42022c6210b2e2e44022827198462ef2022c04524721cf4132cc1f0bce023a022c6210b2e2e4414a8c33184616dcaa28bbd139e1de43be872f0d86299c1328bc10df61a44a038879287a011411841718c4221c43c68bbd1dbe2f0436287790bc6200c9d383bf02e20a5400986c082e30efc31088710f1a2ef42ee8b9110d21b04a2680630b2e2efc6f3880320822a74448865b04e22744534928d1dd216cc438887511261e540be827502e2216c19c86bb125509c6a2680631bce165c13e82710b6d09f65df873d16aa200c8208c3121f23c348e4944d00c6379c2cb88910cb6224c0b885b304e3273c13e41718e7a2d5454e849b094a1bc45b5886114ce21d40be827502e105165c882d516aa32f4569944d04e2051216ac80304ba0a54071c72f0d860ecc360801301c6389485e4295a89a2ebc5c882718b2e18846118bbd0bc6200c13e89cf04e216dc61983bf01ae2d54430801310d109f65df88032082165c3108c23177a2a745338c5f25223b7c92b8a6f11261e541fc8bc1085e1b1413a808f04f73e4caf34275880617a2138cff521d218842cb89cf0b6e0fac619405d8c4209c42cb85e310da19546a28b41172a2d642bf8687009a27cc4f889ab00ba1392138ca9d1a8a2a920c6d2a100f206320e7c75b0eba13bc27884ed052e0a6414a8271125a272c0e783510c4656f20e7c5fb039d09c619f83d50a3a073e44d865d0889050e622892d0eb61d7419e84f109da0a5448641358b2e033a07ec50f12a1035611d9044812b057c1f8405985aa2f445ce81cf00c6016404a80d52372016206ac0d501fa0d2402c87b121d103f602c83b901aa3ff407f85dd022242bc5f690cd0726050c78740d580b2073c0318b9d05aa2f447b9809584f6227a02cc0d5175a073c031859705aa569c5ce8bd11692015404a8b77213203ac2dc89cb18c203f45ec8489171604d411d8d0300b22f8a09ac3b7026103f6ac4834b01f902565ce81cf00c60b545e880952b4227a444f4095875a2eb40e780630b2e0b54ad38bd117b21abc2bb8a0d026a02549fb823b1a063dcc5f14095826a073c5ec82d517a20eb43578341040e09c4ac885d91ad232bc13a9105012904d60e78bd905aa2f441d686af2452081c13889e92b2103565d681cf00c6165c16a8b9d17a22f7c06a8b8b069204d41be8bd90c7242641d694472452105495d827c8c7303542f38b8a86fb04d45d681cf00c6165c16a837d17d2426209ac0d517160d2416a83b706fa18e458991f525f24e5c09a80fc8c730df41db80d517160d249ef80ff0c72177408890cd0ca6303231ccb9d05aa2f445ec93df06fa2ddc1db9531175a073c03185972b4e2d2402a80eb019e16e49c889cb13a21cfc6308c29258218e48d1427da4824faa06ac27d16c22eb40e780630b2e0b541be8b7701fe0cdc4568be90bba2fb49ef80d5097e213a456c2d5175a569c5a4834701d622b21bec27d16c20edc0e782d52a622eb403185972b4e2f44a628bd927be0df44a78577040e087c50682712b363524ac884bf0bb223c465794be929f0d041db94171c86064c877898d0e6f4a84733437d876e073c0318b9d05aa2f44304947b113d09f616a8bd104ba3ff413e820728920d041d6837d01ba1cdc9148457054d1cde16a9531175a073c03185972b4e2f44ad093911bf509f616a8bd1173a073c5ef806304fa281c66189e90b7f2eb4ac88f50839f27a416a81cf129e1ca20e7ce25289a032c0e782510e6e420cac486cb1a12550c2df8f47037e168c541494fa3be5134ad082d50e2a523244fcbe3175a56444a9889e915b2eb416a8bd117b2513435780630b2e486a2c0c581115301ac4e447b1a7f622a49da42d595362f8c4f487b1197a0b523d8cbc717b25134a948d3a85ab1cbc91c8be3173a2d844f48bc71f162d2402682d51e1a363480484e7097e126484482650f92) (ReplayFast.packedGroup 6 0xdec1bc87bf12e6089c4d8873d84de12cc39ccc6f022248042ff932b2b3640742eb472999da0de238ac3850e262ec41168063177221b4ac88ced29111c4e0318b9f177221445288ce5196234944369591070a0e6443a83f91eaa16cc2de80dd1dda4202375cf892a1d1b0635784f711b10e161cc806317722da41cf8b3b16d2018c5dc885114a200241c28b7c81f7194c44888950f9210bc2568bb709621f4407d8bb28d232df40048a51010518e60048d9484630d4c1188331115e41c487b8561003518de29089428bdb05f442d455583c228fa143c5551251079e03188551771014e528800916fa339476e835b06ca18dc319828711ae249402985e71675014e54c8063177229446728edd06de26641bf893906ca0d6c52c8d1f1962014c2dc847b03cd014e0048b7d0bda031c5a980531f2255ca31bca5100122df46728edd1a5632c454c88710b6e16f48aa85990a4e179c1b78b3b1332031c25745f194a200245be8d2b196217c443785e709423bec1b646058d76143a2f8ca511a56339443a8de706e2037487284a08bbb458c5c7434f878a23b44c18ecb081505861a781608bb3566c2eb4557887a11ba2a8ca5913ee0fac6ed88dc8093346c1f5804889af1abc6a38a7d147d0b464f98a671b2e19ec438887505a2148c3de40718682309a007c6cb1e0d0006007800100e10a1e14386250c422a541a8428795322e7c3198350850708b41d492f301ba16e441f870b0c1208ec9fb41e580c62ee45cf80eb196216e469585b70c6a18cc54c81e505060a1a0f2c06317722e7c0758cb1153216e40f2828389362e3a0f2c0eb196216dc31a863319ca0e7c69583d706de266449b8351124a0ccc0f3836b182a079427041e79bfe296468f80eb073e34ac65885b70c6a18cc1bb85b906b6264c24681e7095e0a0c10c4287873e03ac345957906e20ce4270840506650a0e6d68123a2864c42063ca191a562a645cf8063177203ac2ec8bb1073e20fc42185990b3640cc7e1836d080a031c5db8123094a0a0c461873b16a5048e658806317720e7c09188548507081c54c8499094a1c041b7806b0ef21e8428789bd176a078c3ae87610aa24062063cd2b173e03ac0318bb9073e210c1b68207206610147e1859b0b3220fc6728cb1153217645d8885124ae295c52c812311860d441b78c311a3e12642d58b530a1e21c40f087790e021cc45d9870d0e16135c0638556824734ac0318bb9073e2e7c0758a990b7216f442185990b3640cc319863506da21bc20288c316a60a1c0918b9f0c6618d454c835112b62d4c4368a571e1a00245be8237101a1f445458282850f34ac075806317720e7c1b68207153217645d88119050d17661cf84a910ae294465885b91e2618d41cf885714a2295c6928d8d11c115de1d091308adf076c1d5840d086e11b445795fa8a23294466887c716d113be18e84e58126257a20ec3c71fc910561a6959a87d729644fb90a8875b0e9c2c6858b240a46820eac8a50a490196a21806503aa0eb493841d5875a510c3e4842306ce104c77f85370c8a08949e99103066243c2032d443005647b445287c9083a1f6c0ea888d06ce139419892ab107201942b8858d176a440c20a8655268621420eac41d0fb6510c01591ed114a1ecc6a881d5084e10541dc95ef291653f477f839d07d51076a218a7b005647b4452841d29fa13941b3807f111a1de43d9939d1e862c6c8348b6e89cb510c45287b9111a108c2098eff044a43c488181db08af176c852441da886229419883c71bfa57d41b34415a88600ac88188a50f921054a7e8331078e2bec6fe842f06ce3ed40328ce117691056a21802b23da229412e84150f72223421184131dfe0184112441584ba29ec452836700fe22343bc87b3273a3d0c58d906916e10faea21802b23da076c2ed934b10ae294469283eb214a28f43bc87b3273a3d0c70143eb83b6510c1e5c8a507623f5a1e1d0391ed10ee61989384875b510c01591ed0ef21ecc6a8939d0c86191c88183ad0fb62e949a583b78952502a1d6cbd3174e1d945da4347915e1cec198922b25550b7663388dc85ab2dc40758b42854f143c4db427d8d9e1b3407b929a831b0e041bc818d0689099600d858b0cce5462022c9e900890516018802d0b7503fe4c78d1c80e328cc257405d8c563b0c343404580ba011431594371ee61ccca2680630caa01c460f80fe80e3011402e94370e66513403186551ee622ac54d83b310da18ac1a080710cfe07149b68145101e343495f414580ba50dc3998f7311560a9a085c655131e22546338cf30be2069446e40ff811e3894031859711560b741fc9291112229844c7889518ce17bc2f881a50aa2237202ec04510da18ac02e835306820eb407f944d00c61954009810b011e0514ae689dd19e622540388431086634ec33f90eb07ba2ab46f68bcd03920ccc3cc8b2e828b035c7fa4013a89a0eb41a080131ffa35a4698874308ae01bc375959b109903fe02e94c517d203fc07195b881ff2fa402e94c5008a19541e1871501c600cc3e1889280bb0114315827d00ba299c53589cf13ee03fc5f48729028903fe02e8a67139e09f4022944d00c61c4c2cb865504ca0eda02ec27d01fe099402e40ff84fa011431580ff01c624643658f37083a023a02ec0450c5621d443882cf289a018c022805d0772)))) (q (q (ReplayFast.packedGroup 6 0x79a143cbb509623d8a11fc6cb10061de49d7876e820b229c2b888030112018c5dc80c116d2041459d839f047e2d4c429894b14a2104c1a48d2514ba0b4c5d882b71de611bc5da81d91fa201fa11fc1051676022406083af0186015411f83af018601f4192824d14ba32b414240c3914e0d9c6b6846b03b2030a11fc063177203045b4839f114e15c4401808900fa161c29c852d05a6006c20981d3260211c442c84b1062a327a082c8a7100602240608b690762076c8a9846d1ada104c2c38b7d05ee0c9400d934d04922652044c063177203045b4810507320e141ce839f17762d4c59d88a7087a48140ed8089176e059c07d85710b0e0d9c51e84730ef20c546214167914e191c7b48645084a4aba07dc1db01f61a9a044c8a70662162c9df8089077104160608b6900c62ee40828bbb047e059c5db858b08a2001c5be4167820a059a11fc105047e2edc0b3c1e71776030454c851102cd08fe0318bb9020a2eec11f80c1277e1de43b04105847e10bc1438105176e4efc1e18d5119aa4322082c287085e0414226c8a708990c0e03d8645111a300c5294105914e10bc1b384490c8a0412143c42f050e4812169c6450a722232143c8a70b16161c5db8367089908fe11f82d3176e0a1c22a42d3860603045b4806305a62ee222ac23f0ae2111c181845500c62ee40608b69056e0b4e198858b106220ac5a9801b1f7610ec5dd817f16f90ade5d8831500c62ee45db885314ae3c3440a88130ef21e343e884b117762ecc44686cb0ee20b4c7b4423f888e115421780631772030411f8bb7056e2ec43a18bbb0f1a1d864298a5119ca10dcab84743976e11367f68a4917690ade11f8bb7050f0c0c2178ca517661b0c15b828687032df42888854856f32949ac8bb2850f224c68984b084bf0f0c8b2423fa5720cc45a98453089a11540318bb901822da435486a70dda2eec83c8a510012059e21b8b7c81ab1ac40318bb90016214c5288d251762394c6728a99176a05dc48c8e390e863eba060c2b7176e22bc12f800b00c62ee41d6885314a2339406a833101824efc41d87610e6a1ec40b38bb3085e07648ea8fb31769035612f83a70bba1f0c5d8806f01aa2ecc5cf8b3b16a6018c5dc800b10a6296468f83410ce22a645178b8f24524a9423a804d0702081c0808cdd21ba208c095823f01c23cd414381cc8f87097c0318bb90016214c52b8d8d14a232c469282b70ce21f0a06ac25f00c62ee4005885314ae36345288cb11a4a0adc33880d517621f0e5c78b9f0bba2cec5a9806317722a64254838107be16e44d6801701c2270c4e2881106a2380c1668c4081ab097c2ee8b3b16a6018c5dc83a706820adc5db872d0d8641f41038b8f01aa4c3a3d8c331077611aa060c3bb01811d861fc92f710e616343bc93be8eaf1e5c1a847439c062512292c76d10890ade15b8b7d086e16b215bc0631772097c00585251766214c52c8d1f10061d0c44988950f9212c43ab8b8f0ec24c8c2ff8b53056e2cea3b0c6cb087a48149958c6d1cf21a3c6d1475784be14945d98743243219c446f4743874e0d040318bb900162a64217843329a6338c4298b9f14a233940f8854328cd149612f8671194a10bc1a083a70b5a2df4218800b00c62ee44298a5718621d0a136d0490c0d097e5dd80a91776097c13642e38cea4322136c8a7120e14944f082e31b8901ce039885284bf229c21180a9045e08b47b4826d2bd607643d983a704bd09b603f8f6904d91d0e65287d1085e10cc448838f0e2b2114389c23b13b107d6acd800b00c62ee41d390ef00de382410381f517620e4c1c79345186e172c9028bb505d657445d987792b0518260318bb90016215468d886d15322ebcac882d08b5b338c20b90cf18010e06005806317720e04217804d00c62ee4005885514b2347c52b894714a225e46728609035622521c0c3a706820e3c671823b02024c3c988820701ba16b464483808c1301340318bb90b361664421800b153210bc21b8d1911262df40f882f113720f84423850f205607842bb45dd80c62ee4005885514ae30c41a085dd0b2a20fc74581110bfe08ec7af842f112a194c2eb931b097e1c345d945dd80c62ee40058b9f10aa294465886090bba3ff44368ea52b2118260318bb9173e3ff439f8ea5175d17762db82ab81ba05d2141c85514b2347c47182aa83630e9c1a0920508d24bac0d882b880172e7c38983850732018c5dc834100162ec430483a116a608b4836837917660b0c1fc8bb710a21f445288a57196233946188fb905062ed424c926883e348641ee81f080171c545be8713070a018c5dc8609074217745db83ad16a60cc438988af0e2a2df41c283530732018c5dc8a9910a229445278d2519623394060883b10722e3c39a877907be002c5d940c18f9203022eec35300c62ee454c878d1e4e2144319863514a2293c6928ce50eae3a245fa88b90bb918263898b3b0b822cec389860907091c5638983850e2a1d0c7ad8bb08e870e143898715079e0d4c1cc806317722a64206843715162ecc3a18bb7115e366a3a1c6af10a22944692905b19ca1e347938d1110e618d4165885a8c130e64304471580c62ee45a983a10ade2cea389c7150e262ec239fc3f90e7d1c560318bb9175e1c541fc8b9f0e7f18aca5c4715870a018c5dc871516a60d041d08b3b0732) (ReplayFast.packedGroup 6 0x295c6728f0d07ae21cc203828680e702240318bb901822da43388a99115e01cc3bc881902ce2eec005809b0c2a097c35390c903a63ecc3db8e4510a62ed45d88f4314c639fc5d98a5124da137ca95894306b616ac843425f8ca6367404441679032206c45787b91aa20d9c32381d908de1a9c06ac311038215b400d409b801601cc3bc80631d962ee2039cb8f01822da40318bb901362ec406a8bbb056e2ecc357830302ce2d4c1098073173d059e04d80d517760c0c5d88063177222bc0608b6902ce22341fc841316fa097c19b84ad167637fc5288d2b09420daa0b3c0c116d2018c5dc861502ce2e7c59d84a912f5097e04d80d517760c0c5d888af011203045b492050fda15b45da825f111a112411a4303915e03045b4806317720e741cf8b53167612b40ed8167240a157c11a42b7811203045b480631772391415b839d073e2d4c59d843f09590ade04487eb176a026c06a8bbb00c62ee45d888af01822da412f888d147a0fe4209858d16fa4bf488b8b5284bf018c5dc8a990c2a3da45cf82bb0952215c5288d25196245dc71f8360846b22bc7ec8a3c81ab018c5dc8bb101121f24338800b10a6224452b8c31046a2ecc3f580d4846b224c0d686af1e5a13dc422409b81361152118c331046903ee22486a68137026c5da88af01121f240318bb901822da43388a99001603ec5d9872d23ee06640e9889110a6194c5288a5919ca002468f905316fa10ec3a986a7107a18541988ecb10ea2d4c3c483f9080e2e7c1a8846d124a07348bf83b1167503ee00580631772214c35b80890f9219c452b8c3127621c242618891112606b4066c2f91089026e36b88af100602243e48063177203045b48a990e963e0436295d71776074c0058853112229443298ce500122df421d87530d4e185443a83f9080e10141a7846f1f261454410832f04621bea044c0c116d2022404d8bb701f62eec18182b7068e03345da87a10d8a079c528800916fa3e4c675876f14e601dc1f880f917e21bfa066c0fb1776079c12f80cd1766022404d8bb706060adc1a38b5301f62eec0608b6914a2295c0048511986211363ef86b709ee475477281ad11b90336044809b176e0c0c15b834716a603ec5dd88af01822da40318bb90e5a47dc41988350b1a0cbc03f817f16fa05540669124864b0bd411f425f80c62ee407d8bbb0112026c5db88af06060adc3db81d908de20ac19487790016097c76542b781f62eec3388bb1171e0adc06ac0d517690ade0608b6901f62eec044809b176e2ec40f38a5100122df452b89470606002c457832519d60e1415782a90b16163415b438599d63e4c5d88063106620e418a833116a61d14109826b0d9608ec3b7807707e203e4247872a864b03045b4808901362edc07d8bbb171e079c5288ce5060635fc69288af0ce22a643bc8fb310e621c40ec846f06622d4c109926f22c6250a181c0fb1776026c5db80c116d20c0c2c692e10d210c0e1fc83030ef203ec5dd800b00c6298c5dc430387f2026c5db80fb1776002c4578063177220e422f83291c0e097e30a86750d4d03ee04d8bb7115e0224082830317621ecc07d83670b1a20e4194867481f71ecc45780fb04bd0c0e044809b176e04144578303064a03ec349882b08dd0c96181809b176e22bc0448063177203045b483c3111a1de43d18d51176a0764358846d08de0e64198924516a50c0e04d8bb7115e018c5dc80c116d20fe4209836716fa16343dc8839066234545a94105915e04141b386450b1a1ee4353845f1071041645780af01f635444158fac81f716344578fbb147a20c477e40af915e0f0c44690c91aa1026e0318bb901822da440180af17760c945da809b079e104c52e8bb10d621dec25880fb1cde44cc4298891041a08545288a19089a2c1c62682f5119d026e04d80fb815e2eec453810501822da40318bb907320e741cf8b531676076c0b3911f01f5026e5be880301822da417b83af01822da45be8337064a2ed40578bbb114e200c044806317722a640618515096214445d88385013622441fc83fb07fa15242f483028a2302bc22aca5d17750ee66508e1c870b2ed40318bb917621ac43bd9133240639bc43b8b9e864b02bc4838bba815f03045b481e714a2339419283d7015d0c9676e8b9e815f0c9404480c11532079c5288a570a223c345be9007070a1de43c68bb10d8a1dbc3b883b908a901de15782a9015e006c27f906b00ed115654c8793066627944c283510ce21154048865f18cd115694e844487730abc1548199003613fc83580770ed10e16672887310e20a1c3e88bb3070a18cc5cf438587f234ac0318bb9100603045b486711532250c199834915160fbc5a981a31be22cec25081e505a7443c36d428780c62ee40058a991122224c169897d050d0c960318bb90016200c0608b6915322ed43be81e70962294452b8ce514323c341eb8fb91dbe3fb47388407047e0bd414382d38a42202a143c3510ea2476a11fc75d0ebe1af428d854f141e13ca082c8030ae204145dd81e714ae3c34143857101822da40828bbb03ce295c7868089153214445be82d3047e205418a8a5119ca21cc1fc8b8f1be22cec063c0c703c90b4e0318bb9001615c45d988070fa22ec48ed87790efa2ed4362876f0ee2156c29682a90a264b8415bc07f0036055430341e78016)) (q (ReplayFast.packedGroup 6 0x1fac3d1923101023ec42b2885116a6307c8318a57073a2df421d894708260e1222acbb104be2ecc0e380631772003c5b48073100611545a9894b073a214c5288d251de62ed436584af0cde15b42b28c4f2bcd12be0078455038e200c4a581bb14991156401825f1766115425084b088ab0d1c44843e388da11a445281a2868f194c0e3c1c704be2ecc0078b6900c62ee41cc839d073e2d4c59d82510222364c9aa959b2656175a0e3c00f04be2ecc0398455176a071c2578bb12052307c5be85e707c60d24aea8bb70962095c1a344af973e018c5dc800f16d2215452b8d8d14a234ac6588d2504be2ecc0398baf15321ac42578b5315162df45c7906511c2417a257c6b11a5632c46928213137e1b9482191770ff64dbc45f41c7801e097c5d98073085e224c3e484b1240a134421b81c7183e2df222ac25f1766003c5b4807308aa2df403084a18d9609446369205062e2a0c0ac81172652448222ac25f17661026209843706923e4cacd8c2684bf097c21b8063177201cc5d7825f079e1c0c2048bb710a2295c6188455176a1f2c9d88e71288a33cc23ec65903e91156204800b1776097c209800f16d23e4cacd8bb708aa022c5d84455973e01cc5d7806317722a6401e8b8e8813002c5dd825f00e60f8e67488a50826560404c8fe71a4641c4100434f8e161c3c35c84c484bf2e7c0318bb910a2097c5d88b8f095201cc5d7806317721abc5be800f16d22a645288d2518ba085410682b711aa235c36d86d91e010ade3578a511a4a31741098a571b1a34ac65884a9056e013c1cf947505d7387c47042b78d5e29446928c5d041a08547018a571b1a32c425484e709c6148c26083610de218b447085b8807b12a435788510afe3a14a958a5114ae084c10a820d1b1a00f427388c90db24d6a12fcb8f001e018c5dc807316fa307c12e800b17762ebc12f8851176a295c6088f0d0e761f9c7e28cf3176e024c3e8857f12be35d212fc063177201cc5d7885114ae30c45288a190d6e307c43187db1c3a32a48ea87e71f8a09742fd8a3f03d213044da8e268017002c5cf41f585f22372029cc670aa1002e0318bb900e62ebc0078b6900162154528862b19ca21c443a840500a6018c5dc800b10aa003c2f88b6883cf10143ca8eda82971f4c433411f8afa11f2041c2cf1302270c50f840900ce05f40bc879b0b7a12a40a5400f869e079c08f8bb700e62ebc0318bb91776002c42991fd14a233940418bb515322e7cac883eb03e2003c5be411f83ce0d041a78bbb01062ed41a9807300c6420c2ee86090ca60bac0fa85e1023e173a0f3cbb303ce0f8c5db41e785d62ecc1d3834f1776079c2178437087a2df415b8bb105861774407922883cf0d3c5dd81e7176601cc5d78cf305d6295c6188a5119ca0e9c0318bb9153217fc2d68b7d225e3f1412f8bb1058648a44078b9f014a0c0439f81b087c70d3c5dd8063177201cc5d78a990b5232945be842f0b590d3e0418bb500c62ee41f18bb7068202a41a7823b03e6566c02f807117622ecc4288ca11a0510563c5840114c50e061139298816b12a45cf408385d608ec05a84bf023e2ecc0418710823f0e9c26884cf04ae096499081130571020e6188a57010502d6175874b00e60e0412b825104b2566c05a80a90846047c9868bb71bd60ee61a083a70bfe338cafc8468816b018c5dc80731776002c6f38f3f016a3b2a08fc07305d609445a9825704762294054811f167648043f88ce92aba08ca08fc0a9040e108c1d3807300c62ee408c80830742295c4a3826b062a047a1c0cbb305d608ec1dc808285d70e9c1929205085e0d041c988930f920bac5da91d51766134434742eb80e62ebc192842f074e04c47458083112a194c5be8fc514ae30c46c6834f176e48141a0934507260bac5d9838107c62eec1a0807300c607d47a443e388463f9a1c0c543167612fc2658115171e077c5cf806f17620dcc26b434f874e01cc1929205085e0d049a288031fda224c44a8bb50a8a0bae26882ea868f2cec7f6842f064a2da40418a5114ae34ac786834700c62ee459d8073175e3fb4217832516d20e7c738865923fa2a6412e83af02622df42d2921907ba25642ef880d10261e042b9434780e62ebc0318bb91ce219648fe8fed16a60e8442c8a57128e43c446e8d0105f215dc5c74325874e0f8a181d59b0562574217ec2fd06490ade0318bb900e62ebc54c800b112a214c32c865714a2295c6728c31225e097a143ccd10b69097e6728a0b11b1003e74d83410d96003cacd8257056231b425c40c78aea1f4c40540c1845a1b0c65a87310df614f4605409b882a3f6a044c2af0d8a3dea039c0891b3e01cc060825f1776026c14385e7018d07961d883491481031e0318bb901822da40398bb70f1a1e4c3ca8a9916762e7c2508dff14a232c46728d2b03ca031c76e8599206601ac437899b095e16f2143c00b176e018c5dc8a990701097e12f88a71106229c12f8f69084a221212fc063177221443bc809b177601cc5db80890f9203045b48a5114ae097c6928f0d03b2300c49f8bb517623bcc7388fed0ff620343b681ad05de139411b425f8ef2026c5dd88a700e62edc04487c914ae3c3412f86a70ae2202a12fc8a700e62edc3238f69180655a46f58bb4813701cc5db80890f9203045b4800b00c62ee4765885314a2) (q (ReplayFast.packedGroup 6 0xeca2f9c3b10be51a6635183b28403065c10044db8f06136a348d55709c500ceacd80328cdf1cecaa34631874236aa13fc07d04fd187601686f08c270eac63745a78b4e0632307c6990dd9182601788c28be3229c7eb45e1806222fa2efc6c32535177601788b8898f00c4263434b90a20eca1a2c43d1e2d032e1a580ca838f0eac0e341bb868a06ea0f2d20503c91506368854089730d2425c42b9874e0ae22d6c3a92af916ae1a68900876b0eec9ae40d5876a035203bc2b100ed169636191bc8b273d342714487890e2a9a09dc13b0915161e722858681ab04441a6959b01a915e64288e191a7e294452c86310c5e33944fb83d718ce3cd42c443958c1e002a06ac25125f20e544248159099e448406a85d6891f184c005430982220d34acd8fdb15ee19d4126934f0af20c24188884902b2123c3bb45878e6a245c4248f748afb258c2eb457982220ed41c944b190921b3c12c84b08aeb1b1c36481148ae704449a745698c56164a2b2c329106d00ce08480328abf0e3c1d383af183d004e00991ec8ab7004c2bc45458026453a29ec01311f114e60099190834f004c0d340278026009a296c0132add1486009954a8a27004c9c744f98026549a25dc013097513ce009942e89e3004c9e040c580260312245c01316bd119e0098bc48853004c55843d980262f721e4c01317c10efe00988b08767004c5f243a380262e6a1bec0130bc10a560098baa84ab004c5ba41d780262d1a0c8c0130e8d06360098bd682df004c3a0416980262f3a099c0130e91038e009874481af1c1c21e81328197045c6c140b780262f945ef8bd117c62eb4ad39132812b1b1c24586fe811f0cec26f405981f20252022c77100ee1dba019c0f501b500ae1ed8a30802b16cc2db80e9117d004e00a802b237200ac9c5802b00262fa42784013805600540198059008a2c3c06b872f00250116874802a806700541df91c1084610a4aba402b802a0efc019804500b200ac45091c10846023caf1818d0de655d2047c9e9002a00cc022805902d2002c450808f177a500cadd8294811f0054019804500b205a400585970322108c450802b077e4e0435786b1011e195430b95bb13b9023e0b489e9002a2efc5e094c309f100ce0c889e9002a0d4c0b7808f152a2e8459c8033005622ac7058f592b42016448a8ba316a251345d28de700164c0c6b182d10e3a394c1ec80b714d627dc44a861d0bd102de0b7808f104e2252019c9e9002a00cc02c81d7238100ce4f48191299e2ea459c8ba1152a00540b7808f0066002cae1825513e627c43c6877d0f2a1e4c4d58ce517462e9c89786c506de0d0494f89991f9a2d42019d44d13d20644a678ba9174200541df837d019600cc5d3877d1c5a280c1a080e3146a3ce49c1401593d200540b7808f09e6005478f80b700b201141d140b7802a1ccc653802b00b201145b3801508ce05bc1e4808e807f2bbc4464015a89a002c01f8655002a0ecc00a8b6700b202dc01f43b3974a00ac7c243a382de504205bc16f011e00244f886712b863dcc030403f802a27a45d04015832201144f48059005602dc5e18bbf02de0cb45b588a10016165c04790e9167a30cc2448bbd1fea00545aa8bc1009a0e6c1d986b7156635dc5218909097e2834094803f074651da05bc00b008a016445089e902de023c32a80b70f820a5205bc6550322185c02280590056165c0b7808f1ea232c44f8868717aa37b405b8b72852b011414a88fe83232e34022805913d200ac0b48b9900165064685816f011e06445c6804513d20164279d4c3183d06465c6804500b205a400589e9172222848e08191172a423cadd4191971a011402c89e900562e640b4800b283234ea01fc9e907662124425815920ae0d9c84e9581110e064401f44f180b20114a2c44ed8cae23121e4c3c900c100ee01d8b9889cf185cacc41dd8eba07743ad427d909209f2272c4bf1ab50a6e3d7829a8857185c4ee42478a7e14c43b941618da605820b7c24709ca38941a483b3086e179c2d6816f1e6e309c2734247885601640228ba71c4a27a41d993031ce22ea4233824689cf45d43688a2e89cb10ac02c804514210dc6016802f06e1138e0478b8889bf13c4276890c89631b3408a8396895f25344d9829b20321d7a22ac3410726382495243858da63b121a3ce1d054f09140f480111c4d097e1a48f37184e1b3c3668d65022a4c6c1cb413982220d2486685d7099e3dac85783971ee204e44dd815f201d071e1a090ab0f7e51720e0c3ab068242ac3df95e083771b24361897302120eac43541b5907e1b740a0414d854e13ca007c33b0a1d002e007800b177502d6361872d1311020632c8d27112101ce3b78771056201dc303406394a2339417f8890801f01cc0e3800f014a402a007c25f1766071c0408063038240a40e3808100c606ec0078073183e29345be406384be2ecc36181c7068e018c5dc800f00e62ebc33784d10ada15a4aae8731176e2e3c4a58e1908261854771814c8103097c5d981c700c62ee40078b6900e62ec422a8bb7114a02045da86b1036a19bc1c28b53073a214c1098a511a4a1b9405a8b8e870b0cc439a8fe2836b22940e381c1036a0e14198941c870b018c5dc800f16d201cc5a98c1f16362df43bc8fa6810311545db88a504be2ecc0e380631772003c5b480730d96) (ReplayFast.packedGroup 6 0x75a3bfc7790c2a18ac15e83b28ec324b43a688908cdf0184191c73904fe0c8c1e483d90cde3fb23a0c2090c151c4612892788cdf10bc814816886471ce40b4827f17fe0cc40b487790e621b0c6c288930f9242d2153c73b107a200441a831106160fcc1f7815d10923754337427f8ef21ce40b487610e820a9c1ec818d03ee1c44209888b0c86190403f822b064609fc3e182a524820fb61f6884910160fc21f6c84d0dfe0fb4a03848e8e231ce40b487610e8207dc1538349086e0ebc1c88d43054615d408b81150f86477400d850702ba132c3058dc9092d0a9e271873902d20b743b0874107b2063435b8013052a119c15383b30e1218ac161825509e63df4534859b0b3222444498a1d0cb2195c18ec43109890a9e14a818d0ef2097423384290e9222941e487810efe0a9c2cd8599063a3b92262c3db0a7a26f49cd431da3aa195c32c86b7085210bc21885fb0bd20f741ed853d136a25644d28299063a389c50d8a1912ca234c51a928b098a1c4411d81e1064a474412a42a78d6e24bc4c98ee5143628dc50686590cae475490c85fb07ba0f6c04989b50db225644d28941063a0a9c9458711098a11dc8b847418e820f62036c1f706923cdc036880b159e1f0c8d483e9091d1f4e96e88850c824b7a3b0c7d309160f640c682dd0e7205a423388151dca138c23386590cae1d8446e91d48ec30a542cd842908ce195c2cc8659060e194c2ca85e703ae0d2421b83a3009a0df470e85d1142a15d44688f0723aa09543b08482902b1adc77289930cb2195c50691d50fbe23723e9c3d90e7205a460f83a7031a0d042338f9503ee30e415947c1885e15d471446c98d923d4a14dc2f505351d063e0818c8e7b190c3e943e382ca0fda16ec3d905ba0f8c271873d08ce0cdc12a92e90bfd1cf619b8255066a04442ff830d03ee1f0c7458f5f085e4c6c3a043c189c60cdc12a81bb07620cd421180a903820f04113873c82a312cc0a843e38bce0b7217fc65505a10b7639c816907c60ecc38482dd074e0bfc037959a85ff0e9c16182ef80de0ace79f82b3145d0b761f183b308ce0b74315829485bb0bbc1f18255066e138c21b83b303ae210c23383d905ba0bfc702829485ff0cdc2718841066a119c21489cb1962273c62289f114ce38ac43a82ff07f222441f78653052207dc3b1880589d2182a177c3e304aa0cdc271843707661c240eb884308ce0f642148615052a0ddc4e88cb1139e251c4f88a671bb638ac43a8edd05fe0fe41aa835b0a9a224c30383dd1f120be4177950f04d6122a16ec33b06720cdc1d9878b108610a432a880509be17bc4c889f11c56376c16e8894900b0ecc4218fc914c222444c792bc87c71ce40b4877907c6138c19b8255074e108c19a846703aa222c04f819513623bac32043e383ae0cd42338413086e2934445888507de062c7c488a5013e3bac40286412afe0f8a402c413111629340c58147066a10dc1f783a704aa2014152880b82ca1804363884c900b1854421807f052a1904702865501ff03fc4e547398ef21b5c27c87330e72138c4528fa68fe710dc1f78131260a11ac7cf95068fa7190403f47cb8fc233c23e2c445136a1ac461f8e2708fe32a23e0cf9508cd12c63f28892857b2294792413983ee04e43e184410fe612c415e47398dae1ccc27c87790f821ce22ddc9650db20d442dd91d1041a1b9a3e0c4670caa1e6a3d7c37d0b9d1ce61ec86d709f21ccc14a87390f5e09543e088948f871994286801a8f830d0421793230bfe0e9c67195b506491ebe3d788948f7327fc62e83a28f5f1e1c358846708521de421884330f36165c30b874703ae1ebc8f3837512391ebe30b85970b76276c870479b914a1d223b0c399073642bc0eb4749910a220c32083668e8f0354245922d074516ee07689cf12ca16ec36f91d08e731ce41ec47458736075a3a1c62d2b791d068ea818c8e7f3cdc12f86cf09621b34286816512411ce6772818c8e6f3bac233437b87520d04445948906f6065410f959b0e6d1cce1ec83c90ef605a200fc01f17511cbe34785d68d471a8c5a4470987b21df41e446f1898a267c4d2851d04860f6a336c353073e164c0048b48827f0f1c2398193027d046e19b811a84fb1b0c13e464f8d9e095c8224321901a148c409430d9d160c342ff431b8cea026a125c31b049508de11b832082a300940a8449f899e127a246c84109190e162cb95a8840301e41004045870a0112002c77d0009177e42485de83771b1c0dd464b80f23cc22f1c5e30c9d18462f1864a8043178c01040238bc6008a005c6110015182e305800a8c1b1834005466ba8c6002a0b2c1650015056e0ad800a8a0f141c00546438c86002a301c6030015055e0ab800a8bfb17f4005415d82ba002a0b1c16300151806300800a8a03140400546418c82002a332c66d0015198e332800a8cc3198c005463f8cc2002a31ec63f001518ee31e800a8b4318ec005450b8a16002a286c66b001513f627e800a8a0b143400542c18a0a002a104d25f001507de2d0800a82e71df43e5857f101628d450c8173112219646798a37135635ac9be81f7058208245014371805a2392025c371009505461d58738802300440a846ed90da37ba24fc6d1093d1b7699282948d7b4de427145bf8bc616fa13ac40104e9016e19b805a87cb112c1f246a39856)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac1cd823509c610dc23781c50d360eac0968595297a243a11ac48b073603ac1d1804d076600241ff890b08b5069e12a83a7068239541bc822702ea1a6c7b7411b8b4218f403f40e781b204e43bc81a70b9213e407381970136122c00985c907660fe41d18ffd1d4a075c0268235081e107c27182550012046c1cd890b086606ac44d4235846a065c04d8ffd1d4a075c0c6848b0746004c2e483b30c2a0fe41ec807f0b420a4c170922904aa10b40758131251a08ec4e58c6127610b862cb804d08520e641d3825501d64a3465b8fb71396275419d833918c2244c3ef8ca902520674460429381363ff475281d707660fe410386ef05260b841cc83a704aa03ac694928c85c3165c03f858d01363ff475288af05c210dc224842d0d5256fc22a42e189160e8c7fe8ea503ae0134457838708e203ac1cd81c51f6d0a4e1948459088e203c1928131085908d60cb809b0b9222bc189838706a608d403f842d0a7636e41a4870108b238ec1c742358b92065c457807d065e0b846e9883d0ac21c0434b93648137026c1d7873b046201547ef807e81cf04e42e484f90ef21b0c07341a781b204e44578779046a0a4c0d386c3131210fc0e9811720521a9c6718f7114be16341c18d5e834f0a4c06c8139115e1de418981a701360ebc1988055064e2002189c43d088e20020d3c293027222bc3bc81a7106620d42c5832908b2277c00d41a78ef204e41c383530916004c1fc960907ee0ca41878ae30626075c27180eb07360cdc1b58961023625dc0d38cce87ef08d406c81390ef2006c71b80d307ed0a4e11a83f901b204e43bc872d0e76122c7fe83a31d4a075c069804d09c60fdc9028387066e03ac1cd829312d2347c22dd17f0252067408dc48b066e0a4c4b38a1d18620f640c686b70746046c2cb859b0b3238f43ef801309890e1e4578255074e0eb4a568325070e203a1fbc4e303ae0f640c686b709160fe445780a50b16432435386a10892116c22f8ea7277e3a842ba85c30ace0e542cb811b1e3a095208dc0eb0736046a11ac0d9027222bc3bc84f902d2104c2118367046a138c12a858d03a6076c224845b08be075c082883d01d639141d180e300aa06341518489259a566c2cb828507ee31ea0dfc1390b1622bc3bc87f1078620cc39684f881cf065c39691250ff2459a06cc139115e1de406c84f901ce22bc4468f690d1a1a241e1832f0ada06de902846e81cf0d9c322888281b304e452e81390766036439d848b01ce18fc21e832915c6075c4578779037e0e1c1d6868904aa0e6c0db41bf8766036439d848b01ce04e431f83a3087a0ca457181d7009a22bc1928255073606dc30a868d08de065c14a85e301d6165c2db918713aa0d2499d41b784aa075c06984e3163e0a52073c6750271036609c83d90ef203640c687db0ef204e445781b7240a0f641d980d9031a1adc3c4878b0ca610a4334801b06522b8c41e81d7075a1a2434983a304aa034c88f936d08de138c245839907f2002450693b1195238f444d84c1086617a431f830701ce167c08d41b78b1615b441940d9915e1b0c8fb85a303a606fc6718f7101b20e0c37d40d984a22a0a069c139115e1de41a4843701a6036438f860707de05740db807f065e0a8415285c5003608242b683f78ace182a0dbc437069203641f7871f115e01f42c681b7056a006c7cf866109fa0e5c35085c30c15036621b8349115e4b842c680d907ee058c31f81f70626182c1c384fd003508c6457823081a71de415e84f90272034c1a488af08c641b439d8331068a2002231d2e10b1a0af43b18255076622bc0eb848b07360c4c1c386750d4e07141d18295009a03acacf438786520c3c41c4313a5c2163421b8349115e04c41cb845b214a171c353430b8e5a47da06cd2e10b1a22bc06c81b786520c2c41c40d9881e0ad433a81fb0d4e116c09840d382721de415e84f90ec610dc1a488af03ae181c1f780d3065e0ca415a8f9f0fe60e5c23181b7003619d464840d384aa10dc457846f03b2074c010802301b210dc457846b075e0e6423781d303b207143bf80d3277e163403f82a107e60c4c01183870d2620d4396857c81a702941a48c7b06160e5c1f9802301a51dfe24582bd076610dc1a488af0b8a006c3f8825b072e0e8c080804d0256242c14a8cb1155d1d8e21b88af074e10346bc846b045e089c19482b502411d862d0863d233e22bc2b0883d08a23bf239cc58b0cc21a9a38fc1630cc60fc4425860c81fb165441f859b0b32182c2748763239a07a407e466f82be070a1d5c1d7052a4b3c1d142dd8e7622bc19881d31aa643da13fc3ab244e184a09cc73902d21de413f813904aa19bc16e8227224a1c2405483b28cdf04e41a0825485bb1ce416e827e8647045c15c42ddabaa05a209cc32304fe0f6439c81690ef219bc27181390e120f2404f83b30f024e2416e85718d860dd60fb8f3685bb1854245829508ce10a42cb8655074615fc34389f313e227d44e789911e1a4dbc68e85ef0f9e22640d28374827309fc39c81690e5a1b0c1ec82dd0cde138c14a81390b2a165c3a6871e87c703e400d8dd129fe0f8a2b2c6530cca1f0c33d8e450ae215923a6ca5f0cca262209cc1690e5a1b0c23381390ca6195452f81f70e3d04e62338761139605a4396829511221d343a7893112ae1dfc70285ef0272) (ReplayFast.packedGroup 6 0x214452b8c311a061abc427c6590cae224c22782f9066e2372423d2131dd51a1e3d487710ede29cca0388ee8aa3185c2a88ce08063185c343402f806200b401792b315110e2e1c583a2907b28646928e312032275a418cb711e162daa366ca571e1a294450c86cc8833106444247d3a5ba1f4c321893e8287165c35b8ffb09523784370833f0c46050c4ff42e583ee0b92415c4a50936209e06c8332904b38fc3fd90650db60cca410c33b0bc22094372481b8426165c35888572022294419c833b1a4a32c43fd86e51016178226fc7db0b2e215c5288a571a4a32c450c899322ee30c43fd880b10320cec70e84df129a473461f481990161cac40ac7fb0665202e2cb8623256d1fa630a8f6905c216cc15d84a30c391f7e07488a88f9f18fc1724781974e1ac45d1466382c6198c306477f97522dcc92c8b448ec72d341848b348b0306b40fa44ab86421602122c44507ba0d4446384ab1c2d07ae0f582448d9b45dc14d464594a2295c6928a19132e3c343fd829a8b9310641a18f690c764ac432285c901ee1b323a0cd251962264c4128c5c8e67198c00d45818b02204a395c597220d1c7e0ae8d38805700ac3f447018d861cc49ac902906221c42378c5970cb617a431190d68d9f18fc31d81f70c1500ee3718e8500750a6e7388fed0f9a1db40d6829a8d9b263482491be82af08240ab400f8672003a053d17b014e213212fcf370d9e3cdc12f86cd0882110c08a93210bad1bbe36885030edd1a7634e81632bad0a6e14d8c4c8d57158c4f54645854a535c98e80208b9300948df802301423f3c98e44578a0e117a213cbbd2a562efa1fec33724060ff44638fc5243247f41ee43cb96860b541cf8a7e85bf1d2c09c853d05be0a641e58a0c85bf43e429e41dd852a165c3a58139085224ac497889b143a276c219875d03ba188c16f43cb94324df218ac29505c737841d141a7914606343ed874b02721adc21483cb03ae0e8c17186150c763da42e48295065e165c6f08169244a138c0e78a1b125e0cdc0d342e391460c5422b8d51084e076432282551caa0eb419482e28c8b0cdc0734457abd60af412a833709c50c5652e83a302d21f6c3a581390d6e115c14a852118b240344ff863f188a2b5c18a445782d21d2c09c86b70a4246321e5c8a308ae0d9c0ed83cb111a1aac415858b11110f2e0ed83ca88af076c322845685cb220c44382e50c16183461e92e48dd3142c30542f3804a029427d82b4833704e41ec818d00263b9435b93b1195213dc3ad937d0cb20bcc23f819a8d5318846fb838488e7168408d92f7065e1e9c08e84728d430b043ba469d82ba1a6c7b281648b2316443b7469b8a0a1b443b743f587ea573c30143f590921b440b283f48c070aa4a1e84510c063bc234bc45b1125102e316862908160f144c146938c52353c2de42e78656103c15482e68d1b142c325887909211a26048865e8bbb3c3422d452b8fb214aa29dc6cb0fea14ea2ecc76f29ba0b0403f45c79dd61d222e1c8a70c7622322b3c8911d2219ea2b0c6e10dd21ad416585dc883b0cc46a888a50839155eaf8916283a30744782810f05ca4b940e1441d884e107229dc50b0edd13be3618d8489d701fc0ae860c8923046c10484638a16117e330860a88b7196432b888f10260b2468084ee8093195430d804885fb06b417e843488b30b04305444f8fa2214465190871a76295c2cc859b0aa6196461886f08017057400543f797aa1df45ec43ab86a60e7409d428797b60a1c5c2438788a20fc21c1c50f138d0526311814901fe16ca1adc63b0e810c562ca85970c150c4e7b885d885c31854928863a84e7534c13942938922269a09cc09b02721c241d98a5d0e6509cea338390846b08b41d493f684531b0c395868f1cf23e8c6d141bf89860e8a0abc1650c1904b600d8e451f45039e91284e281b32cac45940d380fa01e42f1409b852a036409c88af0ef2039c096888d0766026c35383ad0b1a162c12a920508de11b4197832907320ec403f801b03ae034c2718117163e055c0e1409b81ce1de409c88af025a223427c80d903b2074c0ed81d701a6138c185809b087a4814229844f1002162c9df873b0ace08d412a834106f213ac4d8409b915e026c12a87b1070d026e0ed81d703b20714457888d07660024485809b091645fc1d1412d81ce036409c88af07b21854096863b1ed219143238597065e06fc0e281db0d3a075c057822908d60e641d783a70916095407583aa8453074c722818d0d6e076c0eb8437087a113c271827304aa0d0487a80a9045226c44c6880f157e0e4a139c59701d609ca0dfc139025a3da4197863b0b2e185407388af07b211bc72a8473086e481412a83b109c606fc0eb818d01d61adc139cab32b9104b607380d9027222bc3bc84f9025a06fc39691f7240a074ca87846d074e074c39688af022e297c7b88dc307061c02096c4f901ce036409c88af0ef204b4139883d10021a742ab4273825a1854457831506620cbc7fe811b1d4a075c1398255074e392c149412d8c2a22bc39d8ffd1d4a075c0968315065e046c1398255074e0d041bc82270527566c15942738b2e122c1d1804d07b2063435b83b301d60e6c11a84e3086e4a347db89cb13a20714496894708da09cc1ad82e0825b1cec24583a31ffa3a940eb804d031a185445783d9034e)) (q (ReplayFast.packedGroup 6 0x3e24ae2894923ae0a8c15a43fd84ba21445288cb11a4a1c0c54591fd07fa48647e2844507ba26d429984090ed60e7c5408b43103220f2204c8511f8a47f490c8445136a29446958cb11a4a00bc20490650c3221ac5a1453396e220c441e4409974e529c775883c87fb164c5c29309087a2d8a0f1c85114ae3c345288a191a56349454e8bc1167a2dac5d081e3073e172217bc01f10a229446958cb11a4a293c17b82e1183e00bc1fe8477082610dc52683491f263f44ae28409055e01dc0b28549108d05960b1815d02ca082400d8c0300fe1b443b7856d0b9511de17093e728222d3459a8b630d1603ac29943fd9a563494170802f167a2dac5d08b5501d6084c0dc89bf108211dc7fb42f7803e214452782f705520ff23b5cb39073e2d9a30cc33720ca03ac92c83fb0c311c7e2138b7a87fb21445288d2505ee128453c8a571862363423e84bf06fa1b7c25088911a760ff48d8839f16811b7e329865503ee173a23ecd4b1d3a2e921fec85114a2349465884a114ae30c444888951a7646c4909847d16822e5407583fd247d0aa620983490552152450842f7953a0bdc5d046cd87a23fb223ed1fd09422e0c681847d1a751a0e32c88dc8c8b066446e45cd81ba0ed22e4d06510d5170e5e6885514a232c46928aad173221ac8bb87fb1c7e12a43168360853715fc22d403b9a4a2e5c01d883f2a9d078e5e08d371fba2dac3fd8c4d1cda078c14d441983ee1f0c20c45498b2e185c51645339df6210423bc8c91635117630a860c887b2944692877b0ff61b32213cb81170e2d8c5c187d110b11066374860d02c6006a1facbcb172e0b5491f437397fa109a1add01b08ba222a18bc1f70a0a127c24b42a98552002e209800b1d9e1c7c10442a98826190c3208c0300fe0aa4195821d07e9002e209888b1d9e002c282850b0ed603e422895c485ef21445288cb11a4a2ef45e18b3d17222ff45b58c330b7a232491f42eb8d061b82061c3af114e19d421e83450e0e121406188491096173482b42e1a9c204ea102c533174505060ce869f2211007e52e8907003d03f65998b4b06e62d9200fc671003e2e8c5e6914d179603f45b681411e862f244288ca31a76295c52785531862296c7f682f9035a237442285971565050600f80fd16da2f345e5914d1746229c338885114a2295c6588f0d128e3fb4738835b085e196c405814105ee0ebc18b84850186212442584cf20ad05067388fed035a2a841e78a8b0bce23745ab8b3f1a020be4aa88577095503f600f8bcb179a45345d18aa11106026487a85971702037407e8f43179205048438ca31a760cf419f855308ee14742fd8fec81fb43d406e885114a232c417085c92bd5007e453867101fa21445288a571a4a30c4102801f05d63d0c53c84190b2a165c31d87ce8833510c50c8d25057e2dc45e9905f25822e1411d843706923a0c2f38dcf07320b545a18b5b1d5a232445a42eb8ce2081400f885114ae36345288a191a5632c469285490b2a165c20c863b0c7e19147ed8aa916e22e145a18b97073e0baa2a4c85114a2286469282bf172e2dc4254954f079603740ed83b102220354a9642bf8f9a0bec71889d71fda39c4626955503c60bd415f83d5119d007e4288a51143234945d394a7003e14cc60989d71fda39c45bd85490bd606b42188844840b220c87a80a901ba081c17d8ba70b2e553c5cb40fd914e2ab45d48bdb0d620814a2185c316e6228c42b86df14a2295c42185970b3234946958a1922ee30c431d863f1c7e1fec36d887d0c3a205444b80fc91470e7c1d58b4503b6447c18d420597b61ac45d48aad0ce221b42e18b7311461b7c2ca85970c7e3f6c5a28b9901d6215c5288d25196234ac71f87fb1e26081481948a3873e0eac06a8b448b87220c87a80a9074e165c06e8207004e24b44ff89cb0dc60b843bc95ea840b060410244198a66165c20c4533974e2d9c508937a8833104c453863b0d9e18fc0fb85c30c8a1de42998b97247e2b7c16a4099914e106404c488d94222d42441c63b13c11b7e5d48b730dbe2f6a1adcbcd16da18ec453914d1796224c738842f0ca6026417b83af01860a8c441853306b5191673889d70ca6201200fca4f174e007c5b386b11566191236fc6b11732215c254874114a1191e3bc86df1d1e22322e4c341074e02a493181330c9e50e220cc647120e229c2e4841885ef0bdca4b8b811d6e0bea302c4750a790ab61568605132506d630e81b506d9228648a89928ecf185c140447990a20a0632a859714a2293c52c83eb196226443b389f7050216cc2f78c6714de11e4512489f93f22942447c7eb214519f6357885514ae30c45288d2509ee45dc3e983e10cfa003c10a8a269113172c306864300fd1f4e357885514a233cc8bb90870dce1112314c6151d590046008820b1d090a06314828088832e84a458eea80db07dc87e83491e6e1b1c2ba816500da055c3e1844126a501b63e9887f00d91d1e3a381d6910f1f0c08785d690d7349440a87fb19621ac48bb886a910b07dc433830d0f8521ae36d8993067617842dc835f26fd08463588787042121a68618bc08423084437148679d16044411d8d570bad205671f881490c34bbc9b4873c8b97190422c42d78d96566c12b8e790e4a172c98f8132832f1ea44418c81032e1b143b8876f05ae30f403f4859807a) (q (ReplayFast.packedGroup 6 0x15fc72d869303920b243cf409580ee0ebc25087a90e921b1402a82671dc61cf43218641256a08aca0384b5012a0c063b794df27ba15b4726848e84cf0d9c21284610d420b0424a82670509071e01d86c50f52007c18082e1183e071a180c03b0942007c180861504f50c0617d86551a7638645ca42fb967a2dac91b8ba084f71b1413d83af0f52406c7718367084a112c24282a321cd09ee209843704f50bde9028272819b2f0459e8b6b17222efc1cf8857194a224452b81ad186251dc71e80cc855325c4448424f875e1b0c398824f0e21088e30a955a83e71b14301850b0c95071e04e81658caa22443e48686813b007c59e8b6b17422dfc07585970c524e2201dc03b179a02740b280a9038e081c5ed8ba90d623a145cc4165807602740b285e72931059601d809d003e059412e8bc301aa07ca0b2c03b013a007c5e1825d16e62f34250834d0bce0444acd8ba917aa2e1c383876510a21abc3e18a570bae30c425f8fc519e62e6426b820d1d09027601d809d16ba2d140b283a7068202a410390f501ba208c5cc409d82ca02a487a801f00762f0c12e821f044602740f9c1f310a1088e0b2803b003e10245e14165803e00ec5a28bcd17862ab44368b731bfe0e7c5288cb11a5605945ae9499183e084c1118bdb0a261e1445d8843175237fc5288cb1073e1d0c4354223913a01da0f9cbdb14ae30c45288a19179a510c5ea887d2bca5114a4f8cf305f206b43e281e9147d059601d816517b62d145b9839f003e2f0c2e18ba882cb007c01d8bc3168a2dcc6ff8a4f14a234ac1cf8bcd155a12845ea8ba905522e1c70f87e71f8a19f201dc16506820e9c11181f300762f2c51d8fec8077059411180a9040e43d406e885105f6294401d8ba683e7088c0b283a701520d04211801f06f607cc5e58fed085e0ee41c782db86024c320f9c01f02ca02a4103822306f60d0479581e308ee207417b82db03e6157a16dc37b08ee05941d380a90846007c1198a2f05b606c426583fc88ef05941a0837b074e11dc099864e88ef0dec0b280a90846007c11982db036213441fec01f02ca108c054837b04660b6c1dc842f2b360d041d388950ca62afc2eb437b8446059405490f5003e087c1fe8bbd229a02745e48bcb0682108c13c80a9043e0d1415a81e32b3643d477583730f86045c36a837b276e21ec30643fd8446059487a80a9043e02740548f430846081c1bd87791cfd0bde17d8b84813b4c8c98f809d04a210bc8008d8b28e1088e0b280a90846007c0e383fd177a088c2138476844705940e383fd074e02a42508bc90fa20bda0e3c0a921ea0d04211801f0f7e300c76781c71e56131c11186f70a624bea263cf2b01ee08cc368807d0eea1844282447d861a203c745440b881610f69028a40838f108c3df8ecf180602a487a8279038e087c29880f70da2179c8c543fd82ca02a4211801f07fa109c21e8477874e0d0422a8abf200a393c0fb92e9064910f600f8b3d177e41045aa83a1194a3994215c42f04760c92213c3a70682102c90281b129a64c32205c6cb1e56573c355943885af566c16b80cb26290ff60b283fd081343d4054821f0942108c13c80dd074e0d04acd82f7068a484c824852f0f8622221fec0a909420e9c00f904105ef087c1a0959b109a1b44706848484c34a8451741e3886e57120b2c01f02ca078c17b8261229a2f2c2f38b81183e03545e4834d0222566c383837390a23bac52b87c3186252ec2eb426185ee078c0b2801f04c2307c06a9443060b0d34088959b0e0e21447758a570f860fea130c1e302ca09842f3949716c64f9c358877b075639ba130c2f703c6059406a944304c22e143bd830516f10bde0f18165003e2ef45e08fdd16d61ac458d8b5501aa0dca0f1c165003e078c5de8b6d04c22e0460f805701aa2f2442887d11a76295c786889322be116a130c5e702c9078e0b2801f03c6179c17b8c1f01aa214452b834d2b360fec3298d3b04c22e921fdc111186236342eb84bf08f909860888707069a0ec469d8895112210bc3e492c9090a0984215850485ef007c0b281e30bce2a345b18b7b05ee0fec5c184271a750fee365885114ae363408883fb0f921fd498a8eeb240a19949aa83138e420c4a1fdc1331f36552217bcb7b10a2295c6188a8d01aa2e0c01e86af1a061f44427889083c7059400f85e716fe307c4288a57186203545df90411a06224c11d842f26a9059600f81e315422ef459f8b6d174637fc075839f14a2295c0438cb11a563c344a38165170201dc8a68bcb1ce23fb48fe865911ba340417c82f716ae1a4c4099551221e15dc33991571c0a0d842cc84c685ef01dc2e441659bfe296468f8a511a5632c41cf80eb1542015c90c8fc51c3e0cdc8fe844507ba0f8492c868b126a235448283fb0432501436c800d0b7a041c2528e1080ef104c21b8a4d06923e4c7e895c5055e01dc0b241e3803e21445288d25196234ac50c82f703c60ff41708c1f005e11dc21b8349040a57141488409235e31345b8440994a234ac69282e1005e32c4436843d05aa2d6c0dc8e970426210477d87d508150ff600f82f703c6214452883fd2bca17248fe94450812164c2fd89b50a6620f42e5c39f1685102600f885105ee078c1fe85c9293e51148fe8a511a4a29e438f85fb081226d429945c9875e104c21b8a4d0692) (ReplayFast.packedGroup 6 0x165c6548e1d098208ec27082850666081c311882c84cf104c3f941518b2e0ebc0d38f4310ae294452b8a4f1a4a30c453c815117922f2c5b68e1d156608ec0988b8082a3069c42b8a5718622944692859706620544133885714a232c43958a4f0b2e45dc55987e909be0af45c1415196e205445cb424b8b2e3d0c4c9892d1352283452889ff1396215c53c821d04962cfc6ff8b6c8497200c12e824b04cf2d945b78c5d1c3a081c11d92ca84971cac3fd880b073e0d4459b8a4713f908762e58b70834f069c1ec41c783a610fc23841c1914a1d243dd8d510e7a36c20dec09502f70cc439a812482cb1144237415189520f2a092c3af01aa06f204ac095024a002c0b28539013e04e40b4815108ce0f2414a8e5d07450596005809502a2119c14a84a1001605a40c686af0792108c3e883bb074639743bc888b068209e46ae85970e79054652e809502a2002c4538bef02d20634441809f07b204e404c84e3052a10a40a183a282a3229c6e54095812a297404a890700160a540a8800b0a720f6409c8169012a09541e480d50746075c90a813513fe1b3c62284e913ad0546005809507b204e40b488a704aa0f240c68295075e3a0c2718337074648547fd89ff0d9e3114935409580ee002c01d809f07b204e4233825507921c040c6829502a2179c1d184e307823e5404a415180160f64380818d0d6e027c09c84670792075c2e484e3066e22041d180958d6e33cc72d8a37146a45044978a190b3648647e284c480ef002c1e481690076027c1ec846707160a5201dc03b0016119c14a800b04aa13c420983490bce01dc2a481d71396479a01dc00b08ce0f24250818d0076351410e403b80160f24250818d0fa2097423381690d5e00ec0fb807709c6054404a811902220e941d180d712ea15fc3e188db0bae013c2724151801609542338295094206340b4803b00ee138c0fb86af07921f44214809502220e8c06b8e5d19e61f0c3c7879107f6259c83285e911250256005829504aa075c0758467094206340b4803b03ee1abc1e487d1074605bc02a8e5d0ef20ebc1ad917b0c2a0a2c789823b13963184681403b801635141e44027977a2e8c0138b3e80632efc5d28b41004f185c7fb401f874e0d042058426801700ec013800b0376049487a80a90382089c0a880f68017009c01d801f00620594005809517b625c45e18893085e15cc08880d503ee0dcc5ea400b80160874a4c416582f600c4013803b003e071c60f826716f22d34428857f14ae3c3447b8165170a39c47f691fd0d05071e00f817b006200ec12e821d12e2092c44888930e02071c4288a571e1a116c2bf837b214d092e2098437149a0d240ae81e3127e4e2439e85fd0c0208ac15283ec843b1ea4362800b09421d2413d873d0c8621fc95a832b043a501c6e182090601071e4288a571e1a533c5d292130d2e34ea0bdc1c7003e092c5e0885114ae30c47f6842f02f6009a125c01f0062009c01d800b038e2dfc2509219177e41044288d3b1126295c217843318622114389935482cb002c3628687182206443fb8717262a07dc443400b8f52002c39e864103e5027660b8b6a806300ec00f803117862dcc5d486550b2e185c04e82a916ba526483c84130692227a04ec01f00622f0c5d486170e9611e2018c0270232007c0188c1f02ca067c04e8eeb075646ba0b2c031007605940e3c01f183e009c0cfc5e716fd059636281648063009c01d801f0062067c4b88eea833f2f044288a5718623fb4217817b81aa0f349aa40318942214452c89f702f619547758d3b242600c45ca417b80761ea425080270d8a007c2f38bbf1a760d34088959b0ca61c1c2eb80a7093e52ca04ec6551dd61f643eb94d91a7e3b8444a819f02f6160a013c03b004e049405483a7044e072404e8b450076009c0928b5d074243d406e801f1786021c5d44027813a00ec0e38027012b099ca4c4027813a2ea40e3801f17862d145b98dff14a22864695839f155a00ec1d78095004e2f6c4b8877f0d16224c44882cb0cae1c045ea806d0d6e2e1c70f83d1225a17a20e3c01f013a2f0c5a28b731bfe2944658889c813b00ec04e812501520e9c11381c70393082415941c7813a43d48248a4d007602a4117822701ba0e9c0928341003e03340e38eeb0a5e529a0e3ca9d17822cf469b8ba116aa2dfc2cb83a11d2a3ab44488a570c3e3c34aa886f11fd9033621187a90d8a3b8c8c581950a62184204ec09d003e0334170885514b2347c9fa8a571b1a3c3460f81c70076099ca4b941116c62dfc59a8b4d16f21f3473891fd22fe15fc32c81c90496204a133c413149a0d240f1815d14e624fc9c495ed0ab61804a78409d803e033460f81c7013a525c7858b7e813b03341708855149e071c209834903c60a4404e8eeb0a92529a04ec01f019a0b8442a8a511432307c0e38bc11a6e0bec04e8e710bca1de43af424f873e268a066c2670076071c4b8825d003e01541278851019a295c78685c9288a412c22d857f214e533c1bdca9116ca2de45ca83370d6e113a133c03b038e007c4b88055049e21447758a57149e2f045b58ba1177e30c47388fed0b2e1adc53793b10cba2acc0fa41c7803e00ec0e38077012a0b8460f941110aa2dfc59a8a5114ae29646588f0d1a3e2d345b180eb151a1b143a586d710da1a1c5bc87c922fe)))) (q (q (ReplayFast.packedGroup 6 0x1c0c338880316ee2db45b38b3316ca12a44288a5114ae34946588d8d07be021484186cb0fd62d2c07e8c95002e12fc2a389c315563e8c73c899d1b46132423a8114810b00045b68b7702ee3924701407788220592005c85514a234ac65880eb150e1b6c2dc848d0015009e4578331075e071c2c3401f86621cd46ec400b97e6437419c833b0bc100060008a5d003d000600f80011106002c14a859700ee026427188a717de027c013853907b204e40b4842901520e9c10380b30dc6076c4ff81d7188a073a03bc01f1b9a0002005c01f000237340054001803e241c000800b02d20a5412a853900160f24013848b07b23bcc4ff8c45003e027c4eb8c4d09d20a4403b85970d9d01de013848b1de627fc8868ab3066a078c2714001803e241c00081690a72070414a82550b2e009c245801f01ce084c55987b8800300040e0406d8d62215c5288d251a5645dc412905e80cb114400d81d308d90006000801f004e1702000c01f004e0b840008b5716b62d44358859717e648948da4001804e0b8400f922500022f2c5d38b71170a2d0c109833710ae30d43454001804e0b840008b391666206c59f4001803e489401382e10ce201945508b6d17462e0419b80eb0b2e3fdc42b86230c3e294452c8cb11a56432c68f85b9216e0db434f8609124a239c0008103039a45fa032c803003e19c401382e110a6294452b8d25196234ac6c68211005e01945b38b650b2e38fc254804d252e1f7c2dc406590a62944692821114ae251c69586b10426206c03286e5171a387c253808480cb214c5288d250422295c4a38d2b0d6221b440d82130dca2e34371930f2056129c24e82ed063e22ec007895c807f01941ec403ba6de21aa010c65510aa319c2a8401f803e00841a083a7114a21846f281d5032a14fc3084021807e119c00f80210382195412a88a50f663e9c271833700da0f6401d8065831a004c35b81dc807f007c45280210f663e9c0138f79007e007c010806d114a1ecc7d381c1004e00ec032403f807e2daa036c8a5004e320488c933906cd019687882251dd500fe00f80210382229401380650d8a065c88c803b007e1fb430a85f305f5019600f8021178222943d98fa7065a009c1d581c11742165c01d92e7177d00ee3d988a50e5a1b0c52a8eee8043007c452802700ca01b401d8413086e29341a481e30bce07047c48a4b05c241c4237832f056a080c7cf93452356008410082bd0ef220a46c2885714a2293c6928077012a2daa03bc077012b15242204077977a2d5445a8bbe8077009c7bc8065004e00ec0368077292502161bf804d12be47ca03bc027075621b4878865517022a345a68b8527ce214c358889114a22c6c3f187e10e9e34ac4c8878519c222ec46e8843034a17da036c01f017a007c032802700763de43a58803292643c40678b7a80cb007c042825502d214e400f84670076195403284e3149a179c0a381d7052a479c30b80fe80cb1954042809b004e122c19b8065052a185c2cb88810e8d019619b83d9031a004c45a89ff18c23114496889b26161f742cf859d08660b7a01dc1c1003f002c1e4846700ca0f64785803b003e02a411383a7004e0722032c00b0076007c054822f044e43d406e83a70682108c2338ee30c2a1cf414a80cd0b2e1524ae4403b803e002c23383c900760f64785800b004e13c40fb84370e7e01b200fc00b004e01dc21180a9003e027c449842f07720b6c192401f801601dc1a0802701520e9c21184670792007c0c6847d08aa2afc6a281f722f500c615b86e711ad009e04a83310062009c3d9873b22b2297445287b3071214dc6874031914a108c6918cd2804f02544528027083a03ec05781bd00ca00c42e38ba0806302bc04a88a5004e107408281bd01f601942f387491dd600c2082c0fb004e0254057809b07b2119c14a8169012a107445283a30a4240345038cc31d261d2207dc095037a02bc0138105010a1d2c1e3841d0662229440180fb1742195477588950f9210bc242846b0dde0d9a082c41d0f3503ee2f380cf006300c45de40cf8ece2142018c59716d62efc5c8832d16fe1abc24491eb12560d8c7434027815e0df40de80950062009c0fb88a5075e17243ff87c30ba2173c1f4860b091e190c75040c39e8610a40b4825507460a54290809b07b2075c0c68013201a033c075867713fe281c2cd8599098631846228cc31c3a1d743ad8f1303d2146c0a64027806202bc0de809501861724013844081873d0c0b4825507460a5404d813503ad00c604a88a50f4600c43a4403f8f461fbca368fb1159500c60de8095010a1e8c0578331114a0ebc01f83670826009c5d086551dd622543e4842f0dde1212013c02716d62db43b28b6e804f165c01880270eca2dfc5c88c33091102be04a80af03b610741e385db0be2429451e40af812a229406180af0c760b92057c0c3075e06f404a8907034e3d0c02a8331114a02bc5b38a1117462e9c5d2876b16f6215c19b8a5114ae22846928d2b186216546548e1d097e08ec2e782850c1e081c372864718b502be4528331075e071c0d3867104960cd41a28151003604142c583c301f602ba0a8c8a5075e0cd41338597034e3d0c02a833104ba1f240b38151043a164c19b833f067a2db45448b6516de12a40a187850f0e09ec5068d25196223ec31185b284f7) (ReplayFast.packedGroup 6 0x4142de88750f32376c0be885b11b2307c8418b6e805f00040068803005e2f449c18bbd16da21547648a511702339448c887510e21d2c1fc877905021a74303402f8002003409a885514a2295c6928cb11a56363461880cd007612a401780ed17b22f1c3578f2d0e82210c47087d30c5a0faa066c00d026a0334076c85514a232c46958ce51afe03b4692802f01fd03b642080ec819b003442a8a51026a05ec066413580022ddc5448b6b16ca18ac42a8eb5095231c45288a5714b20fac0bb87990f2e381c41f859b0b3232c461889f71d0a16f46ed817d11b21d545b79083169503f6315835906aa34f477d403b900621545288cb119ca34ac01d8d7f01fa51f407680ff81fe215207ec85514a2210442180b28077000442a8a5913ee295c6188a511a56349455a8bd9178e1abc8bb8f2d00761f4c4c992d10cb23cd41f586db206218b4199403b80022f1c6798843066e00ec5c5874b0bce03f45a440ed907e1ad43598039036900ee0008843108221545288d2b1962349401780b3178e00ec5ef40e7915e076c752936d06363ff2061c33700db179c271400d800200340b4806d031a1abc14a82550746148407680e7073257cc2ca85970c7e3f6c0eb839b091622bc0618331038e45ecaeb81350f4e1e942489205031d04d631f93bf0d3604542be40e78002063435783b3085219c440180e70b3616640a78151041a143c0b08215026a18cc1b74161880e18d44e94151995631720a7c001100619c421483b301ce165c31f859501d63f6c0eb40e78d5e1d0472080e7125a463490d89a9141a18cc4ff879901ca218c62e820d00cd03b6357829501da0536421835706b232fa076c6af052a210c3a08a0d10c626a419b84e3100603b44178e69197e122c3bc8139040e10dc25680aa81db000419d833910861abc14a83b3085219c4076835f06ba20b48d3863314ce35fc03341358b361b6c2f083330b7a32ec82d41058c662022081c4070c6a03b434040e7880e18d40768cb6816734946588ce522ee264c6bf8edd10410036036800d1746245405940bd82221c1c18d40b380022eb45b3885114a200245bd80b3017728441d540b38002200c3388a9516ce2eb45d28b8d10a229440048b7b117a2e9c52b8c31149e3cb427b8ce51afe363493680b306fe255414f80bd0b2a3cdc8ba86d10176019c47a888c817b214452b8d8d14a2421c4cb833b00cd02ce0b68fc9080e3ecc31f81f71c0e1a7422e406780d60ccc4e484e10b0a127426084dc801b00040368803016600345508bd100ce02f459f406780022f445c9885114a200245c08a57186234ac6588c7d17922a84338880301d60e1431f81f7009e019c7fb804b0c2a3d0c306809582ba3ecc34e4067800203ac1cf8bd11542210c819868b080a0ccc36d81df03c238745e588ed1d96185404a404f8c6612944bd404b873e21445288d2b196231f47748ff728ea421c24d83390676003c270836f080a012c531400d900619c403680b300ce013c42886af14a2295c6928d8d14f2039c6728edd196234940069177132e21941d5839f11c205dc1848b36809f2a945ca84a910a2013c528883f0d6a1acc6928cb119ca553c1ef8d7f0c39019e000867110062ad45ce95a717b21abc027c8511d0a294452b8213041a08546928cb10e82363442188e10db6019c46a89c306c24a5c0c09259009d03fe528917701cd03f6000839f10ae295c6188a5122ee34ac6588d250d5e03ac55a8bf3228e16e419d84a3001e1474511893b133e407c6a38a7d03d6491474b82cf0f39039e4288a5119ca35fc6928c7d20b60ccc36d90870676178425e8c4081670004036880316ee2a244288a5101ce046405940e796de2d9496a885114ae30c44318b6d1d0a039c5b284a92a561de410380fd01560b8207ec00116ee2d944288a5718623cb4254952b0f2e1de41668207100603f4055c8af06620ebc0e392cb2bae093405593be81fb00045998b7716ca214452c8d1f14ae36345288cb109522a243388b4b01fa082c64a80170a96270c31f81f707ba3cd46d240a98152214207dd2091129039e0008b6d16de2ddc4288a5718623cb4528926d19ca4b5454481771dfe2464ac1887311262244651863505961c6a036c06d01aa1702066c0011a5632c46928bd1173a569c8bb807580022d84a248075222631748c4920f232e14a4167861c817b214452880b388ca02be31f81f71fb502a62328a50810b18fc0fb85d080db021414a81d700da00041d1825502d20ecc84180a90916138c1cd8a75066e0ffc41f8eaa80db021409c808503ae0a5412a806d0736009c245406d84aa03ac00083b30d5201b4296409980022eb40bb8ba30f022c6c5a8922114222dea04ac60b0a0a055a042c0010ce2021404a8a9517462ce45d68dff14a222f40048ba701522dea04ac09521060b8442b8a510152000404c8b8100122f4204ccd25013200249f38b4d166a2de44df8a7481531fac365908329ee5374acd823904ae058204cc00116922e740a78b60812b00040058bd1167e05dc1cf80eb24421aa45c0806d8c7e07dc12f400b80da05dc0058b43076e2cda005c177073e37fc5318a5114b210142038d251962339468f83f5003a24649fa800b066501b60008ab517be2d24ad3839f01d6215c0368a51171632c42dc83850b2a18fc12f40858002)) (q (ReplayFast.packedGroup 6 0x7a6000949083cf00049fd416b800205aa0f1c0011569077e0008bde83bb00041df41d580020eca0e7c00116ed07260008b48838300045d641bd80022f8a0dcc00117b106d60008bc6834f000432841a5800210b20cfc00117a1065e0008b60832b00045c5418f8f321d5a03ac36f1a020be44d08074829b22bc0a640bb8caa02ea0b3c7970c5e3b2a0b2c61b02150586329848e82a302541f88acf08a21f0c285848e829f00045ec84f707c224f41ed89bd17be4f7c7ca8346829b4efc2e2858d055e4b84675414b8f3221cc16586e2826b214c52b8c3114a203f42018c9c81fb339450586af09ee49b446c85e9006900c645795d7106620d42c5803081e700045e8880317be4ecc34a89d71ce23fb417a854f0a3206b44e040ed80022e72066c7930c4a3b2a05fc00117a2294450c8d2517be275c73885eb057d006600c8418817729644fb8a5119ca3e6430d87790acd016602c801a8167076403b400d809a0032048c2af083100f60c086e325ae0b2c5fb40318652006a017c66b0385003652c8d1f06a20dbc49288fd19ee03ca005c001001a002c25d800100160a541d98169001a0f2401784670ad20e8a017c0310002002c0b483b3001a0f243c6829504aa00bc533871d139e00f441f85210dc100f614a8169074614842ab402f80020ecc3c68c5f005d00c60058169052a003401883c8807311142958d33225500c600083b304aa1e3401c802f14ce00c429680dd01d643940eb403180021c741d98a8b0062122c1fc9592805f00041d9878d28c221cc27183f9086e0d24018802f07de27fc1ec8291188a49d201cc5970c42317caa28a670e3a273c01c85b3094621dc8d986e3080a1ad430e403180020ecc545802f091639f41ec400b80020034018945900020034018800b007a2f449c18bbd16da2f345e4885103ce31f45288ce524ae024204cc597055902460008bcd14b227dc5e88a5119ca21c455083510296267c52b8c311e1a0fac65291fd280a0be46808075a5160d3a01ec00d0062002c03a803d01fa02ca01ec001001a002c03a8031156a2f1c5f18bd9007a2e72018c0010e0600c45b38bad012200040188bad17462d9c0068ba90f1a002c5d08ed110a6186c5288d2519ca0024439869107f200bc102403180020034005803117a22db405d800117a24e0c5de8bcd10aa3b24528869119ca32641eb925700022f445288ce510ea0fe448c91fd07d650146338655005d00c6000800d001601d404c803101770eac54586390d2102de0468a50816703b403a409980020034005807500620eac1cf80d5169101d60008b7716d653945b9400b8002003400594590002002c5d68ba316ce00345d4870300ea02461ce8639261101d60008bad16ce1e3454a86711da2214c5288a571a4a33944c88009117a251c6bf887316f6101c5088b512a1649bc58d917917ee0d44199883f10821acc40883d3088a26cc0dc84f5017e19742fb402fa9ee08247c982b10d56232a005c0010ce20034017800b00ea2a845e88bcd179221449f48d3b18fa294452b8cb119ca00247868c3107ae495c449806b06fe06b44f6898b086a224c0d680911a020be4409870b0e1e1204310865e80eb0004005802f001a01d41d5839f017a5082040c0911a0212aa03ac0ed0002214c5288d2514f2295c6188d2b220a2f8c5ec88932a76224492d8f2d035a154c122906511b9002e0008671001a002c5e8802f172631f45e6885114a233941eb8aa124ae0d444928cf700122e0452c8d1f1516179c5ab917f167d002e01780310756128406a800a806300bc0768001001a214c52891771a5632c469280b7173a569c2508074805f00040068b7715122db45b9878d16ca21442548f2714a218cc31a8d2519ca458c43982cb0ac2216c12e82d8801b0004018802f07660a5400684670c5609540b484290166063435783a30a42437c0a695f30f321e5c2cd85990132097404081d7074a179c4b784e309e616ec533408180021abc67983b30c5603ac78989cb13a232c46308c2913e23cb462e8e2b041a14f2018c00d005e0a541d1825502d202cc0c680010766119c86f87990d5e54043158429013200c40818e4101020ccc0eb86db0bce083401484e28063030c01881d681670034017829502d20e8c12a817b0133119c24580610c92138c2f381d6810300041d984670c560464075868107f20ffc271843700771bac303403180020ebc35783b30c56210c19b8339067602cc27189f1141a10dc6ed8e2b1e5a1814242402f800200bc5b38bad10a229440048b7b017600bc5b38ba3001a2e845c6880301321d2c0008bad16ce21445288ce51afe3f2c54a8e9906a228ac4ad836f00122dec52c89f714ae251c6958d2514222d44a8591f322f2483c0268589001e02041f5836910de22d2017c001005e00c45e88b6d073e2cfc4288a510012179c5c04031801a00bc1cc803b075600c406680fd873e214463e8a5114ae349465880091b1a29e407f862b01fa491c4708b790bce2cda07fc19f1679033600f80cd00a900c6000802f001a00ec1cf83ab07322d24066800117b21abc5ce839f16922f1cad38ab510a2294469291a30bce08341ab8b8b006257ca066c2510b0e10fc9a6403b80022ddc5448b6b16ca18ac254885118e2136c5288a5714b20fac41f8b711962339473d8c3113ee) (q (ReplayFast.packedGroup 6 0x1edc0ec806310a902de198800b0e76008445792ab10020c4418784ad00aa0a32056c021001603140e7885314a2339405b80ac81f307dc31f84630c160fa428285d7022e44ec08a40b78f421b1445781f7016e213430a811b02b221d4197869b07f204743f681b6818b002c010867101f206e40e080ed032a214452c8d1f0fce042c7fe8197018a237c7528f3522fe0722085c7a1115e1cec19892ab00521f240e98893085e507207cc00b00421d2c45786d7100602b439d88531ffa29446728d2b06aa002476e8c8716f202dc30a811b10e20aec476804f1d4a2cd205bc73b0f421b140fb863f08c6182c30694070dfe29cc3b887ef103e0612056c7a10d8a2b9c6d44091a5c201fc15084b880ef0cc411888af25c20a9c3db81d90e7201da031d221044a02c2015c8af0e72481423840298f4200c2010c0210052002c04884670caa05ec60f810b07b23bac3f087e3112a191405a40298042002c048872d0d8600a460f806309c500a60ea8467052a18ac545833104aa0754005872d09c600a410381ee804302440058021005605ec60f8b7f02162f0442a8ba10b2e06d4310872d14a2339462f8779140a194c1a480b50bce4d1408b80ad0a89021e2a68ebb06650106310859710aa02dc756402b804206d45b5800b01221cb4361885514a200245bf8063036a2154528800915162dfa010c091001600ac0e780f90382021c07581c90042010403040f98056002c048872d0d86039460f819500c7042c03140e58e5a0cc4092402b81221c0c401802b00062152015c00b01220394015810b0e5a1b0c031cd850e9a11441f180a10cca03e2015c0e5183e002c048872d0d861c0c4018b7b03d2215475a8a5900061de44fb874d03ee159405a8159022e3d7c2a240038c3629644fb8d1f1a361954024889118ce0fac6ed80030056018c168410b8ab229cc89140f99b0a07dc228801b02c6123c30682010a62069a072c17b0123002c0488c1f01ca0a5423381d5031a0bd4271846703aa18ac0c68cf302c2165c32a810b112a319c4f7907711b903960488c1f0016200c07280f916d606d454e8b7f10a6294452b8c3106b6058431085971fee119207cc091183e0394005885514ae30c407c820d037233cc1ac822b10a903e60488c1f01ca215452b8c3114a233946588d1b00161b5c401862b1d6a33d443a83f9063a0b4c5b78b4b05a21134329865516e207dc07c42d394a23394315887507f20b3c6588cf514b227dc69586d710063f2c1b1836717a62d642f3854d168203ac169837686cf29446728fcb0c5621d41678a5913ee376c6588cf506ce16f42f3836486cf295c61886d70a4e0d3c476436594ae30c407582d5089a2cc218ec85514a2339431588751d6a0b3c52c89f71bb60fac6588cf514ae30c44a38c1f169a278c5b1844d1f9623b429392c50b6616f441f80eb06ca2a5c2c140e5801607045d08ba516f62d444298a57186211345d3805302c10246048829508ce07540c6800b01ca0f3c17982f587b2026c00986b71c8e224c5348a1d0eba33cc77282f50d05039623381d50c56063412a800b0e76138c279833707fe00a45338a690d02081c50e80e51f8a33cc47983d900261adc7ca91d522820c721b1c8030e9623b429185270cf616cc32985950b2e03e21aac1c100122dea0b0c6c50f4210dc0b0422b886e200c3a586c50f421d9c0b0c059012a1f243b494eb11220b041048160812308ac508809106aa2f048818a9d036a2dac4348893035a21545288a5919ca347c76e801d20a60f1449481cd079e179cab980ff18664d421aac2f30015016604a94eb0ee21dbc2ec869b055e142c208805885e71e8417386c5086e0cd401d84b70606573c17992e081230cc4005873b10aa0d540dc809103be3e548ea842f06c307dcab98335007612dc2ba92e10a0e132c2598496812329644fb88030e961b143d0876703ee0254048865301f21834247853125c1024644885670f921854048877086bf0ebc21b83350ed213ec242435594a23394315887507f200ee21b85e7007503e604a848f0a0a142c07c8386845708ac5b581b5000e2dfa115c22b06aa2a245b381cf16de2d8c5b888550c563ad45288d1b05a210543c48ce50cae44bc2f491d486ab09741af80070372077c35b835510a90d7e0f48195151a2e0c5c2885507d6295c0318c310cae0d3a115c00b0f421b1439d8da90df61b24115940723150d6e5df8bc1089a2d521acc34f03bd0d5e429851114ad014e67086550c36014a1aaca5114ae28646188fc50fce053a1a7d1d51dca160470e434b814a1fb42e24347886e3ac219dc3f9034710dc1a485e70c0e0fbc7c481a308dd0cd61a49573068a519a069c17b183d000600080d2865b00041fb431f80021a8a18dc0010bc50c26000866c8603000484a42ed800240ea172c0010b7d083e000820e853b000414e42df8002482a0fcc00103f10b6600082d885b7000488242bf8002508215ec0010d310ade00093a8856300047c542ad80025732154c00107090a9600095a6853f0004a90428b80021a42142c0010d790a06000953c84f700048d142678002377a12fc00109f109460008f32849b0004a0f424b80025162122c0011b4d08e6000916c842b00048f8421380023aa2108c0012981083600093b4840b00049ef420380020d2a0f5c0010975) (ReplayFast.packedGroup 6 0x110c2c740018016000439684ef005e008401481d30cd200b401f829503ae075412a8b1f009e138a01fc021005e000400586d7100600fc54481cf16ca2d9c310859710aa3ab47038a51149e05f46588ce508ca16cc77488710f7a0b3c415854b0d7e23b201fc00b005219a40e9872d09de00fc027c45114be012e08b8f710cdd00fe00580290e5a00fc3db866903a610fc08b8a5f1ee2054c0e1403f801600a4401872d009607042cb8195066e00b40e485b501d632c469585b9012e1a2a016c72d09de48140164029915e1cb427786c3003652946e88dbb1576121c85d4001804222bc014818d04aa075401f802f0ce2002c40183a3052a18842f381d701d64a344e589d113aa31844c789471b1a244c04786c50f4216bc03b86750332074c16e843b009e1a9c2458001009a04a408081c3028e05540b58d1d0bea01fc32d84e90a6a018c43c84bf092e057a047c1d5251a272c6228597031a10a41ec813900261adc72f892d0eb610142038339011d0216050811708863a9a031c183009a0904178870e805300fc0178029039e2a241e7802116ca214c5288ce500c610ec016808480c7073c0108b6510a629446728a89079e018c042cb671666165c9488c5f0a3e010686e87bc805300fc01780210ce2002c36b802903320b7421d8669005a02140e481e301da065c0e08dff01d6165c5288a591fee51d46958d1f0c46126c887804122fd021600582dd03a622bc1e786d7100621545288a5714b233946c68d1f1f924fd40468ba500b21d2c36287a1010a013c746408d996202349464085971a2d4459c8e071d96101447685270a46449a027c58d0ea601143b4402d8cd2074c45785db021e546435281c30b1a062c18d4029807e00bc010867100161b5c01681e3037203b40e0859710ae294452b8a59196234ac6188d1f1016179c02a81c901d651d424d8029032e45fc026910f049e0674020c1cd009e003c49340298e760cc401481df1c3a08ec146402d807e00bc010806310aa2944658802d16822abc5d2402d801600b402080778d8a575c03b87a10ede011427f876880ef575c457801b08a20ca405987b70299010642a8a5119620f3c02083652519018e45785db03b60994194907113f60fe466d90a4805b200c50886210b2e21547568a51005a0232020c3cf1422016201fc04109c6095401f802f0042074c457866900ee176ca8c810f0b821a942c68331027e0c6a020c02f00161b5c4018063007e00840e988af0332028c017867100161b5c0208337000e078c0dc81c10b2e03b442b91eb14a21ab435d86b70cd232c40ef880b0f42013c0e485db021e1a942ea800107d20344269404f90ae296468f8a511a5603aca3a868b06d61294165835106fe249449c81cd22fe0862020c8030082065201fc04f09c6002c010802f04aa07541ff8337031a0a5431080770b821cec01f4077852a075458f81d6807f00a41ec8139002600fc35b8a16809f00bc00586d71006013c031ca89039e2dbc5b18b6510a6294452b8ce518621f9c5b3851f18be4a44200840301de23b2027c02f004219c4005804f03c606e40ca80ed066e07042cb885723d6294452c86b7196234ac68f81df101600a439d8ffd032e3a940e480eb28ea013431884a50282093a027c02f1006012e0038041951a01045bd402f804200bc025404783ee176c023402f80161cb43618d850c7e02d4902874d03a6045c7b8802e808f513c02380848097012c0c6825500c60084005804f002601dc245804f01360f6414a863f03ee04941d181d701d601340b0890b141a04a470e8101047604f20b0c0eb0d6e32c46958a1926fa1d6c14884e90c16185431e811b0b6e1edc9248843119902b635b8095141a218c1a7409599ca2864438875b0c2a2012025c04b00c62dbc1e780210016013c5b8807706ae2d2a025c0630042002c027807700962d640dc8ba5009e2f4c5528671024a2e545a0885714a2296463e8ce51a3e0074829818480b32d441ab8ba6809f1b143d080950d1a114402c94eb2bae082433185a103e6046a025c063079e0084338800b0c7e07dc056811d024a01dc02581df0392065c0768dff009a295c52c8c311a3e32a470d824e809721545288a5714b233946958c311a3e3b749fa836500960dac2028161089a2e5c5a1804f030b45fc1a8892519ed05865ad86b709ee0d3a025c85514b2347c9fa8a57186207dc4218ead0c2a182c1f485d70202012c2268b9726222d0a025c84310822d3c0258b3080ef08c439d807725c218f43db8760824b18fc45781db2a32176c352858d0b16046c9708451223904760fb863f012a1da42d0860c815b0f3c5088b5110a6295c618844d02c22e9a031c02100c602b2085c8af0e760cc40e38028815b0a540fb863f04aa138c0ea83ff066e3f6c0eb80eb0a5a1a043bc809b0c2a03e2031c0210ce202b40318b6f16c62d9477f8b710d6e328c261810a80c7002c01080ad00c6078c0dc81c101da065410281df0d6e0cdc42b8a5114ae2964695905f1862347c2cc859b0e16218c11d811d1ffa065c1838ea50866072444d81a122fd0476457863f0e760cc408e81db0bb60f1c35295370235047602a81c9119a0a22085c89111261f9c219884480c702b40318855018b294452b800918622e0c5a680b7889a2e12031c021115e002c19880b70ef2))))) (q (q (q (ReplayFast.packedGroup 6 0x10c4219867103ee21142a1876d0ef2537c282885c800f017c013800710a6294452b8ce51a560024786894718620f5c6438b83169a02247e480cd06a2261c338808d8fa23294448865d086a315c120808109061364387408990a6002c000863f03ee0314362884d01120562003c08d00be009c0038853019a29446728fc910a629446958c8719ca0f5c1a8895b14ae30c4786800904ba002c36b8001000a1f446528237050e224421788130ec612dc3a88475048600a2046c08d000f001c5c1408d804e18fc0fb800b00be00040028ca5050e10bc36284b701131414305848f023618f472693dd14ed01861e782e90112237463f405f80022f545b980990756214c52b8c3114a201841e78b5d00162ab45d4808d03ee0d2402f844d17b502660008b73013a0e7c5a2809910a102760008aad16e6009c005885514a232c40048b87013a2d1450880eb011a029e0fb83af086e121419a86c70a0e115c2658223092d02760008b7310aa026652880090bce2e1a014c37f06de24e404c40278052000401381b9037a214452b8c31001606d40ee82db03ce307c69d8cf31dd60d3c32981f70346077c97086c5058e0b0435083e7091d00a612e80270051026610c95790a1d01d65d0862105f5009e013800103ba01d454491b116d62dbc5b98eeb000a34ec2d48b710ca62d8c03b81a305c20fe49708e070c2a02c203ac099014e307c01382e10002077403a8a9d208202745df8b55167a22444298005194a194c0d68a5114ae2f046728f0d128e0f5c0d183f925c2381c30a80b107a63f2446e8d0105f215dc04040b183ee116203ac099014e009c1708c1f0002077403a91ff03460fe4703862b174901d617088530fa232945288a5714b222446728f0d1862347c32c865707ae3f2c08f93f500ea2372053c02705c2002c60f800117aa2f0c5ae885314ae014c618844d17b61b14050c00106ea526204cc001004e02641cf8b4516822cf454087d1014216a42c940a1967a3bac03b40998002026400583af03ba009c0508bbf10a600146528a51178210bc00484b705462dfcacd834900ee0d7c01088eb0045028604c80270142169c003805300ee2e0a050c25d10a61f446528a5114ae3bac44880091e1a01dc14d8b788133009c0008bc3168a37fc0038053170e01de21b833503ee12dc28684cb0f5d01b62f381e680c32e1c0bf8b5c804f009c60f811901fe179c0008027183e52644f187d1194a224421786570cb238dc17488dc807f18848ab8098806711ec27a40278066009c5b58b6f00022dcc54485e70b522d8a013c0330bce009a019c25d005303b40dc8001037a06d442882b1056e0c042ee8a56804f00a40138111069a1c1cacd8033000221445288009050900ce08886c510a2294400480330077014c5bf4033800200fc38280a6805300044288a51005200242f382ec8053000412282db033e0c140de40278052179c12e8001004e06d40dc81df032a06f442986b7194a294452b843108662864618814e805300a42f380268053002c00082db036a06e416381bd194a3bac448842f0ca612dc08881f7093e175a013c25d0002214c5288a5700123c345c38b7f17062de4652829b1a75000601d80330002009c09d802900b753843a28254805300cc01d8029001500ee01d8001006605ec09d82550736075c069806c80770004019817b07560b841cc8c1f16c6079409892ff0fe2095c08484cd2aba002a019c033007609540008399115e039c0eb839b09160cc40e3800b0e76042c1188055052a0c9c7ef80eb0cea006c03f808f0b16046c864403b806600041cc88af01ce0b84198803b039e002c39d810b04623bfc02a83271fbe200403f88510ef207640584037880600da01dc001073200cc45780e705c20cc40e38803073e0724540800b0e7608c43b58055064e3f7c33a801b00fe02a42c5863d219100ce000803b04aa002c01981d70736122c02d806114220bcc075808e80c300ec233800b0066016c0ea861b04aa075c2798a67139e479c14a405b80020e6412a81d70736122c198873b08ce07540598593052a18ac02d82071d9900ce005803b031a095400080330232119c2f384e300c2338412e843108660e9467983dd12d900ce1cc85e700ee138c019806080ef04442f380d709c500ee000800b00ee0b8439d8331017600ec0e780a116d500ee05d800100ee00ea05dc0010732002c03b82e1066202ec39d81f700aa0df419387c30b9e174408b93e081770924110403f83ee00fc3e185d6816710dc1b04077801600041cc81110bce00fc03b81cf16d63de439d83310066028605d885080ef00042f38111007e0464005839910060eac0198077036a2a740548ba080ef200c03b81b90382025e77587db019d01de31c805310a100ce1a6959b06621cec08887c30bae01dc902856b099615740ac88370f6e056c0194077869a566c08887c30bae0fa4198873b096e41ec265860b00360a4c3fc81d080770b841cc839f167a2d0432a80630692008421b8335096e3b945a186d12bae14247f784110075018e1848d94809f33948978fc50d8100fe38380d707562d8a017c61b174100b63108eae8053009c45781db07624db401480a3087e04340e3846d2a5a0cbc0c981e5034900a639686c31c8a006c392955d0b16095c266883302121edc07a952c8043) (ReplayFast.packedGroup 6 0x9646d18675099e012c807402d886600d2013c001001e001c013802907560b842f3805f05b22d8a013c0070016003c021802700be00b45998a891696214c5288ce500c21f1c0668b670b2e4a440208c5e80c3214c52c8d1f14ae36344a38f0d14a233945448b3300161b5c3388b6516ce013401981ab2332197c42289e70fb245e411e89352392086a019cc67112222543eb920903e22372016c007001e002c02f8027008619c40308033005a2a545a8885314a229640668b8d19ca347c02683d71f920dbc1e28905125233dc318812b01be041c32e80fa8067010c5408b311672214c0bf83d30b2e188452880cd1c0e3b2c6588991080e10143be806b078a26f448d928d1e0240841ae803280c3001c007800b00be009c02180010ce2214c5288a5714b233946958a1900123c3468f83d700c24fd4031806d01d631f4044892501022d3421b8075012200fc7f68b5a810303ac091917e80eb24944298a591a3e33dc4488895024e06a4295406d8002001c0058043001e214c52c8d1f00be4fd45288ce5004e19c4a08843701222e9ca53877d1dbe3ee431b91da80c70f5c3388b79169e2e3421b80eb18fa495c048910f06662e5ca6c86db0efa39c404094750eda12ba030c3d700be2a0459a843701222ce4a208b4318fa022444988910efa3b7c4c382fc80bf010c2e04027800e002c021800116e652642f38b450ae200b45d4400f8002003c0de81b5039e009c0e48dff23fa296468f8a571b1a3c34003839f00161c0c021819701da0ac40268c571a2e26941ed865901f5009e00780070002035403640199f320182007c029183e003c1d594d105c1003e0148c1f000200645448b6b16e62d8c5a5885314a2295c52c8ce51e1a27dc8fe85e716662d942bf804d09aa23dc14186fd0cb2003a00cc85500be29446728063004e01d40148c1f16fe00040ee800703460fe47038fb910e618545e087790031009e02f806314b2347c9fa802913ee295c7868a5119ca001c00586c3183e014c0fb8f3723fa0f5c59a8b4d16f215fc47b80270cb21bf2031c00700161b0c01480010e062f0c00180a080bf00a460f805f10ad018662f8ba080bf295c7868a5119ca046400085e701fe52645a68a8d16f215fc2bc88f70cb2009a014c0070086002a013c3d71f96003e8fe8445226a0d42003c007000206f40dc81cf001e07241cf885305b6224c44881ad01260f3c031819714ae251c7868a511962002c36b80270ce2017c53788dd1a0225fc17c826b06420b340e0880b0051017e16d8893085e06b452b8c310372024402f80608127001c031800103cd01861e78a57186206f403081b880c7018c0008007037a06e40e7800f03920e7c4298a591a3e295c6188f0d05b6224444981ad112610bc1e783af06920cd41c88dcf0a860704080823b11ba093c3878c5709b203b2031c007039e003c0e4839f000206f40dc885314a234ac0ca8e1f14b2347c52b8c311b1a3c3400586d7004e0b6c44887e7112610bc0d6865304ba19c425b80252b3603b403183dd0126248c4ac894119ee02746d28c0e80c7078c699876d0aa638f426e82c90a4e1e7a007c5e7001d01861a78060801f0004003800f03cd018603081de80bf154c14f400f817a009a003c00f004e001c5b783ab073e02f45a0400f801e009c003805f000209440028b7100c610dc1cc85e701220b843b584b705460cd42cb86212b363c0424c854080c7003c5b1800f00be2a2403187c710a1018e013800f0002094402f800516e21b148d880070ce202bc17088511a76295c78688930fce10bc21984b7108a14142a1876d0ef2537a007c00700c6003c1cf83ab00be00140038437073200042f38335096e0afc10e82a3099614243b586c72b36125c2cb86211e05018e003839f073a017c0318026813b0b2411b881280c7001431c87631709003e003800f073e017c0138001000a10dc2f38b4301220afa007c007004e07dc31f8fdb00c5001e02f8001000e003c5b791b1194a22440d6809d07a603344298a57186229444c88cb1194a0f3c2f388dd16662d9c121897f0b2e1884946879521ba16cc0708370813b003c5b7805f004e029c00340618d8a10bc1e7834900c223744bf87790139029e652842f000a2dc400580918692024408d85a11ac207ca04ec68d29be006c16081630ed1026620786031f26055a02ccbd320960cb4292400f800e002c02f80270bce003c5a08059005a2e92046c31911b900b62cb802c80b3179c5a08aa50ce22e946ff80eb14a229646588ce51a3e029c76e808916b2249467b917f1729003e00385e7004e002c1e786d700be19c44298a5119ca0f5c00780591f920334014c85314ae30c44a38f0d14a234ac3e88ca514de224432e88dd04860be438588410d7232141998985011a00a45984059804e017c003800f00b2002a048c63f03ee18340ae84190162118c048405983ee214c52c8d1f14a233942f383cf0ce21f446528891007e01649fa808880b30f3c045805881130f5c92b8edd06a100fe0d6898713ce1a2421a400f90a6294467283d714b2347c52b8c311962179c21b834900160ebc25b8dcf066a0a8c23a823b1422566c52d92571dba4fd41b7800f007e029c22b82d51ac21a32003c00b000e017c5b78027000a2dc43628001236222444298a571e1a2a245b187c7194a)) (q (ReplayFast.packedGroup 6 0x49b46928a790d5e0e9c0088671068216ac1a28675004204d402a804302ee00d4125816f055a3a14103828f0656046c05893ac8087214c5288d250d5e33940a58a4f1d9621cc70b84031286128c1998e8901b100d600088af074e1de40bb802788e603e2010c0010d5e295c61884f714a234941d382ed16f60d3c45783ad06622e140e395d726662de2008c027032a06e40cf81b5038221443f38cf31f8a0f844d0844514ae30c45288cb11a4a1d9435781e300421f2410282db0052065c02080110ef23ecc3738a6502da413c1a84029800206e40cf81c106820d1401a825d033e06e435784bf0e1a135c07681e104f5009e00480010052214c5288d2514f2339468d802717922ef45c08ba327063ad416885a912321de432a8bcd0082575c3f68322804f00a44298a511a4a29e452c89f7149e295c6188ce5004e282c0218215177e2e944018eb50c5644bc6ed8167246a1d9c3bc81770bd231fc020404399ca282c692926d0d5e008402781350f92440c8208ba100821de47d98e171d1205b42518826808300041d383410d3628bc369876f0ee2142c0fd803fa40a157a01ac00103ee22143e187ae8053214c5288d2514f233940138029048a092c10a8eb5225e3f1467987e70b5211140c78bcc80530004013885314a2349453c8ce5196200a45e48bbd17464e0c3f38eb5225e3f146798e07088a0fe420083510a4e0aac2de40298002200c013885314a2349453c8a5913ee33941a083450752282c0148bbf174a3ad43158167225e48d43bc8177019e376c2f481f70f86224c3e4869b090a4814374850b0426240a014c00110a629446728a0b0662295c6188341068a04d402781f7110a1f0c5d087af00021abc1d484bf0e1a01545c8823b279d009e004885314b227dc52b8c3114a2339465882ed17062dec5bf81e91702200c7968e4719e6381c731808307d60f72010c00106823994449823b085e157a007c009177a002e30d82fe80130d4c000400797821df45e140018002009c00780070016017c02180348003001c007802900b6122c0eb818d00020f243e8803f004e0e6412a842903aa0e8c00484370692008419a957302620a8c24285430cce132c08082950476566c23a85cf01d60104310808f251a55142bd874b06be272c4ea8795028e008c630898f0bea03240b6870b0d762ae2020c4cb0cce010422b85070c9a5092004c007007e063400083c90fa2003c014805b09160e8c0eb80270ce20e6412a81d509c600241ff8295135228d40758893243210bc21984850d8e07b41e487d1112207544228d330986031c26e87790e12126418b40298002009c00380bd005100fe003800103d5009e003803f004e00040078043091600a402d403f800e075400083c902d21e340138467001e09541d1857f007e016c2458a8b0942138c04f83ff1efd00fe0138001000e0354014403580b6122a013c007031a001c23381d500020f243e882550e6e009c00780070bce016c03b848a804f138c0048057146a0e8c448829b1125003e003804b091600d41e7803f0016009c0078001079209540ea8061052a011438483d91122317c449865b0cba29a4786808d294101161a48437008a224498a8653022e0c4c9a24061800e00040078027001600fc01a82550f92027c022c1d5052a18842cb86c300be075c07595450b6e1de44e7804514ce56cc303404b806a2a2c0134035801600d4013403f801e009c00580070002012c04f803507b2075438483c904aa2a2c24583a3079e19c421481d500be075c14a804d1ce23fb40d6803f0112299c53489ab1e1a4664046880c806b000400380348097002c013800f0002001c0208035808613c2013c00700020f240c687d103d6003c12a8027006a122c1d1804b07460f3c14a81d50bce22440eb865b0cba03ac026928d13a2251c449848311b9012e1e78001000e0f243e881d503ee18fc0208709015a0f62020c63f0d8a012c03e864b0f5a14142858451013100d601383cf000e0a5400083c9031a1f440f5800f04aa075402081d701d600d438483d90d6e551412981f70c7e0254506834e806b0a540eb80eb04ba1f44338842903aa00d402585970c420e8c2db89cb13a227544e78c611e1a244c5338891112629bc76e80892522194c32e842f124a256c22283f91f26073404e82f92b363694387404b83ee18fc08d80b109d5010605e800e804f001c14a8001079206343e8800f04aa075427884e31122224c05e83af0ca610bc0eb8485054603acacd80270a5a185431087090a0a182a01ac7ad05cd003e0008007001e13c414a81dd08ce09540ea85e703ae0cec075862b10ea1a045338843139e0dda007c00b00860004003800f09e2307c0c68255006a075c14a80eb08ce075431583c90fa207740208c2d03450106315884110860ddc4e58cb118c227c467988930e1638ac0fa40358002001c00780298bce13c2007c007031a119c12a81d5052a18ac00781d701d6009c271807723ce165c0b289ca804f0cdc33c400f800e119c0ea82950c56097400083c9031a1f4412a84290232030c08183a30afe34ec50186590f261e5447483510d0a256c4fa8f0d0139001e01381cf000e00a41d54007800e00040138029032e214c52c8d1f039e079c005800f00be0d2421b81c901da01340e0917f049e07140808f71072e) (q (ReplayFast.packedGroup 6 0x452c48c887303022e145c086b125ae004201dca950125006e0008005003600ec099834100e3000436583a70c9e0b5c6128ce304e604543fa87fc80771284002401b8002006c3d292f71f66001440180710d960e9c01d88af03b2468472a843f1052262200dc001000a02e43f5880300e20d041d3803b115e0eb407390d11072512c00d83791c6a111c671401b9e5608cc3b980cb0ac6006a059c00914a2339431086270c4a2e345bd8ba301662d4201dc0050e06214c0478a51149e346c01d8cb119ca00bc43a82cf0006165c0a280a9002a003a001c003174100be310802e81731fac36585908167282c00640afa0920ed2038c00103ee01c400240ab80e20002049c09316f5029e3e68e711fda0f4411f40a192324f2414593830422539c3669274813b2dec7518c5e8133346c0058b7f0f8e2f0a04bc0010412087c877409580020e9c1a0853b05ed024e3e38ba881230004361940e811f21546738018811b02e4000408982260ae2041cb3d1c8e2ce2040c19104fd00e60548b38802300245c0814b10b500160008011000a06e401c808105b606f46528eeb085e0d040da83a700f20c94671823b1c6a081c116831e810300140dc80391006004403581c1012e06d201cc0050372004401c81bd194a10bc01281dd00e901460fb805080f700041d380af00de18fc1a0822d25e60d1411a93ad1c6a41246d185a107d20e5203bc0a30cc23c841ca4059800222bc1d3807b03b218f48d087392409015e13a84b0800b0004008800500ae016403b83a700f201bcacd8081288a013c3e082b2810301e44298a591a3e294467286d70e964fd43e38b991752147c88d929118be10044764079817a170203bc1dd00da10bc03ac00106820e9c03089b100fa0c948588ce3022e38d4975822d28f101b64498ce12081016602b885300220164035c00105860d041d380e700de1154acd85751099016652c8d1f14a233946588d1b000201642208063a5220fe4610817480b300041d380190ef20b0c02c806f145e018c9fa8421001605d46108ba080c700049fa800b25422e84ad9817480b300041d383410bfe480423e87ed07ca0de202bc01100ae018c012c00103ee0e9c057806f004a10849bb82b2804b000405783a700de0d0431f89b10b420094a22842f0722016408a406380ae004402dc001058618fc1d380af075a1154914806f145e08bc08d90c91362016675085010729015e4298a591a3e295c6188f0d14a2339400280110072077402b4025a13e009202bc00103ee0e9c02b93f500de01844d8805b06fa5114a21949f085e10cc2188653064a173c11d84bf10fa1c3c276805880c300041d3834100f2108472b93772829016e03e86c5213e0b048c54057800207dc0dd804e807300e40084025800201f40fb86c5058251b48c587c3004a48f46e1860a807300040fb83a7058600e43da82ef009b000403d834103760c34900847d0c263d7c3e184fd0dfe00947908dc3072900e600083a703ee4eb411382b2801700240054005951a214c5288cb119ca2dec00286212522317c2cb82cf0072149c780400580222e0c0fb804d170e00145c280518d8a013e78e8000809b0004429804d14ae30c45c182c3115e2d342268b850f420082026c00916f629644fb8a57186229446728cb11a362a345c18b7f03d23ad470382d1059e19540268b8724ae216c0be81790b6e3bec342883f0afe113a026c00103ee2e0c1618b4d089a49dc5c2404b885e481444a86530dd100e600492910bda4a32019c20b00a20e0c00b4027800200243bc83a701ce07240cf81b90d5e078c33880ed054a09ec1668021040a083c0ef92c109821e140f088b31266270c00b8216804300041d38026802300840e08195002200040cf81b900660b6c732842b112500ce00083a701ce072440181b9033e1abc4298a571862293c27b8d8d14a234940f1867101da0a9413d8e03040e1de40198197224e0144105852304e21612019c001074e06e419880ab259608146a0402180020044338802117922e045508ba310a6295c61887e700662f349f487c7194a224421784330e2a0c92019c001179200cc5ab88530fce296468f8a571b1a29446728cb115420e9c338880301ce22bc1d68b3f00723b2c62f88730c2a18cc31a863f08021a9c0358b93038a2724022c6310b62005a01ccbc9006a4a445378597005a188420184010b66149ca0240338002214c3f38a5718622a84338834100662f343e38ca51a7610bc21987151b9d00ce0008341068a214c5288ce515420e9c4578331038e010c00d8ecb18be21cc2a186150c6607dc13a8463278d0086008802117062e94552885314a2295c52c8ce51e1a347c505804516b2012c5ea8ed10f8e486492b8635015e0d445a08b95007201340d58032809700044298a571b1a29446588d25149e2a941d386711006039c5a08015006a2e54765804d09520f7c31a8170802b165c310928d17ea038400a4045808a1e345ea833100850116004825d10a629446728d251d9621cc31986352c221582021c001075a22bc1d381c70ef205dcaeb88388043214c5288d2514f2295c6c68a4f0d5e0044338880724da00840228135015e010c01a828104960afc156804d0952317494b8051041609c2022c0010d5e0e9c1768b7b01ce48a41038c5d16f10086000885314a2) (ReplayFast.packedGroup 6 0x346c024800b07422a12003c1f7014a1434285848f0dd2084c0c58fb3260100160008003001e00140178007003a21445288d1b19ca21d41fc817501ba14bc54a800a800f00041a08003073211f439440058002003c00280030732004400e800700a201bc517837d10a2294452b8ce51862006c9028009064a0ca411d81b107f221d4a73862b1c3a2e9200dc1f70a1a3cba003c001068221445288ce5003607dc2a1850d000e1fb428580410dd2123c0c58fb2803b2d541d08b3c80370ae490280091b222afa008c00103ee003c002830d1d160444900847d0c261f0c11d81ff03f6150c2eb8851097e0fa42b58a5114ae3394618877700224eb43da804c801f000400282c310a2294452b8d1b1a4a33946188a790036003c01b800b01fa2efa00dc0010586000c002885114ae30c45288ce506820d140048331073207dc3e1800d06fa173c2e884cb090a04541c6821f259500360008341068a1f0c0fb80090a863a2c088834d0476175c25f84cb0ad603dc06d815b076a01f424a800d00233d0c0038c04801b091c05840098002519c15c400782ee44bc48c88730c56539c31784011f8a2a54004400580022dfc5c1800505862d344288a5700a630c402880b6800b00041a08b7f00060e644288a5100a6349467281f70022213480286d1145e045424283450572012c3f6850b04260b7c3d29300800700340018005000e0004060801b265610bc4498ce10f9208a40da4007801a000c00381bd000a0004060805103be37ac00dc001074e0d0467183250bfe040411d82bd123e0c7a006c003000e06f4429800d017e001400bc001068201c42508132801b00140018007037a03b44298a51143234940cf80f3038200041a08cb11a4a0e9c04a877922c6247c91f4007800a001c3968001000a1b0c78e8e4b2b35001e001819f032a00140e080ed10ae2944658800705ca067c07682a50b2e26b442b8a5119620aa4749851f14ae36346928079054a03b40cf880303c6072402a80e1003e065c00b89c3138a20441758351059a3172003c1c110ae29441528007000222bc65883a7011e11cc30a85a1053a16f497b8ee6800f070442b8a571b1a0a9400083a701da07dc00381010222045c0e4805506fa007c0cb82bd20ea037425f85df025a14342e74009866617a4258400781ae1f0c0234003800621545288ce500121de443880b3001200043bc80070006001400d86c306820e9c060826304ee214c08d8a5119ca21cc1fc8175003a0de4824806f0de60824055824d04ce4a841ca94710b46338a004c0010006006c00285a510a6296468f8a571e1a2944672800706820e9c00c8095001a21cc43883f9030218540ba837901ba081c0048401003a4fd404980450302294450c80a6808b00041a08b9916ba208c5a2401d80020e9c1a08379044e082411786c3087a023497d826f0dea13f4a66400980122e1c5bd8b85003a1f342499264801b000400d8003000e214c00c8a591a3e295c6c68a5119ca19c4002800d27e6018c5568b9917b62ea45ae80450f16446c43a83c507f224a402f817519ee527406e863080c700344298a591a3e294467286710efa1e545cb8aa916b62e9c88d83c5125233dc0fb863f00f2011c61d8b42808b00343388aad17322f6c5d48b5d0f16446c1a88925138a33dc02f8045293900660008a5119ca32c4031803a800f000c42a8a571e1a2944672801b03ba001c3bc887103d2106c10880190472018484f40198f9a39c47f686dd1cb61db42198a9d03e1001e00080030036001442a803903ba295c7868a5119ca018404a89b10a2a001c765887329ce07a420d82110f9a39c47f68e5b0eda2a7413a40078002077403089b100fa02541d383410b4a0064003806f27f20fe40ba941525424bac0d9947119c500e65288cb1007631d404c401980020d041d3843d014a3d7c0ee8061136201f42d28095000e4fe41fc817506f25054113812f026e4c8410485d2801b1e4c3c48bda80070024000885314a23394002801b01ca00e405c800300323b2c4398f99115e189c310862507f22e9c5c68a9516f62d440168401001a021c59c87e5077a076c0fe889280070004002801b01721cb472588030d861c0c3bc86f90932000c457830b03a600041d38089087e11b2001c853005e43cc00140b9800a006c01ec0010e5a1b0c725820900790226000872d0d861be497b8dd5096657dc3f880891c8900f600083a706823614612827280731cb40488559092a223a00dc01b02ee00e47658853007a02ce310803a807b00e400d885314a2339450c803d0141023600083a70682193c104827d087a526c22f403d8002001431f81f706820e9c03c803d00d304cc3278057957e011e00083a706820e4c67185d7087e403a01ec001264610bc63f80568073006c046885314a23394692801102ee452c00280691006011c01e861b016600e201ec0050036214c5288ce51a4a00440348615007a023e000863f115e07dc1a083a7075a1a9c0e98e4500ae09cc8d084fd21a5015e995872e808f00040348ffd02ee0ef413e80471d4a023a023c615007a011c31f9502807b05dc4298a5119ca21cc20084031a4a452c9c1841b04721ac4701803d25ae1f2c7e28057066502360028735003605dc4298a5119ca21cc1fc808c812700041a08b971686208c5ad401182ee)))) (q (q (ReplayFast.packedGroup 6 0xa5433886af0746148433b8269037e13044ff8a0718c231144d790f91892449c45985168057000c014829502d21abc1d18521140200aa010c059115e3ecc0104007800600542338007052a18ac00e80050006005400f818d07b204e4009891923aa29a42178a1d2aca0fba003c003002a06340b4806908ce0a54315800707b224645338a6911a62874954819a800f00a4013800700ce002490280631b22017a034c0150006119c14a8169031a0e8c86f825f004e0d1400480078fda001a011c0030851005600181d4801b007c836801d005210dc022806f00d2003465994d3002a4c34a3882b508d20fcc0d78022808301bc0268260801b01f400c80408007000c00e800d04da01ba01bc7a100e21b1402783030011003e4578071003a003c01b40738d9600740394089805200d2032c01d068e3cac0344037806e0cc403281d91f660d2a038c439055e01c2000d23d0001021e9bb800081070acc00040818702000203fc56f000101de894800080eb26c4000407182420002037c175000101b6161800080d3311c0004067a4020002031c2b90001017e55f800080af4bcc00040559d3e0002029d2f700010136037800080973a2c00040499c6a0002022c4170001010694780008077489c000403799a60002014c3a70001009e1a08000803f0d0c000401d881a000200cc22f000100561138000801f0ea4000400d8bce000a002c00103ee10341a18150800700040068003002a007c007801d06820e640378027000a00bcacd84d10cce175c4288e35022a0064117850702360e548248ea1031205d200fc851001e000c0068015003a009c0028019004900760018005001a0054007839903ba007400f802f00ea1344217889506fa1b7a00fc00100060e64002800d001e005403781dd000201844d88075145e566c90286c71221005600183990052005200dc7ab01290056007800d000a0204000400f801a00140018399003600dc013801f001e00e4002885114a233946588a4f013a00ec62f8a0b18ea1e3400a80a8807300040178667068207dc034403780f2006e002800d0006006c013801d001e2144528803919ca286405080950ef2020c72383a116a1006e000800510a2295c6188a5119ca0034099800307320d04857842f112a224c32987c9003609f4995872280370004002800307320d04857842f112601b410a81f710ce4fa2007c027191e0e84162400d801a003c000400d8002006c9bb841f25ee1084979822d068200340028003073216ac03d834527ee26349508e3521de19d40048495090a15f46d1844b089212fc2b586a710a2091c52b801918620a7c0dc401b801a001417680790002092c4288a5718622944692834104ba0d1433a80090a8605bc02a85ad2b36006c0dc819f01da0b6c180827b056e1f9c96081ad0aa9006e125854310a229446928a7919ca0ab401b801b0dda51149e4863304e900de31085970f8e31c45e6401b8002118c285863d0b4202bc247400d80020034007c34126464d0421788930f924cac347400d8002003c116800d000a0d040ee800307320df403a90ef1c6a10bc66b400f801a0014000805502de16b412288511a3629446928a79001e08241a0834500121f0c1be801b1e9d003e32a800b060100360008341000a000c1cc9201215e04441a6842f2b36214444a8a5114ae194c6728c310bae224c26582db01ee00e4979800d05d9001600280030732003c01ac0010682039c0bd802f01461fc42688667016a39e4acd8056801f0014001839902f600a40078026805f00041a082f6801f00140bd8003073200a400e837d10a2003c017842f26561b7c44a402f80020d04139832519c6006c12b8114805300041a090af1ebe3a2c088842f04ae2254acd86532635009e0cb83a1039100160018399000a00d40e483a1032e00a400082c3037203b40e082a5066222bc0e383ad0ce2067c3578341039206540f18803068a19d40048543004e165c01781df040a050c3c38785006e352470e84c104764b2c103827b105a27fc3118826806f165c3578a0d142632c44c989af05520cfc19e80e900cd00be45795d710721de47d995d31bc1009e0008341068a00240e088af0586067c0ca8803012e00ac01789cb13a2077c6308c291b1a009c80640298002001407681b9000600d40e483a1032e0b0c0cf8195036a21446798a5114ae34946588c311f8a0b94014403580f2000400281b9036a080c52b8e8b0bfe4804618823b085e3874670889303be1f24003401f96ae0e8459f401180020eb445781db26da004435385a102364bdc19780f08023198439940058002004400288af00060eb401a806b01c6214400f877903f2010c41983290fda002201ac00100b600d4071863f00b20eb44578003073221445288ce510e221cc30a83f90d4e00dc194832f08a6002403f832509fa01dc12d40379076384c235402b80020d041a280090cea01e402c802b0c2a16842e68f128057000402c8331005600dc27e839520923a840ba844919c500de00092f704f201fa017c001115e11cc23140118002001419882c300860044428801f94a2295c6928ce5186229e44388c5f0c4e2dec5d180fd174900460008341068a00241618331008622bc0fb885114a23494672887110e618541fc84630f623d0c217889328364e74701934a801f) (ReplayFast.packedGroup 5 0x5a005d59b009d002608a80092b361502003c003000207ac01480070016003c0c8803b2b36020a007c001000600543848057010e03741fc8e5f0529002e00080030052001c0f5800b0002000c0028015004606343e883a3052a18842bd81910076122c3a58a2f2b36022c23a84e314de224c01685fb03e226d45338a6914c213d44698f0d131e17d487c91c9102d002e00180150052009c02b808700aa0a5406e83f90932165c3108d4d2521001e0008003002a00140f5800f031a0e8c00383d902e6119c0058024801f00040018005002a06341d1800707b205cc233807b03d5001e000800300a207aa002c00100060f22000c0050006005414a84670c5600040038027001e00447238a67139e1d6424c80812ba900460018001000e1cb40488779013615643f5888f00e61252007c001007a001e00a8003001e0a54003862110e2299c4e7801500060a5400386210a421d62007c003002a008c000825f0a420e8c841848b0fd605a43cb87990f061de40148295000e18842cb870310060224017807308ce150c2718e930caa272c4e88cb1139e0524393898f1b1a27c40c785e9136628a444c85ef0cfe249469384f5039611fc83a4007800200a401a8003002a05a414a800108ce18ac29084db07b202543bc8e4714ce1c744e78fbe800b0224000c003000a00040098eeb08ce01ac003400b803a00a4022807f00810006003803700060014003800100263bac03584668003001c0358023002a000c00387a100da001414a86210b2e119c00589cf251a16cc06e849900ee36a400080032b36138c013802900de28bc02985030a821c6401f4005802a000c0fb818d00220f3c00e800507b204e400986b7003e119c31f800e803f000c00a801f052a391c4498a69085e287466f40118006001c0c684e300220f6409c80130042016c23340218006008c00a86b7052a18ac723889314d228743ae8cf305320f542fd86e71db100460288006801f02b41d14007802a000c00382950b2e18840c68169002200840078031027200aa018c0e3005201140428fb30061003e00a8003031a003c09c82950c42165c015c003062900860018021000e138c0088003002a008c0c6816909160a542cb86210ce21abc4018079074614840eb802b105a1d646f0833f13a21e5c6c680328043000c0038011031a005400182950b2e1884010402b80060a5472083a2804300540018331052a05a402182e28023000c0038467052a0e8c0018015004605a474989cf0015001e0038011023a007400f88af00521fca008c00309c6001c0c688030052004401083d90272004c015848b00060054011816903ae)) (q (ReplayFast.packedGroup 3 0x1c7490a83a28027004c0038029004e07dc017850d09a2011c2e78111009a012408a801906fa141c08d83951d42061c0c4806e8027000c27180090006003c0008007002a0014008802300520a5429c8169013e07dc017850d09a2011c2e7811107460df42909215020a217c4ff8c291a4a18d46228a69146a1d7401c8a0b29420a5c12e88b68023002400183d8801f002400a800100061c22004c011000e00a4013800f00f200bc02680a50fea199c268959b008e17e400486f50091004600081dd0002000c0038015000a0e8c233800f00c201d400d861b0caa0a542cb84e700ba27cc1fc89cf185e01ba007c0070002) (q (ReplayFast.packedGroup 1 0x34001400b800e00142b88002800b000c0038a8b00c9000e014800700061b0c005825700960132001c0030022003c00a8005002605a414a8c5f14ce) (ReplayFast.packedGroup 0 0x120004003800b000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472424 : (runProg 6 (evenMask 217) (s2472424,get4 s2472424 0) p2472424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h52 h58 h59 h61 h63 h64 h91 h96 h100 h106 h107 h122 h125 h127 h191
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472424 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2858 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z835 65),Z3776,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1490,Z2309⟩,⟨⟨(R u7 Z285 7),Z3204,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z992,Z3903,Z992,Z992⟩,(R u1 Z1656 1),(R Z2459 u64 64)⟩,⟨⟨Z474,Z3422,Z474,Z474⟩,⟨(R u71 Z1142 71),Z3983,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1883,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3598,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1321 u122 122),Z4083,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2033,Z2757⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2892,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z3811,Z875,Z875⟩,(R u96 Z1519 96),Z2335⟩,⟨⟨(R u71 Z311 71),(R u96 Z3303 96),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z3925,Z1032,Z1032⟩,Z1699,Z2482⟩,⟨⟨Z544,Z3458,Z544,Z544⟩,⟨(R Z1189 u32 32),Z4005,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u6 Z1920 6),Z2639⟩,⟨⟨(R u7 Z695 7),Z3645,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1395,(R Z4115 u106 106),Z1395,Z1395⟩,(R u121 (R u107 Z2102 107) 121),Z2780⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z3833,Z905,Z905⟩,(R u91 Z1571 91),Z2363⟩,⟨⟨(R u1 Z376 1),Z3324,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1065 6),Z3943,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1749,Z2511⟩,⟨⟨Z577,Z3505,Z577,Z577⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4026,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1952,(R Z2694 u100 100)⟩,⟨⟨(R u71 Z732 71),Z3680,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1415,Z4142,Z1415,Z1415⟩,(R u107 Z2198 107),Z2802⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3098,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z954,Z3873,Z954,Z954⟩,(R u96 Z1628 96),(R u107 Z2409 107)⟩,⟨⟨Z425,Z3375,Z425,Z425⟩,⟨(R u70 Z1100 70),Z3965,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1822 u52 52),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z619,Z3563,Z619,Z619⟩,⟨Z1280,Z4046,Z1280,Z1280⟩,(R u71 Z1994 71),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3746,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1453 u61 61),Z4162,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R Z2275 u100 100) u106 106),(R u63 Z2820 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2869,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z3783,Z847,Z847⟩,(R Z1502 u32 32),Z2320⟩,⟨⟨(R u7 Z293 7),(R Z3208 u125 125),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1000,Z3907,Z1000,Z1000⟩,(R u65 Z1673 65),Z2463⟩,⟨⟨(R u91 Z503 91),Z3432,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u71 Z1150 71),(R Z3991 u100 100),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1890,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3610,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u91 Z1360 91),Z4087,(R u91 Z1360 91),(R u91 Z1360 91)⟩,Z2040,Z2761⟩⟩,⟨⟨⟨Z35,Z2898,Z35,Z35⟩,⟨Z882,Z3818,Z882,Z882⟩,Z1525,Z2340⟩,⟨⟨Z315,Z3307,Z315,Z315⟩,⟨Z1039,Z3929,Z1039,Z1039⟩,Z1707,Z2486⟩,⟨⟨(R Z551 u44 44),Z3472,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u96 Z1198 96),Z4009,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u6 Z1925 6),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z703 7),Z3653,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u91 Z1403 91),(R Z4119 u106 106),(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u121 Z2109 121),Z2784⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2943 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z926 91),Z3840,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 Z1616 96),(R Z2376 u106 106)⟩,⟨⟨Z391,Z3331,Z391,Z391⟩,⟨(R u6 Z1073 6),Z3947,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1772 u43 43),(R u121 Z2523 121)⟩,⟨⟨Z590,Z3514,Z590,Z590⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4030,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u7 Z1967 7),(R Z2699 u100 100)⟩,⟨⟨Z752,Z3696,Z752,Z752⟩,⟨(R u96 Z1419 96),Z4147,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u107 Z2205 107),Z2806⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3102 u122 122) u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z972,Z3877,Z972,Z972⟩,(R u96 Z1634 96),(R u107 Z2415 107)⟩,⟨⟨Z434,Z3382,Z434,Z434⟩,⟨Z1110,Z3969,Z1110,Z1110⟩,Z1852,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z628 u69 69),Z3569,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1291 u58 58),Z4054,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2002 71),Z2733⟩,⟨⟨(R u1 Z804 1),Z3754,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1465,Z2283,Z2829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2883 u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z858,Z3789,Z858,Z858⟩,(R u96 Z1510 96),(R Z2327 u125 125)⟩,⟨⟨(R u7 Z297 7),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,(R Z3915 u100 100),Z1004,Z1004⟩,(R u65 Z1682 65),Z2467⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3437,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,⟨(R u71 Z1156 71),Z3997,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1901 u69 69),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3621,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R u91 Z1371 91) u123 123),(R Z4105 u100 100),(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R Z2060 u100 100),Z2766⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2904,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z892,Z3825,Z892,Z892⟩,(R u63 Z1549 63),Z2345⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3311 u127 127),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1048,Z3933,Z1048,Z1048⟩,Z1718,(R u57 Z2493 57)⟩,⟨⟨Z557,Z3483,Z557,Z557⟩,⟨(R u96 Z1207 96),Z4015,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u70 Z1940 70),Z2677⟩,⟨⟨(R u71 Z717 71),Z3660,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u96 (R u91 Z1407 91) 96),Z4133,(R u96 (R u91 Z1407 91) 96),(R u96 (R u91 Z1407 91) 96)⟩,Z2135,Z2788⟩⟩,⟨⟨⟨Z163,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z163,Z163⟩,⟨(R u91 Z933 91),Z3859,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u96 Z1620 96),(R Z2381 u106 106)⟩,⟨⟨(R u65 Z403 65),Z3339,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1079,(R Z3955 u100 100),Z1079,Z1079⟩,(R u107 Z1789 107),(R u121 Z2531 121)⟩,⟨⟨(R Z602 u5 5),Z3521,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1261 121),(R Z4037 u106 106),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1974 7),Z2704⟩,⟨⟨(R u96 Z771 96),Z3712,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1430,Z4151,Z1430,Z1430⟩,(R (R u107 Z2219 107) u123 123),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z976 u52 52),Z3895,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1638 96),Z2435⟩,⟨⟨Z443,Z3388,Z443,Z443⟩,⟨(R u7 Z1120 7),Z3973,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1869,Z2579⟩,⟨⟨(R u6 Z638 6),Z3583,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1295 u58 58),Z4058,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2011,(R Z2748 u125 125)⟩,⟨⟨Z814,Z3759,Z814,Z814⟩,(R Z1477 u125 125),(R Z2299 u61 61),Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2888,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z868,Z3803,Z868,Z868⟩,Z1514,Z2331⟩,⟨⟨(R u71 Z303 71),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z3921,Z1022,Z1022⟩,Z1693,Z2473⟩,⟨⟨Z527,Z3445,Z527,Z527⟩,⟨Z1170,Z4001,Z1170,Z1170⟩,(R u6 Z1912 6),Z2627⟩,⟨⟨Z686,Z3635,Z686,Z686⟩,⟨Z1375,(R Z4109 u100 100),Z1375,Z1375⟩,(R u57 Z2072 57),Z2771⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2909,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z897,Z3829,Z897,Z897⟩,(R u96 Z1562 96),Z2353⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3320,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1056 u69 69),Z3939,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1743 u100 100) u106 106),(R u57 Z2502 57)⟩,⟨⟨Z569,Z3495,Z569,Z569⟩,⟨(R u57 Z1225 57),(R Z4021 u106 106),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1947 70),Z2684⟩,⟨⟨(R u71 Z726 71),Z3666,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u91 Z1411 91),Z4137,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R (R Z2141 u44 44) u58 58),Z2793⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u91 Z942 91),Z3863,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u96 Z1624 96),(R u63 Z2392 63)⟩,⟨⟨(R u65 Z412 65),Z3353,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1093 70),Z3961,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1806,Z2547⟩,⟨⟨Z612,Z3545,Z612,Z612⟩,⟨Z1272,Z4042,Z1272,Z1272⟩,Z1979,Z2713⟩,⟨⟨(R u96 Z781 96),Z3735,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨Z1442,Z4156,Z1442,Z1442⟩,(R u107 Z2255 107),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3184 u58 58) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z3899,Z986,Z986⟩,(R u1 Z1647 1),Z2450⟩,⟨⟨Z453,Z3412,Z453,Z453⟩,⟨(R u7 Z1127 7),Z3979,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1878 u5 5),(R Z2588 u122 122)⟩,⟨⟨(R u6 Z647 6),Z3591,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1317 u122 122),(R Z4078 u100 100),(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2022,Z2753⟩,⟨⟨(R u65 Z828 65),Z3763,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1481,Z2303,(R Z2853 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z837 65),Z3778,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1491,Z2311⟩,⟨⟨(R u7 Z286 7),(R (R Z3205 u122 122) u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z995,Z3904,Z995,Z995⟩,(R u1 Z1659 1),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z475,Z3424,Z475,Z475⟩,⟨(R u71 Z1144 71),Z3984,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1884,Z2594⟩,⟨⟨Z656,Z3602,Z656,Z656⟩,⟨(R u91 Z1350 91),Z4084,(R u91 Z1350 91),(R u91 Z1350 91)⟩,Z2034,Z2758⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2895,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z3813,Z876,Z876⟩,(R u96 Z1520 96),Z2336⟩,⟨⟨(R u71 Z312 71),Z3304,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z3926,Z1034,Z1034⟩,Z1701,Z2483⟩,⟨⟨Z548,Z3469,Z548,Z548⟩,⟨(R u96 Z1191 96),Z4006,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u6 Z1921 6),(R Z2641 u123 123)⟩,⟨⟨(R u7 Z697 7),Z3647,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1398 u27 27) u32 32),(R Z4116 u106 106),(R (R Z1398 u27 27) u32 32),(R (R Z1398 u27 27) u32 32)⟩,(R u121 (R u107 Z2104 107) 121),Z2781⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2928 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z911,Z3835,Z911,Z911⟩,(R u91 Z1572 91),Z2365⟩,⟨⟨(R u1 Z377 1),Z3325,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1067 6),Z3944,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1752,(R u121 Z2516 121)⟩,⟨⟨Z578,Z3509,Z578,Z578⟩,⟨(R u121 Z1249 121),Z4027,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1958,(R Z2696 u100 100)⟩,⟨⟨Z735,Z3689,Z735,Z735⟩,⟨Z1416,Z4143,Z1416,Z1416⟩,(R u107 Z2200 107),Z2803⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3099 u122 122) u123 123),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z956,Z3874,Z956,Z956⟩,(R u96 Z1630 96),Z2410⟩,⟨⟨Z428,Z3376,Z428,Z428⟩,⟨(R u70 Z1102 70),Z3966,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z622,Z3564,Z622,Z622⟩,⟨Z1283,Z4049,Z1283,Z1283⟩,(R u71 Z1997 71),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3749,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1454 u61 61),Z4163,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2276,(R u63 Z2821 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z2880 u52 52) u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z849,Z3784,Z849,Z849⟩,(R Z1505 u32 32),(R Z2323 u125 125)⟩,⟨⟨(R u7 Z294 7),(R (R Z3209 u122 122) u125 125),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1001,Z3908,Z1001,Z1001⟩,(R u65 Z1675 65),Z2464⟩,⟨⟨(R u107 Z504 107),Z3433,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1152 71),(R Z3992 u100 100),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1892,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u70 Z668 70),Z3611,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u91 Z1362 91),Z4088,(R u91 Z1362 91),(R u91 Z1362 91)⟩,Z2045,Z2762⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2901,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,Z3820,Z884,Z884⟩,Z1526,Z2341⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u96 Z3308 96),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1041,Z3930,Z1041,Z1041⟩,Z1710,Z2487⟩,⟨⟨(R Z552 u44 44),Z3477,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u96 Z1200 96),Z4010,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1926,(R Z2646 u123 123)⟩,⟨⟨(R u7 Z704 7),Z3654,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u91 Z1404 91),(R Z4120 u106 106),(R u91 Z1404 91),(R u91 Z1404 91)⟩,Z2122,Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z2944 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,Z3841,Z928,Z928⟩,(R u96 Z1617 96),(R Z2377 u106 106)⟩,⟨⟨(R u65 Z396 65),Z3333,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1074 6),Z3948,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u107 Z1783 107),(R u121 Z2525 121)⟩,⟨⟨Z596,Z3515,Z596,Z596⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4032,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u7 Z1968 7),Z2700⟩,⟨⟨(R Z760 u32 32),Z3707,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨(R u96 Z1420 96),Z4148,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u107 Z2211 107),Z2807⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3104 u122 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z973 u52 52),Z3878,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1635 96),(R u107 Z2419 107)⟩,⟨⟨Z437,Z3384,Z437,Z437⟩,⟨(R u7 Z1113 7),Z3970,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1858,Z2568⟩,⟨⟨(R Z631 u69 69),Z3570,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1292 u58 58),Z4055,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2003 71),Z2736⟩,⟨⟨(R u1 Z806 1),Z3756,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1468,Z2287,Z2833⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2884 u52 52) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z860,Z3791,Z860,Z860⟩,(R u96 Z1511 96),(R Z2328 u125 125)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1009,(R Z3916 u100 100),Z1009,Z1009⟩,(R u65 Z1684 65),Z2470⟩,⟨⟨(R u107 Z513 107),Z3439,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1158,Z3998,Z1158,Z1158⟩,(R Z1902 u69 69),Z2623⟩,⟨⟨(R u70 Z676 70),Z3623,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R u91 Z1372 91) u123 123),(R Z4106 u100 100),(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,Z2061,Z2767⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2906,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z894,Z3826,Z894,Z894⟩,(R u63 Z1550 63),Z2346⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3317,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),Z3934,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1725,(R u57 Z2496 57)⟩,⟨⟨Z560,Z3488,Z560,Z560⟩,⟨Z1212,Z4016,Z1212,Z1212⟩,(R u70 Z1941 70),Z2678⟩,⟨⟨(R u71 Z720 71),Z3661,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u96 (R u91 Z1408 91) 96),Z4134,(R u96 (R u91 Z1408 91) 96),(R u96 (R u91 Z1408 91) 96)⟩,(R (R Z2138 u44 44) u58 58),Z2790⟩⟩,⟨⟨⟨Z164,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z164,Z164⟩,⟨(R u91 Z935 91),Z3860,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u96 Z1621 96),Z2382⟩,⟨⟨(R u65 Z405 65),Z3341,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),(R Z3956 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1795 u100 100),(R u121 Z2532 121)⟩,⟨⟨Z607,Z3522,Z607,Z607⟩,⟨Z1269,Z4039,Z1269,Z1269⟩,(R u7 Z1976 7),Z2706⟩,⟨⟨(R u96 Z775 96),Z3713,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨Z1431,Z4153,Z1431,Z1431⟩,(R (R u107 Z2220 107) u123 123),Z2812⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z977 u52 52),Z3896,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1639 96),Z2437⟩,⟨⟨Z446,Z3390,Z446,Z446⟩,⟨(R u7 Z1122 7),Z3974,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1874 u5 5),Z2580⟩,⟨⟨(R u6 Z641 6),Z3585,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1296,Z4059,Z1296,Z1296⟩,Z2016,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z821 65),Z3760,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1478 u125 125),(R Z2300 u61 61),Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2889,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z870,Z3805,Z870,Z870⟩,Z1516,Z2332⟩,⟨⟨(R u71 Z308 71),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z3922,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1695,Z2474⟩,⟨⟨Z533,Z3446,Z533,Z533⟩,⟨Z1176,Z4002,Z1176,Z1176⟩,(R u6 Z1914 6),Z2630⟩,⟨⟨(R u7 Z688 7),Z3641,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1389,(R Z4110 u100 100),Z1389,Z1389⟩,(R u57 Z2074 57),Z2776⟩⟩,⟨⟨⟨Z88,Z2910,Z88,Z88⟩,⟨Z898,Z3830,Z898,Z898⟩,(R u96 Z1563 96),Z2357⟩,⟨⟨Z368,Z3321,Z368,Z368⟩,⟨Z1057,Z3940,Z1057,Z1057⟩,(R Z1744 u106 106),(R u57 Z2503 57)⟩,⟨⟨Z574,Z3500,Z574,Z574⟩,⟨(R u57 Z1226 57),Z4023,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1949 70),Z2686⟩,⟨⟨(R u71 Z727 71),Z3668,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u96 Z1412 96),Z4138,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R Z2142 u58 58),Z2794⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3095,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z947,Z3864,Z947,Z947⟩,(R u96 Z1625 96),(R u63 Z2396 63)⟩,⟨⟨Z417,Z3357,Z417,Z417⟩,⟨(R u70 Z1095 70),Z3962,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1812,Z2548⟩,⟨⟨Z613,Z3546,Z613,Z613⟩,⟨Z1274,Z4043,Z1274,Z1274⟩,(R u71 Z1988 71),(R Z2721 u61 61)⟩,⟨⟨(R u96 Z784 96),Z3737,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨(R Z1450 u61 61),Z4158,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u107 Z2256 107),(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3198,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z987,Z3900,Z987,Z987⟩,(R u1 Z1649 1),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z459,Z3413,Z459,Z459⟩,⟨(R u7 Z1129 7),Z3980,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1879,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3593,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1318 u122 122),(R Z4079 u106 106),(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2023,Z2754⟩,⟨⟨(R u65 Z830 65),Z3767,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1486,Z2304,(R Z2854 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2862,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z840,Z3780,Z840,Z840⟩,Z1499,Z2313⟩,⟨⟨(R u7 Z287 7),(R (R Z3206 u122 122) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,Z3905,Z998,Z998⟩,Z1661,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R (R Z498 u27 27) u43 43),Z3425,(R (R Z498 u27 27) u43 43),(R (R Z498 u27 27) u43 43)⟩,⟨(R u71 Z1146 71),Z3987,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1886,Z2607⟩,⟨⟨(R u70 Z661 70),Z3606,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u91 Z1351 91),Z4085,(R u91 Z1351 91),(R u91 Z1351 91)⟩,Z2035,Z2759⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2896,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,Z3816,Z878,Z878⟩,(R u96 Z1522 96),Z2337⟩,⟨⟨(R u71 Z313 71),(R u96 Z3305 96),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z3927,Z1035,Z1035⟩,Z1704,Z2484⟩,⟨⟨(R Z549 u44 44),Z3470,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u96 Z1194 96),Z4007,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u6 Z1923 6),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z700 7),Z3651,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R (R Z1400 u27 27) u32 32),(R Z4117 u106 106),(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,(R u121 (R u107 Z2106 107) 121),Z2782⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z919 u27 27),Z3837,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 Z1614 96),Z2369⟩,⟨⟨(R u1 Z379 1),Z3327,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),Z3945,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1768 u43 43),(R u121 Z2519 121)⟩,⟨⟨Z579,Z3510,Z579,Z579⟩,⟨(R u121 Z1251 121),Z4028,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1962 7),(R Z2697 u100 100)⟩,⟨⟨Z739,Z3690,Z739,Z739⟩,⟨Z1417,Z4144,Z1417,Z1417⟩,(R u107 Z2201 107),Z2804⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3100 u122 122) u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z959,Z3875,Z959,Z959⟩,(R u96 Z1631 96),Z2412⟩,⟨⟨Z431,Z3378,Z431,Z431⟩,⟨(R u70 Z1103 70),Z3967,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z625,Z3566,Z625,Z625⟩,⟨Z1286,(R Z4051 u100 100),Z1286,Z1286⟩,(R u71 Z1999 71),Z2729⟩,⟨⟨(R u1 Z800 1),Z3750,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1459,Z4165,Z1459,Z1459⟩,Z2278,(R u63 Z2823 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2881 u52 52) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z854,Z3786,Z854,Z854⟩,(R u96 Z1508 96),(R Z2325 u125 125)⟩,⟨⟨(R u7 Z295 7),(R Z3210 u122 122),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z3911,Z1002,Z1002⟩,(R u65 Z1676 65),Z2465⟩,⟨⟨(R u91 Z506 91),Z3434,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u71 Z1153 71),(R Z3993 u106 106),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1895,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3613,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u91 Z1365 91),(R (R Z4102 u100 100) u106 106),(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2051,Z2764⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2902,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z886,Z3823,Z886,Z886⟩,Z1532,Z2342⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u96 Z3309 96),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1043,Z3931,Z1043,Z1043⟩,Z1715,Z2488⟩,⟨⟨(R Z553 u44 44),Z3479,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1202,Z4011,Z1202,Z1202⟩,(R u70 Z1935 70),Z2674⟩,⟨⟨(R u7 Z706 7),Z3656,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u91 Z1405 91),(R Z4121 u106 106),(R u91 Z1405 91),(R u91 Z1405 91)⟩,Z2124,Z2786⟩⟩,⟨⟨⟨Z161,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z161,Z161⟩,⟨(R u91 Z929 91),Z3854,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u96 Z1618 96),(R Z2378 u106 106)⟩,⟨⟨(R u65 Z399 65),Z3335,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1076 6),Z3951,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1784,(R u121 Z2528 121)⟩,⟨⟨Z599,Z3517,Z599,Z599⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4034,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u7 Z1971 7),Z2701⟩,⟨⟨(R Z763 u32 32),Z3708,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1421,Z4149,Z1421,Z1421⟩,(R u107 Z2214 107),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3158,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z974 u52 52),Z3879,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1636 96),(R u107 Z2421 107)⟩,⟨⟨Z440,Z3385,Z440,Z440⟩,⟨(R u7 Z1116 7),Z3971,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1860,Z2570⟩,⟨⟨Z633,Z3581,Z633,Z633⟩,⟨(R Z1293 u58 58),Z4056,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2004 71),Z2738⟩,⟨⟨(R u1 Z808 1),Z3757,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1471,Z2289,Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2885 u52 52) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z863,Z3792,Z863,Z863⟩,Z1512,Z2329⟩,⟨⟨(R u71 Z301 71),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1013,(R Z3917 u106 106),Z1013,Z1013⟩,(R u65 Z1685 65),Z2471⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3441,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,⟨Z1163,Z3999,Z1163,Z1163⟩,Z1905,Z2624⟩,⟨⟨(R u70 Z677 70),Z3632,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R u91 Z1373 91) u123 123),(R Z4107 u100 100),(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,Z2064,Z2768⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2907,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z895,Z3827,Z895,Z895⟩,(R (R Z1555 u27 27) u32 32),Z2348⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3318,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1053 u69 69),Z3935,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1741 u100 100) u106 106),(R u57 Z2497 57)⟩,⟨⟨Z562,Z3489,Z562,Z562⟩,⟨Z1216,Z4018,Z1216,Z1216⟩,(R u70 Z1944 70),Z2680⟩,⟨⟨(R u71 Z721 71),Z3663,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u91 Z1409 91),Z4135,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R Z2139 u44 44),Z2791⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z937,Z3861,Z937,Z937⟩,(R u96 Z1622 96),(R u63 Z2385 63)⟩,⟨⟨(R u65 Z408 65),Z3351,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1089 70),(R Z3957 u106 106),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1800,Z2537⟩,⟨⟨Z609,Z3524,Z609,Z609⟩,⟨Z1270,Z4040,Z1270,Z1270⟩,(R u7 Z1977 7),Z2707⟩,⟨⟨(R u96 Z777 96),Z3715,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨Z1439,Z4154,Z1439,Z1439⟩,(R (R u107 Z2221 107) u123 123),Z2813⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z981,Z3897,Z981,Z981⟩,Z1640,Z2439⟩,⟨⟨Z448,Z3408,Z448,Z448⟩,⟨(R u7 Z1124 7),Z3975,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1875 u5 5),Z2583⟩,⟨⟨(R u6 Z642 6),Z3586,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1312,Z4060,Z1312,Z1312⟩,Z2017,(R Z2751 u125 125)⟩,⟨⟨(R u65 Z824 65),Z3761,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1479 u125 125),(R Z2301 u61 61),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2890,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,Z3806,Z872,Z872⟩,Z1517,Z2333⟩,⟨⟨(R u71 Z309 71),Z3301,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z3923,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1696,Z2476⟩,⟨⟨Z538,Z3454,Z538,Z538⟩,⟨(R Z1184 u32 32),Z4003,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1915 6),Z2632⟩,⟨⟨(R u7 Z691 7),Z3642,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1390,(R Z4111 u100 100),Z1390,Z1390⟩,(R u57 Z2081 57),Z2777⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2911,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z899,Z3831,Z899,Z899⟩,(R u96 (R u91 Z1565 91) 96),Z2358⟩,⟨⟨(R u1 Z370 1),Z3322,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1060 6),Z3941,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1745 u100 100) u106 106),(R u57 Z2505 57)⟩,⟨⟨Z575,Z3501,Z575,Z575⟩,⟨(R u57 Z1234 57),Z4024,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1950 70),Z2688⟩,⟨⟨(R u71 Z729 71),Z3670,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u96 Z1413 96),Z4140,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R (R Z2143 u44 44) u58 58),Z2796⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3096,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z3866,Z951,Z951⟩,(R u96 Z1626 96),(R u63 Z2398 63)⟩,⟨⟨Z421,Z3372,Z421,Z421⟩,⟨(R u70 Z1097 70),Z3963,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1820 u44 44) u52 52),Z2551⟩,⟨⟨Z616,Z3547,Z616,Z616⟩,⟨Z1275,Z4044,Z1275,Z1275⟩,(R u71 Z1991 71),(R Z2722 u61 61)⟩,⟨⟨Z787,Z3739,Z787,Z787⟩,⟨(R Z1451 u61 61),Z4159,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u107 Z2259 107),Z2818⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3199,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z988,Z3901,Z988,Z988⟩,(R u1 Z1650 1),(R Z2457 u44 44)⟩,⟨⟨(R Z469 u106 106),Z3415,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u7 Z1130 7),Z3981,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1880,(R Z2591 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3595,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1319 u122 122),Z4081,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2025,Z2755⟩,⟨⟨(R u65 Z832 65),Z3773,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1487,Z2306,(R Z2856 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2863,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z845,Z3782,Z845,Z845⟩,Z1500,Z2317⟩,⟨⟨(R u7 Z292 7),(R (R Z3207 u122 122) u125 125),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z999,Z3906,Z999,Z999⟩,(R u65 Z1670 65),Z2462⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3427,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,⟨(R u71 Z1148 71),Z3988,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1889,Z2613⟩,⟨⟨(R u70 Z664 70),Z3608,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u91 Z1356 91),Z4086,(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z2039,Z2760⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2897,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,Z3817,Z880,Z880⟩,(R u96 Z1523 96),Z2339⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u96 Z3306 96),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1037,Z3928,Z1037,Z1037⟩,Z1705,Z2485⟩,⟨⟨(R Z550 u44 44),Z3471,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1196,Z4008,Z1196,Z1196⟩,(R u6 Z1924 6),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z701 7),Z3652,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u96 (R u91 Z1402 91) 96),(R Z4118 u106 106),(R u96 (R u91 Z1402 91) 96),(R u96 (R u91 Z1402 91) 96)⟩,(R u121 Z2107 121),Z2783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z2942 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z924 u27 27),Z3839,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u96 Z1615 96),Z2371⟩,⟨⟨(R u1 Z386 1),Z3328,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1071 6),Z3946,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1769,(R u121 Z2522 121)⟩,⟨⟨Z580,Z3512,Z580,Z580⟩,⟨(R u121 Z1252 121),Z4029,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1965 7),(R Z2698 u100 100)⟩,⟨⟨Z746,Z3691,Z746,Z746⟩,⟨(R u96 Z1418 96),Z4145,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u107 Z2203 107),Z2805⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3101 u122 122) u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z965,Z3876,Z965,Z965⟩,(R u96 Z1632 96),(R u107 Z2413 107)⟩,⟨⟨Z433,Z3380,Z433,Z433⟩,⟨Z1105,Z3968,Z1105,Z1105⟩,(R (R Z1825 u44 44) u52 52),(R Z2566 u58 58)⟩,⟨⟨(R Z627 u69 69),Z3568,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1290,(R Z4052 u106 106),Z1290,Z1290⟩,(R u71 Z2000 71),Z2730⟩,⟨⟨(R u1 Z802 1),Z3752,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1462,Z2280,(R u63 Z2824 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2882 u52 52),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z856,Z3787,Z856,Z856⟩,(R u96 Z1509 96),(R Z2326 u125 125)⟩,⟨⟨(R u7 Z296 7),(R u63 Z3231 63),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1003,Z3912,Z1003,Z1003⟩,(R u65 Z1679 65),Z2466⟩,⟨⟨(R u107 Z507 107),Z3436,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1155 71),(R Z3994 u106 106),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1900 u69 69),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z673 70),Z3620,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R u91 Z1370 91) u123 123),(R Z4104 u100 100),(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R Z2059 u100 100),Z2765⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2903,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z889,Z3824,Z889,Z889⟩,Z1534,Z2343⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u96 Z3310 96),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1045,Z3932,Z1045,Z1045⟩,Z1716,(R u57 Z2490 57)⟩,⟨⟨Z554,Z3481,Z554,Z554⟩,⟨(R u96 Z1204 96),Z4012,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u70 Z1938 70),Z2675⟩,⟨⟨(R u71 Z714 71),Z3658,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u96 (R u91 Z1406 91) 96),Z4132,(R u96 (R u91 Z1406 91) 96),(R u96 (R u91 Z1406 91) 96)⟩,Z2126,Z2787⟩⟩,⟨⟨⟨Z162,Z3052,Z162,Z162⟩,⟨Z931,Z3858,Z931,Z931⟩,(R u96 Z1619 96),(R Z2380 u106 106)⟩,⟨⟨(R u65 Z402 65),Z3337,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1077 6),Z3952,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u107 Z1786 107),(R u121 Z2529 121)⟩,⟨⟨(R Z601 u5 5),Z3519,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1260 121),(R Z4036 u100 100),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1973 7),Z2703⟩,⟨⟨(R u96 Z768 96),Z3710,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1428,Z4150,Z1428,Z1428⟩,(R (R u107 Z2217 107) u123 123),Z2810⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3178,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z975 u52 52),Z3881,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1637 96),(R Z2432 u127 127)⟩,⟨⟨Z442,Z3386,Z442,Z442⟩,⟨(R u7 Z1118 7),Z3972,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1866,Z2571⟩,⟨⟨(R u6 Z635 6),Z3582,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1294 u58 58),Z4057,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2005,(R Z2747 u125 125)⟩,⟨⟨(R u1 Z811 1),Z3758,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1476 u125 125),(R Z2297 u61 61),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2887,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z866,Z3801,Z866,Z866⟩,Z1513,Z2330⟩,⟨⟨(R u71 Z302 71),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,(R Z3918 u106 106),Z1019,Z1019⟩,Z1687,Z2472⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3443,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,⟨Z1167,Z4000,Z1167,Z1167⟩,(R u6 Z1909 6),Z2626⟩,⟨⟨(R u70 Z679 70),Z3633,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R u91 Z1374 91) u123 123),(R Z4108 u100 100),(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u57 Z2070 57),Z2770⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2908,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z3828,Z896,Z896⟩,(R u96 (R u91 Z1561 91) 96),Z2351⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3319,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1055 u69 69),Z3936,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1742 u100 100),(R u57 Z2499 57)⟩,⟨⟨Z566,Z3491,Z566,Z566⟩,⟨(R u57 Z1223 57),(R Z4020 u100 100),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1946 70),Z2682⟩,⟨⟨(R u71 Z723 71),Z3665,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u91 Z1410 91),Z4136,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R (R Z2140 u44 44) u58 58),Z2792⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u91 Z939 91),Z3862,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u96 Z1623 96),(R u63 Z2390 63)⟩,⟨⟨(R u65 Z411 65),Z3352,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1091 70),(R Z3958 u106 106),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1803,Z2541⟩,⟨⟨Z610,Z3531,Z610,Z610⟩,⟨Z1271,Z4041,Z1271,Z1271⟩,(R u7 Z1978 7),Z2712⟩,⟨⟨Z778,Z3733,Z778,Z778⟩,⟨Z1440,Z4155,Z1440,Z1440⟩,(R (R u107 Z2222 107) u123 123),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3183 u58 58) u61 61),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z984,Z3898,Z984,Z984⟩,(R u1 Z1644 1),Z2444⟩,⟨⟨Z450,Z3410,Z450,Z450⟩,⟨(R u7 Z1126 7),Z3976,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1876 u5 5),Z2586⟩,⟨⟨(R u6 Z644 6),Z3589,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1316,Z4061,Z1316,Z1316⟩,Z2019,(R Z2752 u125 125)⟩,⟨⟨(R u65 Z826 65),Z3762,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1480 u125 125),(R Z2302 u61 61),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2891,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z3810,Z873,Z873⟩,(R u96 Z1518 96),Z2334⟩,⟨⟨(R u71 Z310 71),Z3302,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1028 u5 5),Z3924,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1698,Z2479⟩,⟨⟨Z539,Z3456,Z539,Z539⟩,⟨(R Z1187 u32 32),Z4004,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u6 Z1918 6),Z2636⟩,⟨⟨(R u7 Z694 7),Z3644,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1391,(R Z4114 u106 106),Z1391,Z1391⟩,(R u57 Z2083 57),Z2778⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2926 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z3832,Z902,Z902⟩,(R u96 (R u91 Z1566 91) 96),Z2359⟩,⟨⟨(R u1 Z373 1),Z3323,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1063 6),Z3942,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1746,(R u57 Z2506 57)⟩,⟨⟨Z576,Z3503,Z576,Z576⟩,⟨(R u57 Z1235 57),Z4025,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1951 70),Z2691⟩,⟨⟨(R u71 Z730 71),Z3675,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u96 Z1414 96),Z4141,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u107 Z2197 107),Z2797⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3097,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z952,Z3868,Z952,Z952⟩,(R u96 Z1627 96),(R Z2404 u43 43)⟩,⟨⟨Z424,Z3373,Z424,Z424⟩,⟨(R u70 Z1099 70),Z3964,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1821 u44 44),Z2560⟩,⟨⟨Z618,Z3550,Z618,Z618⟩,⟨Z1277,Z4045,Z1277,Z1277⟩,(R u71 Z1993 71),(R Z2724 u61 61)⟩,⟨⟨Z792,Z3742,Z792,Z792⟩,⟨(R Z1452 u61 61),Z4160,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2268,Z2819⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3200,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z990,Z3902,Z990,Z990⟩,(R u1 Z1653 1),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z472 u106 106),Z3417,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u71 Z1139 71),Z3982,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1881,(R Z2592 u122 122)⟩,⟨⟨(R u6 Z651 6),Z3596,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1320 u122 122),Z4082,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2028,Z2756⟩,⟨⟨(R u65 Z834 65),Z3775,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1488,Z2307,(R Z2857 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472424 ok2472424)
