import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2312686 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 17181941996) (lf 286739) (lf 286739)) (node (lf 8560118009301034107016) (lf 117659019165736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1630279) (lf 7181492323)) (node (node (lf 47830433718291) (lf 3227927) (lf 47830433718291) (lf 47830433718291)) (node (lf 1450033) (lf 136354072559706) (lf 1450033) (lf 1450033)) (lf 15906513101) (lf 57731273498665)) (node (node (lf 10805813403) (lf 3391811) (lf 10805813403) (lf 10805813403)) (lf 136352328261784) (lf 14295793812) (lf 62129722662989)) (node (node (lf 11476983971) (lf 3424615) (lf 11476983971) (lf 11476983971)) (lf 105015844126878) (lf 68725987057693) (lf 13577312605488510795824))) (node (node (node (lf 147339658756124) (lf 141304224686305) (lf 147339658756124) (lf 147339658756124)) (node (lf 837765199746654370) (lf 1884262) (lf 837765199746654370) (lf 837765199746654370)) (lf 126458200121538) (lf 1876069)) (node (node (lf 10330320810210796666888) (lf 3359011) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 132503030849705) (lf 138553901154406) (lf 132503030849705) (lf 132503030849705)) (lf 16040730831) (lf 8121032745)) (node (node (lf 6375858207) (lf 3211601) (lf 6375858207) (lf 6375858207)) (lf 105015911276699) (lf 999917878962077846) (lf 139104127639725)) (node (node (lf 125905424130211) (lf 3375473) (lf 125905424130211) (lf 125905424130211)) (lf 141300197744817) (lf 6510338079) (lf 141303419314353))) (node (node (node (lf 5570207763) (lf 3227907) (lf 5570207763) (lf 5570207763)) (node (lf 11611234469) (lf 116561118134336) (lf 11611234469) (lf 11611234469)) (lf 58829979639883) (lf 130307497435301)) (node (node (lf 7969822190145161576596) (lf 3244331) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 102266595197074) (lf 7584096337) (lf 1925227)) (node (node (lf 53328528777241) (lf 3359067) (lf 53328528777241) (lf 53328528777241)) (lf 4362575917) (lf 1117012018962530456) (lf 7584211051)) (node (node (lf 127005338427555) (lf 3449251) (lf 127005338427555) (lf 127005338427555)) (lf 6644342851) (lf 1008928926708973726) (lf 16712130791))) (node (node (node (lf 1946329107) (lf 3293453) (lf 1946329107) (lf 1946329107)) (node (lf 4228243499) (lf 131955623329876) (lf 4228243499) (lf 4228243499)) (lf 1053962173398221003) (lf 135805726957799)) (node (node (lf 120407194820755) (lf 3391803) (lf 120407194820755) (lf 120407194820755)) (lf 4362543129) (lf 6107586627) (lf 1071986469458690250)) (node (node (lf 1008911880453079196) (lf 3473761) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1135012671898730668) (lf 14899962010) (lf 132507192058063)) (node (node (lf 89464347826477860678582280) (lf 102264782405656) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 46734412128323) (lf 141302345490641) (lf 141303956185305)))) (node (node (node (node (lf 1335443) (lf 16980476092) (lf 1335443) (lf 1335443)) (node (lf 10994520702001000833058) (lf 126455112319016) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5839118407) (lf 7181459491)) (node (node (lf 87421443301523) (lf 3424537) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416605737) (lf 128657893703776) (lf 35737416605737) (lf 35737416605737)) (lf 5436465223) (lf 8121032807)) (node (node (lf 12684894365) (lf 3227975) (lf 12684894365) (lf 12684894365)) (lf 34638710399003) (lf 52232641470487) (lf 68726792429645)) (node (node (lf 15235113123) (lf 3391851) (lf 15235113123) (lf 15235113123)) (lf 35738356260897) (lf 105181121531399715726917660) (lf 141303419363565))) (node (node (node (lf 13691617436) (lf 141303956250817) (lf 13691617436) (lf 13691617436)) (node (lf 3288703019) (lf 2064508) (lf 3288703019) (lf 3288703019)) (lf 7047094343) (lf 55531981545509)) (node (node (lf 10330428900450345582600) (lf 3227941) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132504104607917) (lf 136355548954736) (lf 132504104607917) (lf 132504104607917)) (lf 14966972615) (lf 136905372803303)) (node (node (lf 10671579287) (lf 3277139) (lf 10671579287) (lf 10671579287)) (lf 855787295844221082) (lf 123709622509781) (lf 139104396091597)) (node (node (lf 125355601207458) (lf 3482023) (lf 125355601207458) (lf 125355601207458)) (lf 141300197728433) (lf 6376087583) (lf 8892402629997261095088))) (node (node (node (lf 5570256915) (lf 3449251) (lf 5570256915) (lf 5570256915)) (node (lf 12685025453) (lf 125357211287616) (lf 12685025453) (lf 12685025453)) (lf 12175328519692063703115) (lf 1062975421309026468)) (node (node (lf 1269787) (lf 3178801) (lf 1269787) (lf 1269787)) (lf 3422855189) (lf 132506252353743) (lf 61030076801067)) (node (node (lf 10625756950164884652056) (lf 3178845) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 68723839311901) (lf 52233044189259) (lf 7584211023)) (node (node (lf 126455515504802) (lf 3187075) (lf 126455515504802) (lf 126455515504802)) (lf 6644392003) (lf 1843297) (lf 2039929))) (node (node (node (lf 5704458261) (lf 3244303) (lf 5704458261) (lf 5704458261)) (node (lf 7449600047) (lf 123159664394326) (lf 7449600047) (lf 7449600047)) (lf 6241755211) (lf 127008828350631)) (node (node (lf 981871590655615122) (lf 3277117) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639513) (lf 51132995625029) (lf 1071985919098699946)) (node (node (lf 2617548835) (lf 3195235) (lf 2617548835) (lf 2617548835)) (lf 1564735) (lf 53332555817045) (lf 1080995317913796814)) (node (node (lf 128104447402149) (lf 119856968712216) (lf 128104447402149) (lf 128104447402149)) (lf 6778626117) (lf 141302345441441) (lf 1153058410315186392)))) (node (node (node (node (lf 1122313) (lf 901182) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 138549740404776) (lf 129204361732267) (lf 129204361732267)) (lf 56630687948871) (lf 15369789635)) (node (node (lf 86871620378770) (lf 3195163) (lf 86871620378770) (lf 86871620378770)) (node (lf 11215908654132681343016) (lf 126459138850916) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 6375989323) (lf 7584161893)) (node (node (lf 2214846491) (lf 3457353) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051482) (lf 1540278906820018198) (lf 132507057873125)) (node (node (lf 55528088969251) (lf 3195245) (lf 55528088969251) (lf 55528088969251)) (lf 11806208975238779568176) (lf 53332690034775) (lf 132507191877809))) (node (node (node (lf 148439304618014) (lf 1157563659344281792) (lf 148439304618014) (lf 148439304618014)) (node (lf 3288703013) (lf 119859250413626) (lf 3288703013) (lf 3288703013)) (lf 1477237857751449668) (lf 13134550210374361710628)) (node (node (lf 119307817394327) (lf 3375401) (lf 119307817394327) (lf 119307817394327)) (lf 1080969475564880044) (lf 1712209) (lf 132506789388457)) (node (node (lf 14966579351) (lf 3473749) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 123709622509721) (lf 9298240007368016167116)) (node (node (lf 56627600613411) (lf 3424627) (lf 56627600613411) (lf 56627600613411)) (lf 9445602264933595545760) (lf 123710025195735) (lf 811091))) (node (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 15906349229) (lf 136352327729216) (lf 15906349229) (lf 15906349229)) (lf 129206375243971) (lf 61029808365639)) (node (node (lf 10404224882845128286226) (lf 3391797) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4093943829) (lf 131956429430988) (lf 13355929156955920744490)) (node (node (lf 123705863954585) (lf 3211615) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187757) (lf 52232909905947) (lf 7449960527)) (node (node (lf 31339370061861) (lf 3416479) (lf 31339370061861) (lf 31339370061861)) (lf 15235326147) (lf 1585320401457348688) (lf 206716307046456))) (node (node (node (lf 117108257235091) (lf 3358995) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 131955757547606) (lf 16040468655) (lf 16040468655)) (lf 7315529805) (lf 8781695141208057757862)) (node (node (lf 4093878299) (lf 3309887) (lf 4093878299) (lf 4093878299)) (lf 66524279021593) (lf 1531274456545771540) (lf 62129722712141)) (node (node (lf 3422871587) (lf 3375461) (lf 3422871587) (lf 3422871587)) (lf 4228341807) (lf 51133398294605) (lf 1076488969238724782)) (node (node (lf 128104447385737) (lf 128653061865496) (lf 128104447385737) (lf 128104447385737)) (lf 117111747289283) (lf 1153045214564843680) (lf 1153058409375531192)))) (node (node (node (node (lf 1376393) (lf 7382745150) (lf 1376393) (lf 1376393)) (node (lf 102816082649251) (lf 1753174) (lf 102816082649251) (lf 102816082649251)) (lf 127008023044291) (lf 15504007331)) (node (node (lf 1253401) (lf 3211553) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 138553766936676) (lf 97318524526761) (lf 97318524526761)) (lf 7449862223) (lf 7047258153)) (node (node (lf 4228112411) (lf 3195211) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 135804653084887) (lf 139104127639781)) (node (node (lf 6778331173) (lf 3162479) (lf 6778331173) (lf 6778331173)) (lf 106115691421857) (lf 53332690001999) (lf 141303419347153))) (node (node (node (lf 13825851550) (lf 3162371) (lf 13825851550) (lf 13825851550)) (node (lf 7315234853) (lf 128655343566906) (lf 7315234853) (lf 7315234853)) (lf 1477237857751433224) (lf 130307497681093)) (node (node (lf 119307280490633) (lf 3506473) (lf 119307280490633) (lf 119307280490633)) (lf 417811) (lf 62128917192783) (lf 1080992019110461608)) (node (node (lf 35736342749209) (lf 3408215) (lf 35736342749209) (lf 35736342749209)) (lf 4094124061) (lf 136903762026649) (lf 9298226494919463764140)) (node (node (lf 1324114368627269666) (lf 3252619) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1597507) (lf 123710025162911) (lf 2023651))) (node (node (node (lf 801725406134829203) (lf 3178765) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3288719399) (lf 123159530176596) (lf 3288719399) (lf 3288719399)) (lf 129207314800843) (lf 13208337187768711561254)) (node (node (lf 102814874558611) (lf 3522869) (lf 102814874558611) (lf 102814874558611)) (lf 1387141673934684180) (lf 5704933395) (lf 130307900334251)) (node (node (lf 123708011454621) (lf 3342687) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021021) (lf 12765561280206010400794) (lf 110620845065368920025317422)) (node (node (lf 57728186064937) (lf 3539325) (lf 57728186064937) (lf 57728186064937)) (lf 1017924579749298371) (lf 1585320401323032608) (lf 141303956299961))) (node (node (node (lf 116558434312338) (lf 3227925) (lf 116558434312338) (lf 116558434312338)) (node (lf 12819226791) (lf 125358956118106) (lf 12819226791) (lf 12819226791)) (lf 14027432139) (lf 1908841)) (node (node (lf 6241394717) (lf 3440961) (lf 6241394717) (lf 6241394717)) (lf 136902151184537) (lf 119311307415701) (lf 59930565189677)) (node (node (lf 11208532131) (lf 3506533) (lf 11208532131) (lf 11208532131)) (lf 106115691405471) (lf 53332555767885) (lf 62129856946225)) (node (node (lf 8560118009301034123428) (lf 1376296) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 116561924366530) (lf 6913040483) (lf 208915598770236))))) (node (node (node (node (node (lf 548883) (lf 140754468831420) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 119858042454056) (lf 1400875) (lf 1400875)) (lf 5302181955) (lf 6913024067)) (node (node (lf 47830836387863) (lf 3277079) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737416622121) (lf 138553095848026) (lf 35737416622121) (lf 35737416622121)) (lf 15906480325) (lf 66528037642343)) (node (node (lf 10537361557) (lf 3178821) (lf 10537361557) (lf 10537361557)) (lf 136351858360472) (lf 118761551593620) (lf 62129722662957)) (node (node (lf 12013854883) (lf 3457383) (lf 12013854883) (lf 12013854883)) (lf 1581121) (lf 68725718556749) (lf 13577312605488242360368))) (node (node (node (lf 1417373) (lf 141304224686273) (lf 1417373) (lf 1417373)) (node (lf 1053937981860438178) (lf 1917034) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 126458200178887) (lf 57731139264581)) (node (node (lf 10330428900450345598996) (lf 3424547) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132504104607919) (lf 131957099724906) (lf 132504104607919) (lf 132504104607919)) (lf 13893198023) (lf 132506789404901)) (node (node (lf 10805829787) (lf 3342673) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 1108007568621101206) (lf 139104396091621)) (node (node (lf 125905692565667) (lf 3408241) (lf 125905692565667) (lf 125905692565667)) (lf 106115557171361) (lf 52232909938767) (lf 132506789224625))) (node (node (node (lf 1812127763) (lf 3260675) (lf 1812127763) (lf 1812127763)) (node (lf 12684992683) (lf 117660629778496) (lf 12684992683) (lf 12684992683)) (lf 58829979607107) (lf 1062977070778040516)) (node (node (lf 7969822186296669536392) (lf 3260715) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4094107699) (lf 12396716473473078771788) (lf 61030211084331)) (node (node (lf 53330676293661) (lf 3391835) (lf 53330676293661) (lf 53330676293661)) (lf 4362575901) (lf 1117015867454570648) (lf 7584211047)) (node (node (lf 95668787273890) (lf 3473785) (lf 95668787273890) (lf 95668787273890)) (lf 5033746499) (lf 1008928926708908190) (lf 16712130775))) (node (node (node (lf 5704425491) (lf 3326221) (lf 5704425491) (lf 5704425491)) (node (lf 7449468971) (lf 136353669906516) (lf 7449468971) (lf 7449468971)) (lf 1679437) (lf 131407277777095)) (node (node (lf 120409073901723) (lf 3440955) (lf 120409073901723) (lf 120409073901723)) (lf 8120705081) (lf 6107586579) (lf 1071986469458690218)) (node (node (lf 1008911880453079192) (lf 3490145) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1135012671898730652) (lf 122060489179290) (lf 132507192058031)) (node (node (lf 89464347826477860678565896) (lf 105563317338136) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55530505150531) (lf 123710025113761) (lf 141303956185273)))) (node (node (node (node (lf 1597587) (lf 140754468831420) (lf 1597587) (lf 1597587)) (node (lf 10994736874783114616866) (lf 128654135607336) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6912860231) (lf 106993846205060452603936802)) (node (node (lf 118207768879251) (lf 3473689) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695672361) (lf 131956428636256) (lf 62125695672361) (lf 62125695672361)) (lf 6376005711) (lf 66527500754985)) (node (node (lf 12684861589) (lf 3375433) (lf 12684861589) (lf 12684861589)) (lf 34638576115755) (lf 52232641372183) (lf 68726792429613)) (node (node (lf 8338730055520019054755) (lf 3441003) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356228129) (lf 105181121517887267174711324) (lf 132507192107217))) (node (node (node (lf 385055) (lf 141303956119745) (lf 385055) (lf 385055)) (node (lf 3020251173) (lf 105565599039546) (lf 3020251173) (lf 3020251173)) (lf 5436399625) (lf 59930162274341)) (node (node (lf 88520954929301) (lf 3309861) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607913) (lf 138554572243056) (lf 132504104607913) (lf 132504104607913)) (lf 16040714439) (lf 132506789404841)) (node (node (lf 12819095707) (lf 3375445) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 136903762043093) (lf 139104396091565)) (node (node (lf 125355869642914) (lf 3506545) (lf 125355869642914) (lf 125355869642914)) (lf 141300197728417) (lf 6376054863) (lf 9445818464107209818288))) (node (node (node (lf 82814444134824463330082835) (lf 3482023) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906250925) (lf 126456722931776) (lf 15906250925) (lf 15906250925)) (lf 120410416455883) (lf 1062977070777794724)) (node (node (lf 50031738724379) (lf 3211569) (lf 50031738724379) (lf 50031738724379)) (lf 4094107685) (lf 132506252353741) (lf 13355938164705535475786)) (node (node (lf 10625756967207516225564) (lf 3195229) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 8389107757) (lf 52233044189211) (lf 7584210991)) (node (node (lf 1384489) (lf 3219847) (lf 1384489) (lf 1384489)) (lf 97322144410151951708749891) (lf 53332690051153) (lf 25233924200))) (node (node (node (lf 5704491029) (lf 3260687) (lf 5704491029) (lf 5704491029)) (node (lf 11879702699) (lf 125358687682646) (lf 11879702699) (lf 11879702699)) (lf 7315497035) (lf 131407143297191)) (node (node (lf 1286173) (lf 3162431) (lf 1286173) (lf 1286173)) (lf 35737953443865) (lf 51132995624981) (lf 1941613)) (node (node (lf 2885984291) (lf 3228003) (lf 2885984291) (lf 2885984291)) (lf 4362592315) (lf 53332555817037) (lf 1080995317913796782)) (node (node (lf 101716705222823) (lf 123155503644696) (lf 101716705222823) (lf 101716705222823)) (lf 6778691653) (lf 1153045214564909264) (lf 1153058410315186360)))) (node (node (node (node (lf 2751668233) (lf 770110) (lf 2751668233) (lf 2751668233)) (node (lf 102815948431523) (lf 1523770) (lf 102815948431523) (lf 102815948431523)) (lf 12027736550504854511682) (lf 15369789603)) (node (node (lf 117657945956498) (lf 3244315) (lf 117657945956498) (lf 117657945956498)) (node (lf 11216124826914795126824) (lf 128658162139236) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 7449731147) (lf 62129454227497)) (node (node (lf 2214846487) (lf 3490121) (lf 2214846487) (lf 2214846487)) (lf 11584834534455803985946) (lf 1540282755446259734) (lf 139104396091627)) (node (node (lf 6778298403) (lf 3244397) (lf 6778298403) (lf 6778298403)) (lf 11806208975238779568160) (lf 53332690034767) (lf 141303419347177))) (node (node (node (lf 1433759) (lf 1157563659344150720) (lf 1433759) (lf 1433759)) (node (lf 4094042157) (lf 123157785346106) (lf 4094042157) (lf 4094042157)) (lf 1477224662940811272) (lf 13134568224772871192612)) (node (node (lf 119309428007063) (lf 3408169) (lf 119309428007063) (lf 119309428007063)) (lf 1466419) (lf 53331750412365) (lf 136904835899561)) (node (node (lf 14966841503) (lf 3490133) (lf 14966841503) (lf 14966841503)) (lf 4362575931) (lf 136903762043033) (lf 9298240007368016167084)) (node (node (lf 56628003282983) (lf 3473779) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595480224) (lf 123710025195727) (lf 811059))) (node (node (node (lf 10403111059) (lf 3178761) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 138551351017536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129207314784459) (lf 61029808365607)) (node (node (lf 10404368998033204142098) (lf 3424565) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1387141674337452068) (lf 5839167571) (lf 13355938164155175485482)) (node (node (lf 123708011454623) (lf 3277151) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187741) (lf 12765570287955625001034) (lf 7449960495)) (node (node (lf 57727649128485) (lf 3441021) (lf 57727649128485) (lf 57727649128485)) (lf 13624729795) (lf 1585320401457348640) (lf 206716307046456))) (node (node (node (lf 117108525670547) (lf 3490067) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 136353804124246) (lf 11745452199) (lf 11745452199)) (lf 6241755205) (lf 9076843046387410583718)) (node (node (lf 6241361947) (lf 3350935) (lf 6241361947) (lf 6241361947)) (lf 11511308769138242289688) (lf 1531270608053633044) (lf 62129722712109)) (node (node (lf 6644097059) (lf 3391845) (lf 6644097059) (lf 6644097059)) (lf 4228341791) (lf 68725718605909) (lf 1974385)) (node (node (lf 128105521225897) (lf 131951596797976) (lf 128105521225897) (lf 128105521225897)) (lf 125907840311491) (lf 9445746397715736690848) (lf 2072701)))) (node (node (node (node (lf 368669) (lf 141304224751857) (lf 368669) (lf 368669)) (node (lf 129204361715875) (lf 1785946) (lf 129204361715875) (lf 129204361715875)) (lf 127008023109831) (lf 15772442819)) (node (node (lf 18143619768341) (lf 3244321) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783085) (lf 128658296356966) (lf 106114751783085) (lf 106114751783085)) (lf 14027448523) (lf 8121098345)) (node (node (lf 6375596059) (lf 3260747) (lf 6375596059) (lf 6375596059)) (lf 103916399648939) (lf 122610110881943) (lf 130307900350669)) (node (node (lf 6778363941) (lf 3285391) (lf 6778363941) (lf 6778363941)) (lf 141300197744829) (lf 6510338135) (lf 141303419347121))) (node (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 7315365933) (lf 131953878499386) (lf 7315365933) (lf 7315365933)) (lf 1663051) (lf 130307766132933)) (node (node (lf 119309428007061) (lf 3522857) (lf 119309428007061) (lf 119309428007061)) (lf 3959840787) (lf 6510223437) (lf 1117020816129425576)) (node (node (lf 53328528793625) (lf 3424599) (lf 53328528793625) (lf 53328528793625)) (lf 8389107771) (lf 136904298930329) (lf 9298240007367613317292)) (node (node (lf 96218610196643) (lf 3375481) (lf 96218610196643) (lf 96218610196643)) (lf 4765294659) (lf 122610245099727) (lf 2023603))) (node (node (node (lf 1220629) (lf 3195149) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 125358553464916) (lf 4228259887) (lf 4228259887)) (lf 129207314768067) (lf 13208364209916567142438)) (node (node (lf 120407060603027) (lf 3227961) (lf 120407060603027) (lf 120407060603027)) (lf 1387141674337337364) (lf 6107619411) (lf 130307900137643)) (node (node (lf 123708011454617) (lf 3375457) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472877) (lf 12765570287405265141786) (lf 132507192090855)) (node (node (lf 89464347826477860678582308) (lf 3383707) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1613893) (lf 123710025179345) (lf 136905775456473))) (node (node (node (lf 116558702747794) (lf 3277077) (lf 116558702747794) (lf 116558702747794)) (node (lf 16040452263) (lf 126458467762266) (lf 16040452263) (lf 16040452263)) (lf 13758980293) (lf 62129454243941)) (node (node (lf 4093878293) (lf 3506497) (lf 4093878293) (lf 4093878293)) (lf 136901614182553) (lf 14497259716) (lf 68726792478797)) (node (node (lf 11476967587) (lf 3539301) (lf 11476967587) (lf 11476967587)) (lf 105565935583406) (lf 68725987057749) (lf 62129856716849)) (node (node (lf 8560081976655523119240) (lf 102265856147496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125358017388738) (lf 7181475939) (lf 208915598639164))))) (node (node (node (node (node (lf 548899) (lf 17181941948) (lf 548899) (lf 548899)) (node (lf 32438613270563) (lf 123156577386536) (lf 32438613270563) (lf 32438613270563)) (lf 5839052867) (lf 6913024035)) (node (node (lf 1252017190694215698) (lf 3375385) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 62125695688745) (lf 125359358771296) (lf 62125695688745) (lf 62125695688745)) (lf 1062963875027697860) (lf 7584161895)) (node (node (lf 12684861595) (lf 3162439) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 1761367) (lf 68727060930637)) (node (node (lf 15235080355) (lf 3506535) (lf 15235080355) (lf 15235080355)) (lf 35738356260921) (lf 68725718556701) (lf 13577312604388730732592))) (node (node (node (lf 1679517) (lf 141304224555201) (lf 1679517) (lf 1679517)) (node (lf 1053944579064430763) (lf 1966192) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5436399685) (lf 57731139264549)) (node (node (lf 10330428896601853558792) (lf 3178789) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106114751766697) (lf 136355146301546) (lf 106114751766697) (lf 106114751766697)) (lf 14966972619) (lf 136904835916005)) (node (node (lf 10805829783) (lf 3162451) (lf 10805829783) (lf 10805829783)) (lf 102816351084699) (lf 1108004270018969750) (lf 132507057823949)) (node (node (lf 125905692598437) (lf 3441009) (lf 125905692598437) (lf 125905692598437)) (lf 141300197728441) (lf 6376087639) (lf 9445818464107210014928))) (node (node (node (lf 5570224147) (lf 3350935) (lf 5570224147) (lf 5570224147)) (node (lf 15906218155) (lf 119859653066816) (lf 15906218155) (lf 15906218155)) (lf 12175256455500821782594) (lf 1062977070778040484)) (node (node (lf 7969822190145161576584) (lf 3309867) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4094058533) (lf 123709085573325) (lf 59930565173291)) (node (node (lf 53330676293657) (lf 3440987) (lf 53330676293657) (lf 53330676293657)) (lf 8389140541) (lf 1117015867454554264) (lf 62129856897103)) (node (node (lf 126455112851618) (lf 3506553) (lf 126455112851618) (lf 126455112851618)) (lf 5570617411) (lf 1008928926440472734) (lf 16577781975))) (node (node (node (lf 1946361877) (lf 3162383) (lf 1946361877) (lf 1946361877)) (node (lf 4228243495) (lf 138552693194836) (lf 4228243495) (lf 4228243495)) (lf 5436448843) (lf 131407277777063)) (node (node (lf 120409073868947) (lf 3506491) (lf 120409073868947) (lf 120409073868947)) (lf 3825541145) (lf 102157552558725185994768402) (lf 1071986469458493610)) (node (node (lf 1008911880453062808) (lf 3514795) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1135011022429847708) (lf 14698496154) (lf 131407411994831)) (node (node (lf 101716168335525) (lf 116558433779736) (lf 101716168335525) (lf 101716168335525)) (lf 55531042021443) (lf 141302345490593) (lf 141303956054201)))) (node (node (node (node (lf 1597603) (lf 7449862207) (lf 1597603) (lf 1597603)) (node (lf 10994736881380318609451) (lf 131952670539816) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 6912925767) (lf 15504023779)) (node (node (lf 118208171548823) (lf 3490073) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446957) (lf 136354475212896) (lf 62126769446957) (lf 62126769446957)) (lf 7449747535) (lf 7047274537)) (node (node (lf 846764701413228692) (lf 3408201) (lf 846764701413228692) (lf 846764701413228692)) (lf 34638576115739) (lf 1540282755446358086) (lf 110016382146554406048989228)) (node (node (lf 1351717) (lf 3457387) (lf 1351717) (lf 1351717)) (lf 35738356162593) (lf 105181121531399715324264476) (lf 141303419363561))) (node (node (node (lf 647199) (lf 141303419248833) (lf 647199) (lf 647199)) (node (lf 4094009387) (lf 116560715481146) (lf 4094009387) (lf 4094009387)) (lf 5436383241) (lf 13134568226422340206660)) (node (node (lf 101715094462613) (lf 3227943) (lf 101715094462613) (lf 101715094462613)) (node (lf 864788446912544936) (lf 138555109113976) (lf 864788446912544936) (lf 864788446912544936)) (lf 16040845519) (lf 136904835915945)) (node (node (lf 14966579355) (lf 3391829) (lf 14966579355) (lf 14966579355)) (lf 846779546229620890) (lf 119311441764505) (lf 139104127590605)) (node (node (lf 125355869667493) (lf 3359091) (lf 125355869667493) (lf 125355869667493)) (lf 7121298999747529801888) (lf 6376054815) (lf 9445818464106941382832))) (node (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 128655746220096) (lf 12684992677) (lf 12684992677)) (lf 129206509478091) (lf 1892455)) (node (node (lf 50031738740763) (lf 3309873) (lf 50031738740763) (lf 50031738740763)) (lf 4094107669) (lf 123159329751244) (lf 13355938164705535475754)) (node (node (lf 106113677910173) (lf 3277149) (lf 106113677910173) (lf 106113677910173)) (lf 8389107741) (lf 51133398278171) (lf 7449960551)) (node (node (lf 31339370061863) (lf 3375485) (lf 31339370061863) (lf 31339370061863)) (lf 13356277955) (lf 53332690051105) (lf 206716307046456))) (node (node (node (lf 10182981046451145187346) (lf 3293455) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11879702695) (lf 126458199326806) (lf 11879702695) (lf 11879702695)) (lf 5436448837) (lf 9076870068535266394310)) (node (node (lf 2214830107) (lf 3211583) (lf 2214830107) (lf 2214830107)) (lf 66524816023593) (lf 46734814781461) (lf 62129722712165)) (node (node (lf 6644080675) (lf 3260771) (lf 6644080675) (lf 6644080675)) (lf 4362592303) (lf 68725987057755) (lf 1080995317913600174)) (node (node (lf 97318121824393) (lf 125354526933016) (lf 97318121824393) (lf 97318121824393)) (lf 55531042086981) (lf 1013431976446263456) (lf 1153058410315055288)))) (node (node (node (node (lf 145138219417609) (lf 7382745150) (lf 145138219417609) (lf 145138219417609)) (node (lf 129204227498147) (lf 1572928) (lf 129204227498147) (lf 129204227498147)) (lf 118211393151171) (lf 15772475619)) (node (node (lf 117658348617879) (lf 3277083) (lf 117658348617879) (lf 117658348617879)) (node (lf 11216124835161333678124) (lf 131956697071716) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 6375989319) (lf 8121032805)) (node (node (lf 4228128799) (lf 3539273) (lf 4228128799) (lf 4228128799)) (lf 11584825526706189451290) (lf 12617996332616565440534) (lf 132507057873101)) (node (node (lf 3020234789) (lf 3309933) (lf 3020234789) (lf 3020234789)) (lf 11806208975238511067168) (lf 6510338139) (lf 132507057856721))) (node (node (node (lf 1695903) (lf 1157563658807279808) (lf 1695903) (lf 1695903)) (node (lf 7315267629) (lf 125356808634426) (lf 7315267629) (lf 7315267629)) (lf 1477237857080344584) (lf 13134568226422339960868)) (node (node (lf 101715631349909) (lf 3424553) (lf 101715631349909) (lf 101715631349909)) (lf 483379) (lf 6510223439) (lf 136905372803241)) (node (node (lf 8191210140627843104918) (lf 3539285) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311931) (lf 136904298930389) (lf 8855504637150434525356)) (node (node (lf 56628003266595) (lf 3506547) (lf 56628003266595) (lf 56628003266595)) (lf 9445602264933327044768) (lf 123710025195679) (lf 679987))) (node (node (node (lf 12013723795) (lf 3211529) (lf 12013723795) (lf 12013723795)) (node (lf 1433647) (lf 117661971955796) (lf 1433647) (lf 1433647)) (lf 120410416439491) (lf 13208364209916567371846)) (node (node (lf 102815008792731) (lf 3473717) (lf 102815008792731) (lf 102815008792731)) (lf 1387141674337452052) (lf 6107603027) (lf 131407546245323)) (node (node (lf 106113677893785) (lf 3293535) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472891) (lf 12765570287955625000986) (lf 7449927759)) (node (node (lf 31338833158153) (lf 3473789) (lf 31338833158153) (lf 31338833158153)) (lf 15235342531) (lf 12986944728738600452128) (lf 141303956300009))) (node (node (node (lf 117108525703317) (lf 3178773) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226795) (lf 138552827412566) (lf 12819226795) (lf 12819226795)) (lf 7315497029) (lf 9076870068535266164902)) (node (node (lf 2214830101) (lf 3375425) (lf 2214830101) (lf 2214830101)) (lf 106115288604825) (lf 12544200348022960848916) (lf 68726792478821)) (node (node (lf 6644129827) (lf 3424613) (lf 6644129827) (lf 6644129827)) (lf 11732417495893935505438) (lf 68725718605901) (lf 62129856946281)) (node (node (lf 128104984289417) (lf 136349643374616) (lf 128104984289417) (lf 128104984289417)) (lf 125908377182403) (lf 1153045214162190496) (lf 68726792364093)))) (node (node (node (node (lf 630813) (lf 141304224751841) (lf 630813) (lf 630813)) (node (lf 129205167055019) (lf 1835104) (lf 129205167055019) (lf 129205167055019)) (lf 117661570228418) (lf 15772442787)) (node (node (lf 13745439023113) (lf 3277089) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030849709) (lf 131956831289446) (lf 132503030849709) (lf 132503030849709)) (lf 14027448519) (lf 66528037642281)) (node (node (lf 4228112407) (lf 3342667) (lf 4228112407) (lf 4228112407)) (lf 103916399648923) (lf 122609976533143) (lf 130307900350637)) (node (node (lf 10773348923201055662114) (lf 3309935) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 141300197744825) (lf 53332690001951) (lf 132507057660081))) (node (node (node (lf 1543675923) (lf 3195139) (lf 1543675923) (lf 1543675923)) (node (lf 90673421238059478307651620) (lf 136351925076026) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 50032947060803) (lf 130307766132901)) (node (node (lf 6789122479188201341064) (lf 3162411) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824099) (lf 7583965261) (lf 1117024664621465768)) (node (node (lf 53330676293663) (lf 3473751) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860077) (lf 1117015867454570708) (lf 1957999)) (node (node (lf 127004935774371) (lf 3408249) (lf 127004935774371) (lf 127004935774371)) (lf 5033730115) (lf 122610245099679) (lf 1859763))) (node (node (node (lf 1677893651) (lf 3244301) (lf 1677893651) (lf 1677893651)) (node (lf 7449485359) (lf 126458065109076) (lf 7449485359) (lf 7449485359)) (lf 981897982156300482) (lf 13208364209366475784230)) (node (node (lf 120409073885339) (lf 3277113) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 5839151171) (lf 131407411765419)) (node (node (lf 864779649745649816) (lf 3408225) (lf 864779649745649816) (lf 864779649745649816)) (lf 139101174472861) (lf 122610245001371) (lf 132507192090831)) (node (node (lf 89464347790445215167578120) (lf 92369177608216) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 5704818755) (lf 141302345490649) (lf 136905775456441))) (node (node (node (lf 116558702772373) (lf 3162391) (lf 116558702772373) (lf 116558702772373)) (node (lf 16040583343) (lf 128657491050586) (lf 16040583343) (lf 16040583343)) (lf 15906480331) (lf 66527500755045)) (node (node (lf 6241361941) (lf 3522881) (lf 6241361941) (lf 6241361941)) (lf 105565532782744) (lf 14497259668) (lf 68726792478765)) (node (node (lf 12013838499) (lf 3359079) (lf 12013838499) (lf 12013838499)) (lf 105565935583390) (lf 53332555767837) (lf 13577312605488510992464)) (node (node (lf 8560118005452542083208) (lf 105564391079976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125358554259650) (lf 6778806339) (lf 1711436585126035516))))) (node (node (node (node (node (lf 141841429446674) (lf 140754468831420) (lf 141841429446674) (lf 141841429446674)) (node (lf 58827831861283) (lf 125355600674856) (lf 58827831861283) (lf 58827831861283)) (lf 6912794691) (lf 7181459523)) (node (node (lf 1252047977422446610) (lf 3408153) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 62126769446959) (lf 126458870415456) (lf 62126769446959) (lf 62126769446959)) (lf 1695823) (lf 62129454243881)) (node (node (lf 10805813397) (lf 3211591) (lf 10805813397) (lf 10805813397)) (lf 34638710399019) (lf 52232641470535) (lf 68727060930605)) (node (node (lf 12013887651) (lf 3359083) (lf 12013887651) (lf 12013887651)) (lf 35738356260913) (lf 105180088500219139439820828) (lf 132507192107241))) (node (node (node (lf 1679533) (lf 141303956250849) (lf 1679533) (lf 1679533)) (node (lf 1417261) (lf 2031736) (lf 1417261) (lf 1417261)) (lf 7047012421) (lf 59930162520101)) (node (node (lf 10330428900450345598984) (lf 3195173) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132503030833321) (lf 138554169589866) (lf 132503030833321) (lf 132503030833321)) (lf 16040714443) (lf 128108608659625)) (node (node (lf 14966595743) (lf 3195219) (lf 14966595743) (lf 14966595743)) (lf 855787295844221098) (lf 1108007568553853078) (lf 132507057823917)) (node (node (lf 94569275629730) (lf 3457393) (lf 94569275629730) (lf 94569275629730)) (lf 106115557105825) (lf 6376087631) (lf 9445818464107210014896))) (node (node (node (lf 3422773267) (lf 3416479) (lf 3422773267) (lf 3422773267)) (node (lf 11879686309) (lf 123158187999296) (lf 11879686309) (lf 11879686309)) (lf 12175328513094859710530) (lf 1044961022799544484)) (node (node (lf 7969822190145161560200) (lf 3457325) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4094058517) (lf 132505178595533) (lf 61030076801099)) (node (node (lf 10625612834976808796184) (lf 3490139) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 68723839311917) (lf 1794139) (lf 62129856897071)) (node (node (lf 126455515512999) (lf 3539321) (lf 126455515512999) (lf 126455515512999)) (lf 6644359235) (lf 1004422578034032798) (lf 136356019618006))) (node (node (node (lf 46731190542357) (lf 3211535) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 119861129461846) (lf 7449468967) (lf 7449468967)) (lf 5167996997) (lf 135805324288167)) (node (node (lf 837756402579759250) (lf 3522875) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639529) (lf 1744981) (lf 1062978719843958954)) (node (node (lf 1335331) (lf 3539297) (lf 1335331) (lf 1335331)) (lf 1135012671898615964) (lf 122060489179290) (lf 131407411994799)) (node (node (lf 92919941079177) (lf 117657945423896) (lf 92919941079177) (lf 92919941079177)) (lf 5704884293) (lf 123709622460577) (lf 136904835801273)))) (node (node (node (node (lf 13020446866) (lf 901214) (lf 13020446866) (lf 13020446866)) (node (lf 102816082665643) (lf 136350717116456) (lf 102816082665643) (lf 102816082665643)) (lf 56630687883331) (lf 15772459235)) (node (node (lf 118208171532435) (lf 3162395) (lf 118208171532435) (lf 118208171532435)) (node (lf 62126769446953) (lf 138553498501216) (lf 62126769446953) (lf 62126769446953)) (lf 5302214727) (lf 66528037642341)) (node (node (lf 1302559) (lf 3424585) (lf 1302559) (lf 1302559)) (lf 11584834534455804051498) (lf 1540282755446358038) (lf 110016824881924623630434348)) (node (node (lf 2751766563) (lf 3178861) (lf 2751766563) (lf 2751766563)) (lf 35738221944865) (lf 1826911) (lf 132507192074449))) (node (node (node (lf 647215) (lf 1157563659344281824) (lf 647215) (lf 647215)) (node (lf 7315234859) (lf 117660227125306) (lf 7315234859) (lf 7315234859)) (lf 7047094281) (lf 13134568226422340206628)) (node (node (lf 101715631349911) (lf 3309863) (lf 101715631349911) (lf 101715631349911)) (lf 1080961229026328744) (lf 8781650092566125297862) (lf 136905372803301)) (node (node (lf 12819095703) (lf 3424597) (lf 12819095703) (lf 12819095703)) (lf 855786745484361882) (lf 136904298930391) (lf 139104127590573)) (node (node (lf 1368103) (lf 3391859) (lf 1368103) (lf 1368103)) (lf 9445602264933595545776) (lf 105784551419033653416149022) (lf 9445818463007429755056))) (node (node (node (lf 10403094675) (lf 3547567) (lf 10403094675) (lf 10403094675)) (node (lf 15906218149) (lf 131954281152576) (lf 15906218149) (lf 15906218149)) (lf 120410282221763) (lf 61029942616163)) (node (node (lf 50031738707987) (lf 3375413) (lf 50031738707987) (lf 50031738707987)) (lf 3825508373) (lf 131955422773452) (lf 13355938164705535279146)) (node (node (lf 106113677910169) (lf 3342685) (lf 106113677910169) (lf 106113677910169)) (lf 95509714830349899919622172) (lf 52232909905995) (lf 61030076833839)) (node (node (lf 57727649128487) (lf 3391869) (lf 57727649128487) (lf 57727649128487)) (lf 13624713411) (lf 53332555735073) (lf 25233924152))) (node (node (node (lf 86321931657363) (lf 3326223) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819243183) (lf 128657222615126) (lf 12819243183) (lf 12819243183)) (lf 6241787981) (lf 9076870068535266394278)) (node (node (lf 1946378261) (lf 3277119) (lf 1946378261) (lf 1946378261)) (lf 66524816023577) (lf 1531274456545771588) (lf 68727060930667)) (node (node (lf 2886000675) (lf 3309923) (lf 2886000675) (lf 2886000675)) (lf 4362592287) (lf 53332555816989) (lf 1080995317645164718)) (node (node (lf 101716705222821) (lf 126454038577176) (lf 101716705222821) (lf 101716705222821)) (lf 11953940565911115702338) (lf 1153045214564909216) (lf 1121531562716496056)))) (node (node (node (node (lf 1245321) (lf 7382745150) (lf 1245321) (lf 1245321)) (node (lf 129205167038635) (lf 1736788) (lf 129205167038635) (lf 129205167038635)) (lf 127007486173379) (lf 15504007363)) (node (node (lf 117658348609682) (lf 3178785) (lf 117658348609682) (lf 117658348609682)) (node (lf 11216124835161333661736) (lf 136354743648356) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 7449731143) (lf 66527500738601)) (node (node (lf 6375612447) (lf 3162443) (lf 6375612447) (lf 6375612447)) (lf 11584834533905444192282) (lf 122610110881991) (lf 132507057873069)) (node (node (lf 55528357437477) (lf 3342701) (lf 55528357437477) (lf 55528357437477)) (lf 11806208974138999439392) (lf 53332690034719) (lf 132507057856689))) (node (node (node (lf 1695919) (lf 1157561459784024256) (lf 1695919) (lf 1695919)) (node (lf 4094009381) (lf 126456320278586) (lf 4094009381) (lf 4094009381)) (lf 1477237857751449608) (lf 128108474425541)) (node (node (lf 119307817394325) (lf 3457321) (lf 119307817394325) (lf 119307817394325)) (lf 417827) (lf 7583965263) (lf 1117024664621465828)) (node (node (lf 1318945) (lf 3359063) (lf 1318945) (lf 1318945)) (lf 4094124077) (lf 123709622493337) (lf 9298240007368015970476)) (node (node (lf 1324083581899038754) (lf 3539315) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 9445602263833815416992) (lf 123710025162959) (lf 203416228479026))) (node (node (node (lf 12013756563) (lf 3227913) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 119860995244116) (lf 3288719403) (lf 3288719403)) (lf 129206509461699) (lf 13208364209916567371814)) (node (node (lf 120407194837147) (lf 3506485) (lf 120407194837147) (lf 120407194837147)) (lf 1387139474911428628) (lf 5704933443) (lf 131407546245291)) (node (node (lf 123705863938201) (lf 3318163) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021037) (lf 12765570287955624935450) (lf 7449927727)) (node (node (lf 57728185999397) (lf 3506557) (lf 57728185999397) (lf 57728185999397)) (lf 15235375299) (lf 1585320401457250336) (lf 141303956299993))) (node (node (node (lf 85772108734610) (lf 3195157) (lf 85772108734610) (lf 85772108734610)) (node (lf 16040452267) (lf 123159932829786) (lf 16040452267) (lf 16040452267)) (lf 7315628109) (lf 9076870067985174806694)) (node (node (lf 4093911069) (lf 3408193) (lf 4093911069) (lf 4093911069)) (lf 136902151184553) (lf 1531274456545656852) (lf 59930565189709)) (node (node (lf 87650737709102135901454371) (lf 3457381) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691405487) (lf 68725718605853) (lf 62129856946257)) (node (node (lf 6789194545579406164104) (lf 138548666662936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125908377247941) (lf 1859683) (lf 208915598770268)))) (node (node (node (node (lf 630829) (lf 141304224751809) (lf 630829) (lf 630829)) (node (lf 129205167022243) (lf 1867876) (lf 129205167022243) (lf 129205167022243)) (lf 126457663250626) (lf 8634112179769926238370)) (node (node (lf 18143619751945) (lf 3293473) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751783081) (lf 136354877866086) (lf 106114751783081) (lf 106114751783081)) (lf 14966989007) (lf 7584161833)) (node (node (lf 6375596055) (lf 3178833) (lf 6375596055) (lf 6375596055)) (lf 103916399583387) (lf 1108007568621101254) (lf 139104127639757)) (node (node (lf 95119098552483) (lf 3342703) (lf 95119098552483) (lf 95119098552483)) (lf 106115691323553) (lf 6510338127) (lf 141303419314385))) (node (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 11879686315) (lf 138550948364346) (lf 11879686315) (lf 11879686315)) (lf 58829040083011) (lf 128108474179749)) (node (node (lf 7969714099905612644488) (lf 3195179) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550824083) (lf 62128917192781) (lf 1117024664621449384)) (node (node (lf 35736342732825) (lf 3490135) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860061) (lf 1008925627905638552) (lf 62129856929895)) (node (node (lf 127005338443943) (lf 3424633) (lf 127005338443943) (lf 127005338443943)) (lf 5570601027) (lf 1008928926708973774) (lf 16510632114))) (node (node (node (lf 46730922074131) (lf 3260685) (lf 46730922074131) (lf 46730922074131)) (node (lf 3154468903) (lf 128657088397396) (lf 3154468903) (lf 3154468903)) (lf 1053955576194228418) (lf 128108608643271)) (node (node (lf 102815008776339) (lf 3359035) (lf 102815008776339) (lf 102815008776339)) (lf 4362543145) (lf 5839151123) (lf 129207851638955)) (node (node (lf 1008894837821505688) (lf 3440993) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 864795044787617948) (lf 14899962058) (lf 132507192090799)) (node (node (lf 89464347826474012186542088) (lf 1245208) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 6778560579) (lf 123710025179297) (lf 136905775325369))) (node (node (node (lf 1237015) (lf 3211543) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 131956025983066) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027432133) (lf 7047274597)) (node (node (lf 6241624093) (lf 3547567) (lf 6241624093) (lf 6241624093)) (lf 136352328261800) (lf 118761551593620) (lf 68727060930661)) (node (node (lf 15235063971) (lf 3408231) (lf 15235063971) (lf 15235063971)) (lf 105565935485086) (lf 68725987057741) (lf 13577312605488510992432)) (node (node (lf 8560118009301034123400) (lf 116559507521576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125358554316997) (lf 6778806307) (lf 141304224653501))))))
set_option maxRecDepth 524288 in
private def p2312686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb6a427c84f11f932ae3a08ca699531cf4653c59b101d32966448ac1958225d2651c4c10ef932862608784993f19f43e54c9d8cf21f2a64dc3e90c5932661ef84050869325e26e8838992b163c2af4c938af61fda648c3db0a01323e3758808991b135c26c8ad2991717ec37b83ed0c59322637a87f8990f203c39e866c990b17ec376868f0c59320e09f8065014520f64e5883c990313043a0877c98ff050c56ecadd006131f636986cd08d6111263dc06505a92e3e0348b8e90a325f442889bb0f9531e63a6865698ef0b8c15a833305a531d642c802098e7163c2f84c7183322c82637c369102131b61a282e318ae1fea561cac3137d31ae2698c6980d213c2633c69518cb0fac3164c6387d630643164c6185d21f3a62fc69100d220ee4bb862c907320ec41c4c5d881a143262dcac3125d31664e2884d09e1315e4e98849909226fc3e74847908e273a62ac3450ff5314e03482d498a30fac627c62d158625d2626c0310eb221b44ab899c922f2d3c317481586d620521b1c9c9122d0d861b1802306c1312e4118c3298930b5c16c82dd06620eda5ecc4cb17b1311e02a809096b70d745ad4c45890211fc3214c438ec607043374c3f987e31063968800987f2e244004c0d8836303261ec7c5001a106433686730ec6070a61dca850a5e29aa614cc2918731a7c3488a06986f1d8c3d64c2998522a52618c8010e5a1cbc6184c358c1a191a619c8010e561ca4618c029185f0d744024c2d85ca30ae00980a898531a645064c278cfe1a645044c25824a04bc1d94c23894e126c3d648d185460e02459c8b311a130862968524983f16dc2f54c1d8b1e306a587c763161d306e39e880e98332be43e54c1785421eb2423c847182b26f43e54c13837607f2608cba70f95303e4d48910981b1d843364c0b8dd6190a604cb51137924de42889370a19301e1b58b9c916727444594c05938224ea601caeb0a1930064ed893697ff0a3c0f14bfd964625c2477c03106ea21ac4cd88ee97f718043418bf9881a19525fbc60f0f7d2fd643e89c9112d2ed62458bb490df2564422c031108a21ba5f9c33b06212fc626085d697df166c5e24bed92fa276c4854beb8f7a1b8a5e0cbc109ed24b649689d112b92fa63da84f297cf234c188884911c52f961e6841e97c703941974be18e4a00a245dc84f11752f7e3aa880e916b270445a4bdd97ae1fea5edc59f102d2f6639287ae975b1ca45d64bd79582234a5eacac1125d2f4e3a18bd18bf219525e7c5f90cb12f362fc87430cf6195a5e5c97311652f263ab8810978f16545e2c743101d221e5d98886978709e401c4bc1925e17645dfc84912bd2ef635487e897772ecc47b4bb98b3e2ede2eb8bb5891a203a5d9c9d111a12ec62d88522975f24344b9c9d112e52eb6395802897572714446c96511192c6e3e18b1a97531d3432e4ba7909226fa447c9c9111d2e964df89c111f12e8e099837e9743204c24c8810973f00c406988671123272c4484b9d8b36204a5cdc45b0ac92e661b48812972f1d244074b9585560ed25c9c5a510252e463a58810971f134c27948b7866a1fea425c84b116d2e363db88cf13b626b25c5c5bb08b2159a5c4c72f00512e1e3568b8585ee1faa5c1c7551703167c4074b7f8b1e203a5bec7fb16f726f45bcc9d1139d2dde3e1852f16eb20ac3f44b738a561fba5b8c52b0fd92dbe3ab881896db16544094b6b8b1e204a5b4c73d0cdd2d9e5b082d296cb0ccc18748d9909e23625b1c52f16512d7e5af892c96c323445afc84716bb26f43e74b5b86b600a25acc7d1137a274446882d6926713cc426c84d12652d5e40f87ec92ef13cc498c977135224c25aac2d716a724cc4b288d696a327444964b4f95de23525a6c6010e9a19525a5c74310212d263e98b478caa2d1659189ba96872be43e84b41937e27044d24b3f8ada1fea59ec40b0ca92cee48889a913852ce629a87e8915b26e44564b37861e237e42888de966b143424b880e9173244c45c4b338d4a1fa2489c84d1225200e38c880296631cf440c4b2f8e7a2042484c9b912112cb630087b68b47136c2d184110a192cae3e88af795ee2342594c8270fd12c9e44a88c39336230a592c2b506760b4a591c9db12f92c861f58630963f17e43174b1d89aa1eda58dc52b0a452c66323864509061c9c0144b178c8e191424183f8960b12ac5824b15843e1ba2589c5fb0dda1b32588c1bd0d5a19ca587c76100712c363ad86e896171f043df4b098bf61bd43654b078bf61bd456586cb139a261e4ed8986960b09f401c4b038bf61b4a580c47d048a00a257fc47d0ac92bf623e880095f70c742b04af992e62bde4e889bc930726a44c14ac7958e001a57ac32915e704cc2b04af181ca1582577c84b12ed2bae575893695db18543df4aeb90a224aa574c6490c861acc0d34ae786b22b3a572c2bd15c70afc0074ae18dc61ba41288adf88fa00a256ec86715b7008441fc83f10b520e641c800695b3186c22d86e695af18740074ad580d62b4e00380211072272442c4ad18d1e18ba567c7210e3e00a2566c6ff15970d143fc4ac988aa0f62563c031107a272c4334ac590ce00c2561c7f7158321244e94abf935a276c4dd4abd87a20f3c3704abb837a19ca55cc6830f992ade34787cc956b1a0c3e54ab3942a0bb44fc4ab185c62852557c1030051) (q (ReplayFast.packedGroup 6 0x27040bb494393a235f21e5c9d1079525064e8894291c32744470490193b62402435c9db10d5218e4ed886291ff276c4a048e791fe239a025c965009524fe4b289469253259449f423d935208f23dbc9b70f6d249e4da87b6924b26c43db4901935a1eda463c9b30f6d182e4b4860a914725b430548a192d6182a439c96f0c15139649484e490e3249c272486d924a13921e5c901079508f6463823c82ef228c0bb486b914205da025c8730095218e438804a806321b4018485f90d600c2010c8630041217642e80209087217c01040079086001a420c841000d2c5630e8b1497a719ec5e94b1d8bf62c7266ec69919b935962fc8d6499d7015c6754c5985d231626c1c5f91b0537d63078df499070b846414bfb8e7e2fea5d4c60117512e163598b8499d31a046744c438c32310a586c61516192c4630c8b109b7b09046de4d6788f6359a70ac6b30fdd384e11f82b09c23051417083929c1f009c1b34e0d94be382e3a088109c1311642af4e07802e07fc10081790391381620d8676965b17c42f5815b0a8126be4e889af1659380e1aa88049c0305541db4dff895a127c3d64dfd8f4e12843d74dfb88b218543b286e09bf30f34339498d935226324e7c9cf0f9d37de0d784010ce530363e28c0c91a727044694de38f8a1efa4c4c9d113112e1e08083b090cf1f045c3485b9bce1d4401888671396216c6f186fd0df600826fac71b0dc211ec32149cf939e26f26f9c12d065137c602e80a29bdf1c5438b80289bdb085c1934deb81fa1fea432c865006137a6122822299e3103467843ef886e10e41dd83ee9bcf16046f2c34d0ff5378e3fc87f7069a0d2c2bf80209bc316844094ddf80ca0d3416a4ddd81fa0b526edc17b064d2186010895710c137662d284db0a19375e3d8862c9bab30444d24dd38dde1fe26e8c56d14ad373e2f387ae9b9b1e9c24087ac9b97049c1da4dc98ff62de449c4dc78f8614cc3f6483d907a001a6e2c291107f008441f88ca97d72fac1934dc380b60b5249dc9c11276143a6e0c6ed14bd36fe027810300f536f60bd81aa9b77060c0c083269b731ef4307861304460c9a6dbc56d0fed36d60c681af03f1273e4e889cf0ff136ce2ca8d129b63087c1934daf8f861fba6d6c1230202057a6d5c15301c604d26d0cda10ca936a635a87ea9b4f1acc3f549a18dfe1fe24bec9a112f936965e28a609b47136c52b4da18f6214426cfc77f0ff236765bc89a297c30cbc193810515c11cce3938be08e631cc401387329b370a440188865119124164e48904998f1a4c6634d999022365e1b58a149b2b009401187349b2720146c8c5610abe09441bec10515fa00a21bdc37d00660dea6c7c689081a1f2c66585129a8f274c4af85811a8e1fea6c6c5ad1025362e20e849d09561ea26c4c4890a19361e012802706bd3616260873f0d0a1bbc3be4d838cfa1f345a286589b0328e419a8a4c9aff12042664d7d935e1eda6bdc1a10c8935e65d784349aef28b45188d7589aa33126b9c6af0c9535c6124835e9adf0ad45094d6d8a5613f258ec3eb163a18b457789b29a73002c0068d389ad717e42fd8a9a9ad304142b24bcb9796077a432c9c910c9359e1e7845e9acb19545fe862c9ac7042c5d64cd38f6e334c2864999939226626b0c031010a21ac4cd88829abf0ad4169493189de24c43184d5d8e9a329a6adc6f50fed356637587f69aaf0a3c3c24d558cf618b26a8c6ff1aa124be4e0892e9aa70c943df4d5187d6316e62d84ee9a9f1df469889a28a17142c21b4975938225d2444c9c1111135364148bbc9a971ed42784bd38dfe2f4c67f87f6921f27044874d4998ae1fda6a3c0f70ba51b7e36f832e9a8b015c0734d438f8a002c20c80910a4d34c64e88d309a8305142ec4d3f881a34f628686551a77260c49e4d3985821efa5dec7c1177926fe37f87f713a627044df8d378d1e1f2a69ac1bd0cdd24464d48911086934ce352866e9a63273c3fb4d2f89b631724d3c9a9134d34b62d28cae9a5713042184d298d36349e3e58d25981213ba691c595101d34864de87d09a3f1bb468ec5fb0c5d346e353864290d321a40184d19881a14425a3cb470f95345e35186429a231a6c6888cde9a2b0da41d64d138e9a203a688cbbf0fa5258e4b289629a1f1bbc3fb4d0d85ba0eb45584d0b96f61ff2684c45b15b20c942b34d078dd61912682c33b0ff5340e600895a96e31f0c5b84d01956e1bfc5614cff9646273267ec9d911b20b4a4d0c9db134133ee3b786e099f32b0c3e64cf78ba61fec67acb7912b933ce39f8cf18c02195265fc401197d33be1c485d299db0f6c27f4ceb99aa1efa674c199163d339e60d86e099cb1bac3164ce38d36337c5df87ca99c301a416b4cdf898217424c0c9c1130133760cc82d3169e2c8266dc06916bf2d7c2784c5980d231643e84cd98c2a1b8266bc36b10253356004800b0c3d334e49c89d1135d2bae269840d07d6143457584ee99a30bbc0a287cf0ba62efe5df89be9807300c65c4ccf83320b6a666c28f03c1332e60089ba99931a843e84cc7851e1dfa662c3eb09dd330e39e87a89983134c2774cbf8e7a195265ec69518322c8265dc59b0ba132e626984f0996f30643174859804211141b18858996b1a3c659c7d315f218ba55fc7b7157e1f42658c36b102132be3a0880e995b0dac5b648fd96c2) (ReplayFast.packedGroup 6 0x136c15a840d0a1a334c49e895b0bee303c391880f0c861cf432783db1d8b1e9425884309d8739541828a210f821fa43f5853f1d830be47184ebf801a05e458b4ebd9a06337a247c6a50d5e123c53f8ebb978a29ea247c6a50d5e123c75cca8b178a2a1a247c4db0d5e123c62e895b92722d44409880f06d61d0c4ad8a611d1301a42b484f092b730044ad8813101e0dcc1b887431cc22982247c4db0d4a1abc52e8a9d0ad2337c4af895d125e30144a084f10aaa154c0348063019a123a450cbf511423a245144eb795562f145504e899d12287275accd7148d3ace35786449d630a3c16f83909d5f0be43f84e899caa28647448a1a9d47034c036887911253a264fc8c071d1217dc7418ea30d4a1f043f487eb0a723aac391864307ee202c5ad82fc9d5b12ac20e4eab8d8238b2753cc1b1d493a8e7448601149632bc6258a9c9d13136c15a84e719a6250c4808927080224e44ae88cf127e143c409880f1d121cf40c68ea51d4e3a8c754cea90e862a8c73b8a4e9d53292c73b8a9a9d4710347514ea7995e1d347518a9c9d4b183435287c10cd93a8e39186af0c8a1834742cc4b149522862738bf50c4239547428a83151e2ab453a8a1109b60ad417387cf137a2ecc4a088a112853a7e1428adc9d0b28644fc8e551d463a7c4a08bb30c42289c50d881306d60dc41b9880f0f62139c4508a471cee2a2430386090d8e1d442ad8869019e2102450c2e710260dac1b88373101e1ec43e789bb138a30044b1850d0a1e0f1c32884971d1221a40c78e8511413a8e15a8ea3141e280c26d8943137a39643e74ea3856a3a7c4a18ea189b6286a74fc9bd1d26289a74ec60d0c853a6e24e84cc97eb2fd450f4e87850a1e0a742c8410d8e3a1a5fac3051d0a2fd274cc62f158a1bdc56d4e9786e63a561b88adc9d270b9c3e74e919cee2a92742ce5514323a1450d4e8f8d521faa742ce8514393a360678ad29d0b27e47428b9c90ff20f443f80849aef14e46bb4e8583320ad426d84e71d0a24044938cd312b6233c494893f13623a242874e8b90f22172744c11d06e2203c24b885f10ca21ec44e8e8b0aaa174c0658e889d170ad42b7856b18ea0cdc16c8d5f007a0b940364e859d0a28a2740ce811b2d3a26184814705ca357a743c0430ab53a162fd8e83860a38c4740ce77144539fe5018a8103320b9c3e78e6d137939f621284ee9cf70ad44a14e799caa204a6bbc2f90fd92fd672a8bf5146628b451a8a31145e15a473c8b511aed397e72f80d09cf328b45198a3109aa15a449c895d0a1a143c2e885d31026203c244811304d2217c44a8e790aaa25144978d769cf3044c02180ed01a12fd65fa8a169cef2004402835d159d2fd65fa8a1e9ceb0dc41b58e60891f1434287848f102639ce1b88d6097eb286c4fc8e5514322fd450e4e6f95fa0f6424188009ccb1bac4004bf589aa15a4737893912ba143c2e885d30226399416f82e517ea15544a28cc5925e33125fac1130196033c0a38bf5010939960cc84d51ce617f42ff8cc5125624d447f88d90aaa154c6af80cb019e11947324e738332135415a8925124e1edc4a2884d11b215542a98cb91362357c065846500d20cdc738c14710862272737c56909aa2d44662491b828e111c48d889c9cdb0ad45a88bb312860b5c6af85fd0bfe01ac0318337107231d4735c5791cd30fb42774e5d8bfa3972733c9eb1cc227a2732c33715a5398e44b81469cc313542b485d10ba62ed442f889d028e03b407a855509e224bc4a24e5f91222b1272ec5ff158d396e2e98bb90af22b7272cc2e713f126c619989b09cab395453b8e578b4a29a272ac5950b36299a729c2110dc93946546856d1501393e00783d50a49393610f8be09c972a3455489f50ba617440a0813b097312fc25c8adc9c932dec6444e4793f20bc44ef4e4594461bd450f4e43825a03a2720c2f10026078a71fc12702bd38f6399802907ee192271dc27704f6062a71cc1c10ced38de10f8def0dc538d66f786e09c6700dc25286e91336088204ac131012931e63008c789c63284c717cd97102538b65128e2b995e288a714c73f0d95389e09680e69c4b35ac37a862c9c4717ec3164e139c262a8c37a8a949c43130400984369c3f12b43b785c1806617122dfc5c1006a16fa70ec61b0f7d386e09880969c33185c3364e1793f20bac4ef4e138dde1bfc5494d7d941e28f44e88a96987f26d450f496b92d630f619d87f8962308fc37149db879e0fc44e049d186761bfc4da89cb97ae1fe24e4c02501cd2706370899b0e7526e6324896f82f625ba4dbc69d0f9926d60cc8b249367116c22983fb09f525ae4b587f693630ad416f89ad83320b4a4d4c45b07b1266e37082450dd126460a282eb072d25be12081a692db2af430783f708ba1b824b5ca330ada28c20cbc197163d25a630b8c3c92cb209461f49578f822c42479c26b1c25008647980208063255c018489f92ae227a4aac95712a9228e4cd88a290bf266c42f48439336210a003c99b000d246e4cd891a914326e445048419372210246dc9b911b522a64dc88a8910326e44404879937221e242bc9b910ad182e4e5860a90e3272c438494b939626424a3c9cb129524664e58918917f272c45f48a79396229a43bc9cb10ed21b64e4886c91d7272447548bd939222f243ec9c910f924964e0892482ef))) (q (ReplayFast.packedGroup 6 0x312c6178acf1c593d1e4fc8f4d1eb60ad4717858f101a3d1c47188051ec70cc47b0c3111ebf03242b04f5d87d618d27a3c8d31e8d3d6e0cc8f5b1ea620027adcf4b1c5d3d663a18a4a964f034c593820a9eaf29346578a4e9eab292477e86af0e86293a7a9cc2f1862312c5678f51952a1d045494f4f949a1d045274f4d901e3d2e2c78d909e9317ec5374f479abe3d1619888049b8f0be46e341d38efa074c3c04f438c42312c6144f419862287a79fc77f0efa0a1425c4f3d89ae181c4924f3b80d238445dd82d49e732b3c79bc61d042a1b8a797cc4b141a1d047974f358f821faa799c4d30a1d3cc619b82b5033608ac503830f18620dac4fe4f2f9cee282a796c2b506723cae03582d49e53049c1d94f2785aa03bc188487190e2250a792c01303c13c8e366846b0da53b9e323864302f23b9a790c891117e082c18a803f01a53c7e45f8ac49e3318343888f189e3b004c21c4f1b8c1a3c663518644850726f44e38bb311c2213c1414f178e0212fc3be4e998bf61d4c74c4283856a0dac19982829657066434b8b2b1abd3a467488c4b195e2aa278ac1990c693a562478a291d2a285a789c0ef1e23098c5cf428385aa0c441c88e11072600fc076828300da21e44344d91900a36444004f0f99ae2902751c03f1d453a561828d93900a20041288d931d2a1c643968029020a042c2b285011e0f12946b34e95900a20041288d931d2a042c0148afd0aca013c7134e9584a2140424183fb00520f3c6b44e7f91b2271c66440cd89aa1f3c4de8b51128213bc2aa85531026203c066846709263a52733c5711cd129f63ad866c891f123c50e49358d4a1abc450ca870e862a2a247c2b51142123c4fc893505ce29f42ca85a10b3e295c5418e7f14f21f3c4de89c516a22ecc4b18e67158a21a443288971e0e250c7858f0d18d213bc27883c100d6018c56d884108da05b42ec8c77028d3c362be857915b53c2e1738ed7856a3b5a783ca5705ce0ad426b84d91082063c63b82d71abe01ac03484eb066e051c56d8ee58976176253ec9f905ce285c3e789c512c6203c7838e7f14f22a0c39e895b14fa32bc3a68a7f1dca29ea73fc2e70f9e26f45d989730f920ad40cc86971cfe3c2616b87b109da18c2783c81306d60dc41b983091cc13bce2b58ada926b28a477989349d831f0c29987e90fda1a9435782f914f629fc3a18d989ccf0dc4408875312b629f2662c18f032a323249aca1b101e204c1b5837106e60ad449a8a6309aa15a41848e6112be25744978925128213bc2a983eb0d8e2a5c4ad8aa4926b203c409836b06e20dcc15a83050f86285c26a8569198a0c2473a853313da399c4ad895f12ba27c449289410d8e154a184c56909aa0ad4172806918d224ac49a88ff11b2155418482d4998b1f0c0cc8ec10a662d547338cc512bd2d561728b549d831fb416e8b551d82277a5aac06916aa31a2782c4d709b220e2781c5791d5539d673a87ec9e030be44ef4eff99be27ca77eca490d4a292a77dccdf14c13b9630686a3181a3b8c772493d80d22772450c8a11439138e27188409143228449e4ef599ae292249ecef312793a0e0098869086e10e448483bb082524f67418a28914327e4450848f145224f477a86791df21a6454b4ef98a561f0c3f44ef5927a287c0cc85fb1dea2354577863107b6289c77bc52b09f53bd677a82b505ae016c6b68a269deb0b745b88a26927b1a8417387cd137a2ecc4b98a1f05ce0ad42fd81990c5e0b4c375893c914328744508ef38b2a286a778c60709c2250a777c1470bb13bb60d981b1158d3bae09d886512053b8629684fa9db32e9c66448a1891e22845144e818ad63aaa450c8a11d013aae25d85d091431934409880f11420dac3a68c4b12b62932740ccd71db2204c407873d1dc21f14306866d08363b8c7728eab1d013ba632386431dcf093c0d34ee58e461e92771cc4509993b865258c4b11413b7e5078eb115513b7614783909db33b647414edb96b6202a76cca210d463aaa76bc3371dab06541694ed383c607840b481b89d9f2a0c5478aab178e2a82764ca1b1d8f165450e4ea989c613840668ac69ceb277c17c8a1497eb1304551493d8662202a450c813101e0dac7548caf0e9a2a72247cbf5114228a42478e55127a29545398a0114ce29a426a856905ce1f3c4de89c516a225044b184f10aaa204c03480cd1ce924f672a848f1d92256c50d8a1d09b6204c767837306e20dac3268d131d8e282c5528ed30ad21a2c49e4ed394163a4c5524ecf89b6203c39e8a23195e3b3c3068a170ad238b439187a50c8612c41ed85d11da324b42774937926e26ea767ca9f1d8e282454e82e70ad21c8c3d287cf09622714765c9630ba13b2633c82b51d96136c7648a8d0f9626f44dd894318021434407865112b62a1c54486a3195e2a2a765c67914ae2a0426987cb137a26ec4a18c010a1a203c328895b14f629f43518caf14fd3b2633c84db10263b2c1b9837106d61934689895b1d8e3b245524ecb89b619e4409880f06e60dc41b5895b1d961a8c76685691da21d047674ed18ad22aa449e87ca9d9f2a946718aa29d9b297c6578a609d97136c54f8ec71d931f2c2b4893d938a31644b18e60891f286472a848f12793b1e52e8d1314bd24f650d893d14393b0e1ed818d186924f672a893d1d85256e38c8800927b) (q (ReplayFast.packedGroup 6 0x220c56d822f062a034c7b98df08ca7151c7ad88d51096233c4e98d050afe0cec3fc8de711c60dac1b883731f6a3d7c7d9880f0c9f34142bf833b0ff2379c1b88373056a2b6c42d8195045e1c2c11a831501a6012400080031202182c327865303b53d7e1b88373056a0cec2c7859f158a2b6c1178f5f06293d6e4e98fc48807100c4e98ba71eb53d9e3a8820a8867217c562887b1e4201b4020803f124a1b2418a44039a0a379c2bf8f6711a6243c6028ba7056a3b5c421887b06760b5402d8adb06e20dcc3e78a63158a167c27e850107b612d47e3805d00263f0c20184329f8f298c03689f5008200f4296850f14e53d9e2a38f671f8b238c682857f1bce0dc41b982b50676357c76b8fb9031e2b6c4308315158a23142cf820b10b6203a7dfc36b06e20dcc7df4fc39abe3b5c7e0c18f15a53efe3e789bd17663b5c56d8ac50b3e3eca7dec3f509f53eee0dc81da9f730ad476b82d5108600fc44a80d289cb000400284e49f67257c44c8fb315893ede5b08f0a9f6b257c44a888f10be225c2cf8fb3976a051c2eb4fa7822a174a73ec3c71cfa3e9c50e4d07856a0cec3a587530eae098c5458a89150e0c3c30a86a911c6239c46989d91abe26d43fc818d1a0e2a127d8c2b513a62734469892511be0c4418781750d92082c00d819501a63ebe03182d89f5b2e847d1c2b50676217c43288951f4634143fc85830b0a31d459bced7045e2cdc4674fa3856a274c4e688d311be3e8c1884fab940a0ad419d8a8d05ce2cac5428fa9137a2de447087f9061e204437586c304061cf47bd86e315113ea65468cc914093e9e2bd8d05139a204c2cf85a110220cec15a88df061e098c18889d311a624bc2a38f9110be2b1444a80d300d60b64278816b1ee93e9603582d89f470ad479682d500c6034a7d0c06b1f3f0b64278818f1ee93e4626c806309e139f61e38f911cfa28727cec983118d2cd62d58b349f3716ac5ef4e7d93f2365c7c582e50af634144ef89d712c6274c602892f1f2e166c26985d11cfa14327ccc9df1b2e3e5e6e38a189f2327e41b883730a8e3e4454682e70f9e3e5617382b5067626f44dd8b791766238468287f91e16357c79682d508ee063c03184eb18ea21744208901111e22f430380d31f27082c18a4f919f163e3e1738a269f1b174c40785d1026e12341d883b510ca092444b836501d6051a7c5c57b1a0a275c4b189d311a624bc1b88373056a0cec6af8f2d1dae0b540c7806307c23d1e2cf8f4687c321941f08ac49f1312e42e84f878f8219da7c2cdfd09993e0e200843080cf21945628f0d00ce3dd45af406780ce017c1f0cc7507c220f27c0c91915893dfe2ff85fd10793df62cd8f32878f0f1c50e4f7b8c1a183c543874d15113de6545874115110f1e1e38a289eef3c346348f7589ae136441e4f738086021a7b8c8d7111a213446a8c0f15de01a400983eb1ee630b42e784389e9b183c3224f4b8c1a3a9420c8b169e772aac5a58aa09d2b06041104e7386e639ca748c00718ed123e3e789bd17663b5c79689c512c6063c0038f7106e60dc44068e5a878f3a541e3848e9cdb0ccc79d44ed851231d21e3c3c709da39b472c8a0e9cdb13b41e382e705be29447a58e90985f0fac27944ed878e0ad4617838309da39b451387cf137a27145d989631e5a3b5c16b806904ce0dcc1b88e5b0b3e3dd272dcf4d028e396a133c2b50f9e26f45d982d700d23b5c79689c512c6270c4258811102616842cf82671eeb2194562889718ea3c347b6426784ba099c35081da8c4713cc48085fb0bfe17e431181b90eb20a2c0ed4f7387d61a6427787b116413dae12e826703b53d4e1318adc9cdb0e0c15a85470332063c0ca8e6d0f9e26f44e28b511766258c7968f71000e20341b983711cb63d340a380691e622ed45ef87510ba215e4662886110e7250c27983c110e53cc63e789bd16a23d4a003c7cf1026167c2d08811137a2ecc79688e116a2063c15a800711c22d440ca818f03320ad42bc8f0d198a218456289430ea61d5c131887307820c3c16884f2800f3dac00384d709de3cbe1e08942800f001c420889510d2034c7b94e6d98622a5a276c2b5141e30c450387cf137a25cc5d98f2f05ae39b43d884ed1cca18ca797c7cf137a23846188a071e62064c7978f709ee7098c18b4f639ec6201a7b8c7cf137a2ecc7968b51101e20442d0859f06e23d4e4328869158a31d478683e11ed62102617c3c7185e3d2c7a94f6f8f9e26f45d98ed71e5a27144b18b51056a20441b8886510d22b1444b8c751e1a0f847b58841031e0b5c0348f6d828e3b927b5c4d900c62d7a1f0c4d707c213ba7b3c8d9138e3d6e3e78a269ea70ad4409837306e20dac52887cf137a27145d989631e5a3b5c72d8f4d028e01a47a282d49e9b225c44c88651e1a3d1e5da85d0985f0ad42a38a0f13fa0dac19987cf1022204c4de85a10b3e2ecc4708f2d05aa0c4418780631e210f1e4fc8f4705be28547a582b513f23d341728f6710023d4c7a1897112f23004426881306e60dc461784d30a1a240424b83c70bfe2b1441e83eb00c613ca617cc2f18962b3c7ad87411432371c4f94f6992ba337a7b3c1991e813d9621285d69e871bac7a18f5c9eb729bc6e389f09e8f27e47a68f5b1e8e3d942c7880d056a20141988d5f119e237c18880c90ac62bf45ad4f659002) (ReplayFast.packedGroup 6 0x396a133c2e7091e099a7f5c2e70f9e2bdc7964fb785ce3eda7eec4b91ddd3f5643284b9112e3bba7b7c80d06d6167c2d08f6f14a13f4e19e87f9045e0c3a743c74b1d0d3f1e1b9837115893f165da8497086d3e3638581969d83204c1b883730ff61fdc2e88f47067a11c456e4313861e0c4c15d80d29c831a847204e5d88ea3c72327c9d3139a23fc2aa8553019e0c342498e5d124910f621e8552878f27e432783c7123728741e4cb6d14350f1e50e8ec105ca0b7c17382dd0c9e0f1c1e48fdd143615b468289d712c60dc41b983690fe60c147c68d9687930dc41b98369060a1fcc6e88d0513a627344eb88ff12c6286c2ca880f07923e3452043c98b2a24bc1b982b509aa24942a9855509261b1c1e480cb09de174c2e8846d123537462bd8dd09d8327e47608a1c96e329dc5468b7106760ad468287cf1cff26f447083110a96204a683ca8d1cfe2a345b8833b1abe063c0c682b505aa3b5c5468b2b150a29dc1b88373060a25ac68286eb08ee15dc56d8861158a23144ca85a71f8a341c7e18ef1172e1c327e2c9bd0f9a203c33c8f7b0c89341e4708d069d83193c1e38fc51e4e2db47e387cf15023b0446c89d91fa93b065b68f27136a29e47608fd313d13b065b68b9d1d82299a7e2cfc511b22764682856d14353f161b5837106e60ad419d8d5f1dae0b540c78a1b0ada165468289cd13ae23fc4b18fc51a0a275c4b18e639e8e174c43280f51cc53f167e8805d18af16547a385d1158a2b6c41e846509c2154a424ca8118ae2d844248fc49fd33e2c52b8a631fcf15b47f2cc571a093f8e08e8115014d3f862fc86810c613f7e08c8fb89a0f00fc020831512860984329464f8c9e2872459c2b5067622cc5468b3713a6273446988df05aa0c444088813174203bc01f8d0702362e7a7edc89101a52cde15a833b1a0a1fe423b8b371cfa03cc07e831105aa3b6646988e291670ad419d88a31166273446f83110236204a459c2b5067634143fc8477166e212473e88e301e60c42443c2b5067634143fc8477116639f407c80fd1bbe221c0544e7d8b0e210c4a648b3832a3b5c11a88b303c5228e4518b719db2274a451c33b16560ad468287f91092238c00180fd1cfe0b52001c477056a0cec2c38949129e253444780211dae08bc37e88cf11b20c544e380d30f9a000400180490d16228c480464f9cfa151c1e3864f1fb627fc7ef881305ba166c5008e5916e2283a7efc8131e4e0ad419d85a10b3e3f7c4e989cd11a6237c16a8311061e204401f8f109fbf166c500859f0b42163c79382b5067634143fc857f0b963d4c3e78a0f0f8614ac6b68ef909f6147c02d867907b6100416a88d5181e10c27a9c2b5137a2ecc4708d5f061e204411c8f529fb7285c7ed82dd05ce0b944098fdd8b36289c7d987ed0f8628627edcf271fad3f664098fcd9f9a3c9e15a833b1e4d3f5e2a382b506763f544e989cd11a6237c16a8311102600fc2d080d3112621e47e7806c9fab3f344094f279bce274c4e688d311be3c9a7e9cfcf10253f466f38bd71bbd3f3e2cf85a1056a0cec7e689d3139a234c46f82d506220c3c408805d1e213f362cf85a1067634143fc857f166e2b6c4308ac5132a204415a833b0ea6098c3a5830f0e1a238c46989b4966f0ad459b4e8b9d1601b27e5ca6305ce3f263e78fc7856a0cec4de8b79176623846828de70622204c2bf85a11f71193e32789f89f6b275c4b185d2810b144c286804501093d9e1b5837106e60ad419d8f670f9e26f44e28b79176623844468d051bce1fe46af82d50afe08e402e85cd15b6210c63a8861101e2b1444a88bd132a216c3a480d30e1a0c540c9820a9ecf0cec3e789bd138a2de45d989631a0a379c3fc8d5f0afe08e47b9464f9cfa0f1c3278f67142e0dac17282dd06e20dcc1b482b506761fcc1828d9713be14e46bb8f970fe21ee43e0859b14423ed44e989d711a6258c5ef8f8d158a15fc2c08adb09fa065402d82d89f6b166c17289df0a720dc41b9833b0ff21bac27d880f0e7a216c3a18a23144a1b8455e86af08a60fea7ccc2d900da00f601e84df0a1d3dce56d8f73158910ce42f843310f600040364f67878e39f47c7864e9eb7016c27e4ee5832a0b62327c4030a8e193c772833b056a234c16a805d1bbe357c0c78ed706e20dcc7ad89d5139a275c4c688df12c610fc4078eab1f7231d418a88bd1ece2192755c57f1d5510fe1b88373056a0cec2cf880d10d22b144208adb1e4210fc37d86070d953d6e19d82b511a6377c4da8ed706e20dcc68287f90afe31d44308865132a167c407885b0e921c32772c8d306760ad416a85471eb6275c4b18ee50b0203d42e9859b1f313ece295853913cd3b967ad89d712c6234c76b836b06e20dcc7728f738b3e3d1c5da857f1ebf39c42eb4ee591a63b5c42f8ac5113a2b6c0a3857f1dc93d6e19d88d31abe063c15a82d51dae0dac1b883731a0a379c3fc857f1f7231d456d8843117a226443d814700da010443289250b3e194c18a88e512c62eda329c6c50415193e2a388e313a63d6c46a88cf11ae212c44686531a0a15fc19d87f91bce151c2e6880f0e7a0cec3fc86eb06e20dcc2a3885b0c9e121c5ef87491446289451086150d521b843d284530999193e1b8837310be2b1444a864e9be311e426645cd86e20dcc15a859f0b36173442f8ac5112a)))) (q (q (ReplayFast.packedGroup 6 0x289a730c4470ab5001e0038a289cb7004c21a487390e21592003c00713f1173634d87ca850704b42b24007800e0f1c173887305060f1c00385cc9c97051c6eec85f113921ce43985cc96ab1a840098fc490e70b9c63089bd138a258c4e18c0f1f6e203c409869d0e922ecc63d837106e63f1c25c8adb0ba211cc78e42838d3a1f344de89c51766258c785828290e3040c02780768507203c3a4881306d60dc41b982828b9b2d54409428390e6217c4ce889d1d21001e0038a2684cf0ad41998e110622238447b40079452099c17487cf137a2ecc63d89c3134e23842cf85a10b2a163c15a83c7000e280c2b080c90506204418b8311045a098c1988333158a00c440489fd15b62334375882309760a44506869b0f090a0e2cf85a106e20dac406803113fa23344118a0d09821a6c3be8783046a0a42003c26705d21f3c4de8bb318f6270c607859b0b3e16842ca800709ce0f1c7db8ddd102217341418a45104629fc34e87430e9612e474145cd85d22ecc63d88e10b1e0ad42b080c9062e0c4419883331012098c4b9859b0b3e16842ca84e70b9a1d0456288bf04160004002817510e117362cf85a10b9a28926eecfb705d21f3c4de8bb31386303c4d383c705d231ec40683710b3e16845aa869d1f8e12e479f8e5d15b5331650a88231449323e567880884cf001c51482670b2a0f1c50d89f905ce3a4c4de8bb3133a270c4d388e112e63edc2c785610192172c2cf85a109ce0ad41418c8f10220c4418b833104c620245628877117e17345128741041600040c7806d05ad323e5aa869d1edd2d5651288231b2d267615a8ddc84cf16541e38a1b1452163c2b0855f019227e41738e93137a2ecc4e28963131223847db859f0b42139c15a828304ce204418883170672098c562885f15b622747b645cd90461c8c3898a49149a066434b8e9884cf167c2d08371101a3f1c42f889d142a22fc21d82b5104628947ee83391abe0b5418a818f00b601841058501107a11ec30386cb16b6323a003c007143908f615a82d506220c3c031811b1e21019e1f384ee800f0ad41e3823d000e204c407837306e20dac0338a111406283c4ff89fd09aa15a44118a0d195e1d247e3891904ce0ba466d406790260dac1b88373101e1734172806714ca298c52b8a4118c2208c7db89bd138a29845d989630e9231ec7e38adb097215ac2e8406790260c245aa8a810afa15e403345cd90260dac40785cd14ca298c52b8a4105ce208c530869d0e921f347e389bd17663c2c4ce856f1de526766718a6290e7204c1b88373101e1d2442f889d06d60ad47488e6306720b522e6c8130b9a15a42be857915020b9c7498ba71f7d1736409836b06e20dcc40782b51cb62ab45408a5110462aa465787491f8e123e48c826789aa39844af895d125e24944a084ef0aa60f042338446800f16542d0859f14062a0c52b8a81000e3edc7498feb04ce27141b8836b1f8e258c42f8a451e1a2274411814714fe12e42ec423d878e392c2e689f910260dac1b88373101e123c172823d14ca298c5208c611f6e208c4de8a611d9a25cc5d9869d0e9231ec5628adb08c611dc2398b5b0c463c5452d46238e32202211ec2e510260dac1b88373101e151c15a857d0af201a40338aad14a2208c5548caf0e921d0c5528ac510d200c454f88911e1a22b44ce8615066e06541458ed711aa233c46b884b11be21343118315047a034c3ba80011f75188e39e8203040a1b8c7ba87190c462a5a033c06905ca204c1b88373101e0ad46308fb7137a2d445d982d70332063c033886117be1d446628872891f204c1b5837106e6203c15a848f14ca298c52082e71046298434e87490f9a217c4de89c5113a2ecc4b18f0b1d22377619c8ddc9d23051c25c85d6891f15f4513881306d60dc41b98fb7091d17364fc85cb0b3e16842c782b51d220b942e68a6514c63edc74989bd13860a0c2b08973176623844d38a41019231ec4118a610d3a3dbc408831716961cf43a0874b0406297452f8ac50c2a22fc56d86e3041611cc38c818f02ea18c452d4f6f901a3f1c3be8be788ee2b6a2e6c2e50b3e16842c78547056a001c5568561019217344088ff514a2208c554874b158a3c3419b8be71dad173600385790afa0b942e5859f101a3f1c7b78f0d10460cdc76b8aa911aa233c46b828b134e237c44685cd0f013a467488a169eef2b14777c8bf04153a462a38a270b3e3edc7868fc704cd392e2a383c71d22289c4fc8a171c96396a748c9f91d22285c2a38a27000f167c2d0806706e2001a748ca170a8e289c7f58eef04cf0b9c74989bd17663a441334eef85ce3a4c4e28963174e167c2d0837106d6365c514882310ca3efc5128897097e3bba725c81306d60dc41b982e516aa29945318a4118c23edc41189bd138a29845d9896318f63e225aac2e510260dac1b88373101e0ad47fc8aad14a2208c55487491f8e22447258337032a3b5c5aa88cf09b23dd446f8205062a006c0694e4b85ca01a404c8e4b12be24bc4698f77031e0b5a7fccc6100ce27144b18f469fef1c643244c7b856a0ce463d4ff5856a39b2003c06905ca0ad463089bd1766001c16b4ff39112257a7f8c5450a45019e03482e5056a31847db89bd16a22ecc16b818f00cd3fbe18a8fed84061b8a72dc81306d60dc41b98fb71fd6123e74989c512c6) (q (ReplayFast.packedGroup 6 0xdc442f889d13ae258c1b58fdc91cb2f5c16a45d5856a0b947e885950676175468289d313aa2734469898d11be2c9416a8ed711c9175615a82e51fa220342cf857f0af6172c7658a6083ab315c2ea8ea313ae258c4e988d306d60dc41b981d51146398c0ebc57b142d075675189d712c6203c15a833b13a6234c487892f1e4e3bec7c4806b05b2075c0ea818f1f8a13c47ba8fc69f130dac1b883731d563dca793c5811e4d175675189d712c6274c4698ed706760ad446982d51f12160403580f514c213042ea4f89901e0dac1b883731cc63c9e2bf857b1d2e1d245304ea3867634146f38ea298af0dc41b9833b056a0b947e88f2713a627344eb88d311be23fc4b18b2505aa3b5c407818f00d201745308caf0e923f1c74b8f210aea315a793c2b505ca3f4419d8d051d471fe42bf857b14c21c1c4b5cb971d2d230e5928fdf1f9103b6133833b056a139c0768e2f0b2a16846cb88c312d63c9c7ec89d3139a234c46f82d51d460c424b5c2df1429230e15a82e51fa216547e7443f89ba1432076c00704ce0f1c0768595143620a421f88c3144a167c2d0859507060cec15a896b1a0a274c4e688d311be0c4418788110e961d04018885f118a22547c480d3003603bc105818f05b13e26000803f1146082a4b5c59b1f66167c2d0857f0b0213f402d881106761d2c562896b0ff2274c4eb88d312c6228c7b9496b8e0e2b6a461c59b1f66167c2d0858f07060c144068f01144a230c68289d513ae269c4b18f891f3225ac0758fcb0dde1bfc50c87c30a3e2c6c3f789df1446287c046808b0d4a039c5c5856708b6107a7e5c59b1f663e246514f9985161c1c3bf4f898cf21a1c44187ee92d70dc47ea48c38b9616042bf880d0b3e3f1c74b896b1f3110fe2d0859510520cec15a82e51fa2289421f8fcd13a6273446988df05aa2c9476b8311061e01740c780d3112a230c408874b0e82082a21fc2e5056a3f4419d8f891a0a274c4ea89cd11a6263446f82d5164a3b5c02e818f0b2a10fa7c4c80d056a0b947e8859f0afe172c765cfc71d2e3d9c4b5c28b0e0e23544d3878091cb01740c7843e81db3b2c40787491026001c13380ed078e23941c1896b13ae258c1b8837310be22747c4496b860a34146f3896b0afe3ea63838e969d970f1c0038829144923964148ecb1026203c657874906e20dcc15a82e51fa23ea44698ed7097223942b68fbf9a0a33d42e84f8b8ada3412765c2b505ca3f4419d8a7f0ada2db4682837306e2274c4e689d711a623fc4b182d5164a3b5c02e818f18ad03b600383c704ce3b2c07647779802242a076c81306e20dcc40788290706289465787490e86220c3bb8fb31f16274c4e689d711a6237c4b1837106e60cec7e388bf1f7e16042e9801b056a03d407682d91f930c540c7820a9f7f392c2e98f998afe13f402d88a315b53e2e19d8d051bce3e2a441c7c114411dde1c18f01105228944098caf101e1d243a18777180a234c39e837106e63e6429c87e113e227bc42f8615110619b420080849f333e642c08de71f77275c4b18cde9f330cec15a8fc710ee139c7dd81991f313eee3f78a1f0d4a28823bbc80f0e92204c1b883730676257c4e98de70ff21ddc7d5ce4b0bad3b2e0038267078e20a42a38eca9b5f14ac3528dae9d97203c4098a25195e1d2447288d31f5123961728b25031e3b5c19d82b505aa0dc41b98fd11f8e12e47b38f210afe3b2c4724fa986e20dcc15a82e51fa20cec4e98d051f171fe4432857f0e0e31d2133c26713f10c261708ff484cf001c1e38267061228a2772c5331b5d2c9e269850c86130ad440f881b164e3b94184836b06660b7c147839111f223dc46988e105aa357c76b8311102620445d080ef031e046c2ca874b091f1d047908ac48613290452285690b2a0ad4409880f195e0dcc1b883090e92123c5624b278a8e0ad45128e2f0b4228541b5833305be0a3c40883910e961d0447c88f711a6238476b82d51abe0c44187803f01de063c5934f898982175c77981469e971a947a54f5399ae294a133c2671ea628a27b3c2e518f63b5c56d4eb186d60ccc7584f539ea60f261b583c89ea70f1c003881f060a291479cc5951c613b9653f8cad149d212609d8adc84cf099c5144317807e0c5a133c8491022001c182873d04ce204c5ce858f1f66157c2b084fd09f611ec1e7887100ea01c455780e7006a003c79c8d6684cf0f1c003881f0132099c4098b9d0b1e2dc4521426784ce204c0648d078b1e1582424c00710920f1a451c2b5066e3b92424c305114620344248d9896e335b443885609167128c22f48a3909238c2141c2830abd212640f8a28800f001c51344038e22190a003c0070806281417388a30a8e212452c8fa91f560dcc1b88f949147341c5b8484989ce0b9c2a388b306e6228a201ce59000e100c4248fe7140521262a38f6710262e842d087cf1e4e0cec4de8b791a0a1fe42bf8f528807001c7c4884908062db47e54f898af63f92201cfe91f16100a424c0071f1216547dd88491f913eee27384031e4e139c2018fd69f13139c40984031fce21227b7c4d318b93db63248f3f92de1b9a788c6a30c1a1c8c3224e918ade3a42785c36b06663842779c4c119be03e42eb4007800e2872766c74115151bc625e86f10ef93a6630e87be9d23032c2aa4e838aaa11a42ad4007800e) (ReplayFast.packedGroup 6 0x3e527d1c06b1d2d2f5e5eb901c9f4316a42d38d051fca15d42bb8f9595b640627c9d0131f5939ce19d82b511be0c448098ba102363e8a49dc93b1ce6289a7c7cfc7056a3e8474b401d91220ad400e846d09ea018c79080d302ea0c520ecc77d03b21e0273fc6ff0ef939ce19d82b505ce26dc4de8b791766238468287f91fca0b4c809899d0e0a1bbc0c78e73062239fc08d8fb89ce7267415a833b18ea0f1c45e854b1f2524ee19d82b50b922aa41738b2b1d263edc4de8b791766238468287f9133a11dc43089950e1a228c361c30f0d862042451c9bd16f2341419d87f908ee2ecc173899d11c22cac1b983711d2e169c7ca800284cf099c269880f195e1d0c3a488a3203a018c4e98e73127503361b8837305ce3edc7498feb1f2a15cc066499f83aa28944098f8f133e203c51387491dae0cec4db89bd16f234143fc899d0e0a3a5a80ecd051fca3fba451cfc706760ad445182d9031e06647f78d0513a624bc49284f50782182a7f7c5850b063a5a6bec9cd11fe154a473c8e713b1267e19d82b5060a233c46c88df13b2271c409880f195e34143fc8fe5136e1cf43a48aa50dd61c146be860f1d2e03cc7f740cf819e032c036440989b60b9c35087cd137a26ec5bc8c011a0a143440780fd0aea1034204899e83ab07544fc4f4185c2314a76fc81d0a0617d42f7849f08fe133a247c4d313fd075676f82b5000e40747a0848f1556294c1b5833305be0752247c58f056a0c1440e8a25205214ec29a852f205e123c5218a5513ce0ccc16f900517760812817c801100a361c128835f020a04242b185f10936133a814c81d0b1e0c14814500586d640127adcf5b05a940b61b58b4a891f0ad42d685ab0b4a29141b5833305be401447c88f711a623846af82d51dae0c448098811031e03bc24750298bde20044028109204f09441af4f419e8228a2805c82b1ecf056c2f74f43879a0fea7a0c82b056a172451290270a7614d42978f4118523d0c61d89e714aa066417280691cee0b5c53788d515de347a7a1cf41204e14d429d882b056a16b42d585a51ece0b944f689e5033239dc269880113e23d0c2fd90169ecf172480587411ece235446b8aef134e21344468d1f202627b452d8ac500d231ac3788947185a03e42c44f678e82404c4088f670332347c6af8971060e261c5894f6793da296c5628f6720462694378500ba01640a446b884d205a39dc4f8502d9cee297c617c4d300d230ba7a0c62110563d02813c82b204d40ae3498d1e90df21bc2d750278b1e409a814d00b100a06641988d5ea04f200440285eb09022d6a599c7c1166540963a68810a03b407471750238026134c03482e5056a24bc44488d3124a13cc05282d718f63b5c1f383c101023f02810c3d30946107280fc5ef0bea127c267501d9dbe001c514901d1c59347e0cc8d1ea03b20ac73b4b5396a613ca804c80f195e1d0c54d4edf9dbe27e2803c5b90b6e00e27a2c05b09e53b7e7a29007056a3b7a0eac1d520093d168048a2514523d14513501b860e204280ccac51f8e2e4280bcaef118d3d166188f450e82204450f82e7136e26f44c48b2b060e2c4a7a2cc311e8940561f58a1e9e8b0b9c8058f451655404e1b88b9097131cb45c448078dd6201a808c15b0a6e17ba807c91311ad3e964d1877c92cb078c0ef825905290ce615a83391f49200e401835d12c940362fd86ed0c59402e73b8a92a0130ad40039009200e3b7e717900b201a29441b58edea01b26dc4e3884f1b2e401450a40ed823603b2805d007056a2aa4527836b06661a843e689bd1766238476b8c7705aa0c441878ba11022063c08d803f01de098c018885f158a20f4462889504163bc40695009904a28a272ecbb5092a10da285cc7b00263b5c2d685ab1cba20443a5885f158a22747b3814b097a142c0534e5d901a3a5c25e8e5d0ef9401e17382df14a13b7e76f833303ab23e447b88d311c23b5c6af831103aa0c3a802c3331db9400e4d88a78a00305bc1054edf94a20ccc76f4fff881a3ff632a87b10a193fee3e086a90fdd3fe67f28fe918ea3fd62bf87050fed3fa62c0833f0ff521262608cdf1d56175c2c088489fcf257c6a38eab18e93f9619e8fdf8e0e1fe267ac5d119ea1fda7eec86510d223244568ed31fb30a5411a833d0ff1267e1b88373108a3a5c4cf833d0eb23f5e37e87f89fab0bac0a283949fa31c0c3bf4fcf8c0a06c432b4fcd89f63f2e1e78fc988f60fea7e2c8710a013ed667a85d89f673ed468247778eee10c27d8cabd07f13ebe0648314880b101421f4fa980b614027c4c52d09f93c9e12d81e090c704744314ddd9bba0522329c1750ca53bee46982d4800f001c50e4eef8b06161474b869f1f31230e0cc8faf1efd0f1e43088c506760ad44614267867623644ec880f1a0a1fe43a485830b0a3ea20eacba11022063c08d826301db2b143a08eee800f27e41338007078e03b40ea8b6d0676204c2d0859f142e15ec6828ecb90223a8e15a89cd11be0c3c131831113a6234c018885f158a231444a8fb109b23dd4069818f1f49315e1fc86488bab2f5c68241d583aa365a102c2e518a5075641481d50baa075c50b8595144a0ad419d8d0513a6234c4e688df125e167c1b883731f8e21a44488f9f00c601ac069831518ae08147ba8841124a398e1e084ee98af34141b9806b0b3e))) (q (q (ReplayFast.packedGroup 6 0x289c19d85c911c63a4c7db88a3019a221c00141dd944e18843b9893b078e000e74989bd17660b9c5bc8d05133a0ad419d82d50ff223847db83730b920774298853714aa000c451840883bb3a4c4de8b791a0a0cec3fc847717660b9c4ce82b505aa23847db83730b92279429481dd000610244f348c3944e193c1e382e70c9e230c50b496b82b6031a47ac5a717bd0f1e173833b06e20dcc15a8cc9137a3edc7f58b791766238468287f905aa15cc2c184eb12863ee41e386c50629238e1738b2a910f0cec1b58371056a172417288e30a5223d44da8ed705aa2a5c5358e9300261a844de88a316f2102444349598eb619ba49dc2e506760dc41b98e931f6e26f44e18b791766303c68287f918f611dc00986a11276203c72e833b1d2626f45bc8d050ff211dc7db8e9692772d5456e48f585ca0cec15a88d5119e236442588df13b2271c68287f908ee332454b80130332322434c870b03be078c7ec88c9119622f456d80f320020c52471ca631656296a461ccc9137a2ecc15a833b1eb51dd62648c1e8d8714942548be48cbb1a2c3e6464f83b228a46258d968c170fdc68b450b8e462002284c5a7101d141e2d28a6a887b132c2fa44278e46208440043e189aa155219cc04d00ed099e15487aa8457208440241d9803a27e20eac175061d074e0348c6103a32bdc16a417582d608ac10540ed82da0672030c4d30a1e332c3e7401d83aa001c2e4893b00c2289400e80ed0a7614d429782b5067605d417289e513ce07642d685a51d9505d615a833b02ea07640e889d3139a234c46f8205062220444f3811b0b4a3a8a0e8c33b056a34142138573119e08144f385ad1f2505d60e9833904cd03b607682dd05be0b940e8833b02ea066434986ff0ff2274c4ba8f5c82eb03b416e82df05ca074419d82b507c2274c4e6892f11be0c3c188901310222e8408d87410e863a8c562854b09aa24940ba8e630c150f8607682df05ba0b940e88d051fca160c2c28adb07c216b42d5901887c310f450a41d186760ad48098811174207440cc86930dfe1fe44e989cd12ea234c46f862f05b20c3c18881750bfa046c01f8ac683a3277c0e88a1686730cec15a8b7911c234143fc8fe51f420c4438280f31cf907463a18883085a3d543f740ed83a20cec15a833901da074421388f5119e40141f044279a0a15cc73943e183a234144e8833b0ff21bac2b982b5040a2c9416a818d09d63e4c08d85ad0622238c49285f7102210f45248f550c890ce6016802f0b4e3eb2133c8f72009074619d82b50b922e840e880ed93a6273446988df164a3b5c1878311202620440c780ec83a33e8459b401d944a018419d82b50b9220340e8853b0a6a14bc13382e513ca076480e8fc70d3e274c4ea89cd125e234c4d388df1dde3e6400e8f9f0e0a3e8a133c2b506760dac0e981d917ae0dc41b9833b056a3cb459282d51dae063c0318fef203a2f541f041d98b56125424589e70d3e004c102900f086d074e4f28a550b4a1a7c009888713a6275444488d3121e269c28541d180c22894213826703a5007619d88d3125e20340ec8bb51f8e3bbc00e84d50a0e1a7c6cf8f9903a20ce456d450788da13ba00ec37306e221144ac8869056a0cec469880d1dde3f1c49785af09a62494283846d003a13d479e860900c62102283c33b1dde1a7c7cc8f8e803b007c00e41d3901a0dc419d82b513a2141c4e989d5139a234c4d388df1e5a2c9416a8ed7031e018c284864f03a61c143778e970b4e0f1a327c92f06e20dcc5da83e08a130ad419d88d305aa018c76b8f2d0ae6160c1e38f3d1f85141e2c7833b1a0a1fe480e85730dde16ac6cb882b1ece20ac2f781531436286450f8a230f862ec43078c470f7d109e030842704cf0b944ef858f04cd109e0308a2506760ad44e88a17084e274c4698f5a887b277c4158f96884f0dac50b880d06e2163c19d82b50b9234143fc8fe50e0a1bbc0ee80eb133a03f407c80f311aa233c46b898311be223418a84270b563f1c45f820b02ce05d40b789010a0e142427e84fb0cba028c44189df00e210b4524843387ea003a216c82b1aed109e50c8d6d1636013403b8267a016365a0eece7d0b4e3a5a067c8e30d850186030853b0a6a14bc067881304ce0b940ee89e484cf0ad419d877513a6234c50b820503bb099c4f340cf86760ad44f98a6114e20b94102806909a6408c00988d5119e235c48089d3109630044268813101e1434279837306e20dac3288497084e3f72030c813144a39d4030880f0e920ad419d89d311a625d41b88373158a267c0cc86930dfe230c3174061901e1d243a18caf087a0b941b8837319ae0cec4b586ff13a625d434981990c5e17f43d88f1511a60ad416c89cd11fe237c4ea89a7158a018443b89190c9e033c2398e6080c325d434981990c5e17fc78a88d3056a0b6445a8ac510d23dfc4568061037210cc1458785085a077273ac33b0ff21bfc4cfc43d19ae2f144b5c88305ca0b7473a87ef10563bf221ec37106e60cec15a877513a6273446988df11fe2c9416a8ed7101e32bc0c78749158a22fc105831501de00fc56d8f21107a15d4754843c8eeb0cec3fc86ef0e0a34147f2896b06e20dcc15a899d01e62354467884b11be0c5440787490ef21dd47bb818f02de076a49dc1d5000e24ec4cf4ecb9d9634147f285850b06) (ReplayFast.packedGroup 6 0x394196511d8dea18ba88dc7090fed01f605d807ca23315d43fb4deb97662de41a68deb05b52b0e2bd8ac2989f1bfc6274c5b8dde316a88bc5730fed44562698d3e98cb1a4463251138d0a328a888c58f195d443e0728564a21b13041f5877d199618b2885c57b18a144261e883faa20f0f4486051059b76070a881c3db0c85302e1ed8c0b0fed19d63dc8674a2030314063804d012d43fe01890fd915e06da87dc2ab0f4d433e35390ce922f1a640cc8917136143e637686ca9f932af47e450f7843e1b9a87ac69b153943c6878855f0ac211640718039043a0c9c13e86e2a1e343c410e90f50aba11641948133007143d63708565095a43ce0718038a1e30cb42ae86e69723096c5c850ef8fee1fec382833f18e93e865918c011ffa143428987550f62137426f8fa09ffb2c8c6008ffca1db0d4c06e810c98cb1bb463250e98c1e18548748a1ea1d703842b050e992762882271c4e109c5439e2ad8553023203cc72f50e5900a20041ac8baca1c7135455f50e192ea234c5eb8630a1bf10042068a190a52147a86ec6ab21b706fc3374c9b8e12326a86cca2111063a3a86bc33b06960dd44758c749f333aac2e885d3096a03dc56e4e9f9cc23e643bf86f1096e3a7a86ac6110c26003a869c82305561eba868c8111742045c12e8ac4a19f1aac39d50cd8042265c38650cb956e2be46424f779eee1582864c4bf0af232ea863c1430afa174a862c10b00ed430e1468adc887f0eec21f50c189060fea85fc3fb0a0142f682087caa177207c73b50b988f61172819c243206542de08280e6a16b090411050b38d063042858c5a5101d42be08383b28c9f122c32747fd8f8a19da0cbc3450ff9064658f8197032142b60d98f6b0cad42ae3ab8656a153209473b419183222b4a853c193056e0b5a604cc0909e54296269897780d225da851c6b50fe1428635a8b288bab1754592509f8c2a1d9c80b509d8e160d1c3fc4b538f1617c24bbc69907d625dc5a9509b8682066c16d5099881a136c2c8850ca12f16f4291509589b6169462e50938d0210341f58e5aa12316a4409508f869a019416d508d87620eb43d0882ea10b136c8424b5383322d4c3d98b20a1170f7c2fe8630a11313243d24bb78af62eda732ce650c592ede5db87b518d1421e1b78adca10b1694287508389b6164428750818af6330283fc81f0fd541f62af907b895a1b8208bc115022e204a83cc06920d9367e14783451b3d41de3a0877ea0eb054c2f6507382e205a41694ff78c1e3fda838c48909853f661f58fd918cd41be2b987faa0db13542b984f0a0d7209c5de5069851e419e26087829dab0d0476a506586820b4c831c231072141862bd8d04a0bf15ec62a505d9152067282dc27d06fd41661a283909f8306547e04f2b86863caa5d2cba50725415e35687eea0a7204c5d0886e976f0d14034857b20a516662cc8bb6a0ab1ad417e505385aa234c4e98c549ee301a47b84b5383321a645a950518e822c4a827c75110c941363848f15209711cc3fb5049807e03427efc34b1fbd23a63078648869f0d3c42188e8a08f160c3fb496b8a7625aa822c3bd0889410e2ce8fa699931a4c6645041920226ea81fc271055d37861b98de0a07b0ba40e94bdb8e922f6a81dc46d08de330207ad039072603e407a8cb8a07303fc07d8cb8a06f1d245c0503583263dd2819c31b04412e5e2d58b96a06306fc14f827ea05f164466f5029904a2012811c33b139d407642387f8a033066c1a082d2a02f0874371500f8b1e38c2805c15b076932ce34b819919654016099812d065540062fe85ff10713dc60cc8f7105ad3fbe4d3877e96a70fac59082d70f622d4a7f5c2fb0fd93f763a18d9e9fb31ec42794fc38be21f842f649cb93960b527dcc40d19e53af62698ebd18b93ede0a28c6b1f5b24b42e94fa3883a19da7d0c6591f3f020c7764f978256159a7cac3ed07ca2b4a7c9c90113993e3e0b081231ece15827bbc4a50ac93d9e09381609e7b166c7184f218a5213f268ec19b1a393bbe38e871b00513b7e01280230e7134ee69d865897db2fb421b4411881e10445634ed79b263b2e4028ea990020d5c1ac848300513a8e26a8e889d2703742b24e7593a61fe2739c7bb06520cbc12183669cc70ca4121832e9cc31df45a087cc84bf097c0b782089cbb0a3c34e87829a3f0d1416f8199183d331e6638ccb92e6268a664c5fb202e347a60fc97511a618bc5ebc7b305a526ce27e8871136615925e9c801100a09445e98029090217ac2fa83a3024e05725e9c10902163b7a5e6d0170c592ed62ff8b55856e249253ec61514f92cde1a58b2b8e161fe24bec5ff056e250a49dc6ff0bf219ec3a18811101e048449d897d0caa35945e9897f130211cc4b98b79134a2c7c3fc877d01fe08dc63a8bb510c925f63a1880f12fa1d0c33d85f90dfe26944d1897516f22c7c31687f70ff2204411b83e901fe24ec57bcadb110d267e29484fa92fb1d0c33d85f90dfe1df43bf84bd084a18b457789d510221fdc3fc893b110e03fc1198ada92771d0c33d86ff04ca096c5e6897d0efd238e09480909187185c451c619001d221e24a864f82422b12204c05d05720b521e3c34505c2234c4ba82db05a6019402e87b3056e18bc31887090e160f7c56941dd8c7a18fc24240cd8d2e1f32001c64f03b21dcc00388c303ba)) (q (ReplayFast.packedGroup 6 0x499619d8c3d11ce0c42931c33b1ba54986466916ea4bf05141a28acd22dd49762ee84faa4b710640075259868a0e4a92bc6a70ce549562fa85b7099d494e26785f4a4a309bc3d5524f87b63212926c7670eca00e2925c8a910b9492622d91eca48f106c01c52458ada33da838c43520e210e2921c1ff03fa091c158524180520fdc27d523f804a041c5d5c4cf0bd9029617880130fa62eac052523da182140291dc49d083948e629b84fca46f006429e80c2a3cb16d48f25235830605f40fd52338aca157c09685c4a463134c669504f8dca1b840c4822099df1d4c82743858b3615ec91887fb070a1f3c4e2896319de2e721c2c385173948c62bd859b13a6275c5d389630f9e2e741c585d2a0b315842af80dd08a600a25f3c34511f2274c82c83931596315411a90d101f22f9a917c39117760b4a916c7c30a56147a6f6c3571bd93b464ef82ef142916462b483eb1da21642112c243044948ae6898a6e9fdb3fb41874fd5851e3f525c6c9b10bf22e32914c7490a11489e10d8038a44b395466b522397122022910c75315b9487e3cf85eea43b0d4c1a88028a437202490cc359242f0d5c0145215900a20041ac8b88a42720848724ead8cde3ab4339521190222e84626512184764482831c23720c5483e1098326a41b1d74905c75f007148269048a070d162a42904c67d0d2e2822820c4d320821f3a903c67d03362c7c11d82d2a40b17e433e862ca4071c4c372520185c62ae288ec5fb223947fe12681aaa3fb0b8420451fb907a2b6c15b8ed4a3f3120c280487790ee22628fbc7cb138a258c4de8b790b36134c2bd8ca71bce174c62c8f471026045c1348e4aa3eb15ec6ad4b53959e1b8a3c4c78916a547ce02680909be704cc6f94bcb97963f82775c3ef1dd6175a25ac40b096a10da8f8c7bb0f7a19cc70c91ef84f6070a8f6c6e70dc209dc1104fd1851a3f428f5c6e10dca18748f4c2750441415e3e09056a1470bdc41490a2a3cf003422b8222a3cb114c01480d70ac1478e3e086ad0cdd478615e800ea35704a48d547998bde1e642f651df8bf2319a8ecc13323b14776351866ea3b71a541f58430929b17ec64486f51ab61d4c3178c9b01fe08dc4218adb129a2b142d085a90b0d47660958560a3af085c37151d5905a43ea824c6010d9515662ac8553023641228e9c07300b1023e047800ea3a31bac25887a499eb1eb43d384b10dd633d26f8c49b1be1473e2698d508113022400751cd82a600e28e5c4cf0bd5472611f82aca38f178c0ac8def0f554716297851ea36b0fac8da51c3849a0c9a28ac5ad1026047428a51c1881a46fe3a68d64a37b23fc409880f0aa609a42498c4ca377116422d841ca3730fac8dbc40d236b19fc6b245918b2217428d9c4d323633e4c3fb51af946a06644fd4c3f987e27e28d6c2df13f146ae02980e69a571a441f58d2aa35328b403489e09aab17e46aa4dd19ba229642b98a76a34f243c21851a589ae064c56a4fad828a3eb4634516b82160d9a3bbc4d30cf610341f584c10eee3172885c27b0071435e1a290d698a319fc628401d839600727b8c67f2215393e1728f709c4b0e0c79e4d1d8d8238923b5c6f91a3919d63dc8e4e8ce319d433847698ed200dc3b550d7869a435a001c1cb000531462fc8c50a21b1a44886514d8d2245aa7b8c6991ee12146344885099670b9c65949db87a2276a87cc5fb21f13b5616f8ed48c171c943054e33895a38ca7c6c6811f193ee63428fb898cb17ec63250dd8ec6437271cc6191c7143de30e90f68ca708bc3294e9584e63a52883c4a3229918e631c9106a067061c81950b582f642d2471c05311c5468e2bd8b7d96fa1f4a8d0c1a70c91467e7d482d69297252c562519d8b3610342188ffd1215466e15e87be98ff04f463f5199903e20028cbcfe91d2d46563fd85d30476045c7cc51938b2a15b42e8519196a233028c7c2d305b60ae40365149972245228c6c6fd0df62b728c5c41d0ce546263f380bea30f002403b51858016039a640c69f1901460e56d864e9a9315ec6a451818676272a8bfc58f17312aee20e8abaa2fb35b40268b1aa2f7060c0e15179801a070a8bbc6a50f821fba8bac8291d5d442e2fc910aa2e7087c3715171868a347c73a4dd796a225cc6eb516f87260e5c12d82929baf375c277516d9282154a8b5c3eb0af6313a5f4c68f0bf62fa28b4c75722cf2044132915296570cf459551659aee01da8b1c00b00ed22d634c801305d6051414784c10bae257c4b088b5121e269c0f18f1d0c5632828b0c5391ff544f62cd84d30af644f4286515f97660b6a8aec23504760e5a8adc47708e217628acc2330525455e2d0915586de204a8a9c5f90cad2ede1708bb6a2a31c0c63a514f840207fc0bc81aaa29b0f4c20f514b8e2620028a4c74b0f05451e2c78cd6a28b03e41c949db87ea276a6d0c40d1b41450e00480e6a283204c89fc11d0a1d44f66988938a277134c6935139869244de2c287fa80cf160c03350c3850e430a89ac5530fee10ec37586e0a2671a943f55131881a3e84485512f86d22cba896c06905b544ae6008b3497930db45e44bff8d3e004c1758bfea2533154893cbd520d9449619a87f88917122c24c877ca247116c2af4be98dda32da0e9c2e903a601a45f443d587aa107a890c23507212fee3e58af90c6121464288bfaa23f) (ReplayFast.packedGroup 6 0x394c8068a5b14c629846428a5ea01b394c95492e522762a948068aa8a70f1f1428f5385842e1b9a9c1c4af00714a9e4e189a7254d4e0635883faa6ff29bc2cd8a88a6fb16ec01c537b8f8a4de657287be9e933d245355377a5b226f45bc8a291022204c5d087f70ff60d3451190252442168454352218df648829bac8e30a414dce15e81a8a6e3288c3778a248e7f1cfc6cf536f800e284a9b6ca33194e28ba9b5c81f18614da609987c50b762f0c01c827d0ced4d9e53284d314e9498e9318a5ea6cb4bdc0ec9364a5e31d045305263a04a29726cec03525e136165528aad151a2a7c55492631b3a36129b2ca2d255e349a9b1c18b001d4d860ec8a2ca6bf0164007535d9566385c528535b946a22dc524525184fa49429acc82904cd4d5e60c8e22a6a7207c6e352e594b644ec54b4e5392f22bbc42689c30f96298c6608a7286470da41918e5325ca4d4c1fa8b6b26ab2bc40075353a2fe4d3e9a0855ea5cb45fc9a84e539ca64764972863722fe4bec8f5ce0900713f269a0934f07f1394e72992e523b24d448f5800b007212b47e451eb86464b948ec8fcb0aca039c0128023221247b27e4cfc923d60fea9a8cfcb0abd394e972827d1f92394a8f5c02723d54d3e01391ec9ca709f472991eaa5cb0c8c972836916d64d36578932d0abd4d2e01c84a5221d4d26979927aa4c728f45528aad24c62aa299aca0b153629bc99a89f0819f409451b82b50676033c61e53478ff615ec52f8dd314c14d160ec8a12a4cb0ad493253438a4e147c29988e2a5cb3e5c1c0803725c94cfe33c86a30d4e4d042b180c926724cfc40887cb137a23845f98a390e8228ea9a0c47b079e0fe299fca3d154a2aa415a86ef24c94cf68d58562a677094c014533983b228fa99bc1d9145d4cd62068e5aa667290c5258fb9149d3e5e01a8d671f2d4cc615a833306214cbe526902514954cb61e7800ea6572a4c5038a8519022a525d7cbaf1e394ca64ba89810c5a4b7a8e0ca73153e1bd48e05327881a3592992c5db0bba1eaa77acef514694c8e1e6841ca6432a9c98fc74d15414c7651c8a35147a432c51d531b88fe1332558cab1144d4c663ea87bea62f35245195315856a4c4e2069230a623208c3d5530fa16e2022986c105235533262698cc8a5e7013c9794c5b94c62ab453984d318b5384e70987f89393158c1fe83ff00162722982c47f07fd0c8e19191d900724c1419192e59ace4b92985c51708394c260ac8028a60f14d42e253019c264c0454c53058c3a4bea981c21903154c0655386ed15554bfe76887cca5fb204c40892cb0e864b3297dc27d04ea1b8a97cd2d925ef283c00e8a3ca5eb20b43d54f9782663e5a979c10301cd0c8e01a832325e300dc1c04bf3856a2fca604cc090f954bbe3008656a5db134c50c52eb94c2134c53852e994be180452e52e794c22e3c4f952bb96b62022957ca2f09a628b2804d2af14b50c8e01b82bd20123ddc19192bb0c2618fc35886a325814b968bf855ea5c725d44c092df25c335ac96d52df952629ac54892dd881a2d3296dc6311a3a066450552bba2fe4aea96cce590f994b5e5529025153d4b56549874d15214b4e55987d2a5a31f2c54f52ad954a344c54f438595422a1c54f8a5d14da0e148fb5009857a00dc9568f7706464b2480486130c7e4b1e35992c0a0130af495692c91eee0c6440483db2576163c2dd84a50b6643dc33c9009237f4b1c5555009a012384c54e8aa3152a29c496291bea577003495d855ea59f29d42cd8a8ea5634ac453552cd950e166c53652cb94e2166c54552c98c322c2a963ca75151e2fbc55052c5881a2a72961ca931a262a426b5cd6b1526180454852c1838e062a95ecaa71a262a82956c2bd006a4ab4309863f257a3ddc1fb8323063203743df818b0052199c9488253054a1af295ed17f2579316e62d8aa8a57f2aac53a8aa719562a3a62dcaa514c6316c54652bd801a157c22583f8a55b003495692bb88960fea95cca730b362a32956cf770632202419182bd06d20f6c87b855f0b7616cc95652b38cce062a956c6790d6e1afc30c81bd0316063495692b925662ab295cd2ad2572384c9548635152632ac54252b995de270c3e58e0b15494ade404880106aa20da95ac93b150d4ace5538be915314ac62cd8a84a55f15ec54252ad95462a5455492ab8bf62fea954ca7314d629c46428a6e98b715ec62d52a7944a288c5108d8514394a9656587f7148215ec52352a386b200a2950c47f07f14a7e3e28524a53b1dfc3be87f90fee12f407f82331cf94a6e2378e7ca5332dfc2af529781ba042c19652958b7a00e2949c02908a638d2094c12f02520cba948c27906fd4a3e0948053012d4a36376928b8bf62f32944caa10ae629ea218c40d09a610c44898926a50f00940138364a50b031c70a8018a4e719f49399152a5070afc19752818c1a149429184a907a91d3e0d9874f0cad10f6416843ca4ff1bfc65b527d964246967c884f7234a13ba93dcf771ace159293cc50100b62d8416a52779eee15946b38500855b1eac3d2826b047e1ac415652758f7238d46f78fc8a4e72d143e842bb8576240292bc60d037a495a938c60d0cda19dc35381c2a4df1834353926d83422c5a935c855002949a604585269d1b1834353866e8197032c7464edd85da3b72933c08b00b1331e81586ed198d))))) (q (q (q (ReplayFast.packedGroup 6 0x4a9e51492a70f9551262d8855ea5f34be499c80072882510c4e189fb14661bbc4d38c80a88f3f249a753659ba6289294ec6ef0efd3a7e74f944727a219e42e484e70a8e4a7299fc46f1e393a7ea238a271f9219e41ed86bd1cb21f344e189a726c24ce49b294412886076499f86ef0b0a1d0440789fb02423a7aa23c6a726d951169c4880ea887076451d544183b228e2a1fc053001d50f648989aaa877001c51954398e9a50de50e942fa76e203aa14cd971425508651c8a33146e507e6ae8a2ea83b163ca0bc80f28272884a02c74d14454fce51f8a330af628b29f2ca3706d6292a905c16324154f4671693bd943a4ede2cd8a18a53b4be499c89bd13862de44d381d9147228ec3a086ef25394db69ff8a26a41700d46b382829f93163c71646dd9c624b2c9d487411c7d058e66c863f0c6e0c8c0b186b10dba0fdc83e93d11f92482c37193bb26da15849b7882d27793f269e88cd90c6e1b7483e81630c7e4edc98d8fc8a7a3336436e83f702c61ac4418936e9f93482c4198fc8a77b4ef413382430552178c1d953bd84424ed4151932509f94ede83e920b0dc64eec9b68561276e13f49f28038a76f17742ed8fc8a6db4fe49de8e3c9f930ab43714e3fa76e32c49b648318b6a15849d781230f1a1e3c2f846dd99b2058c31b93411f921b84373875d0506489a0f9c7670071058e66c81630d4e4d120b1d3f319b218fc31b83230cf21af49f383f720fa058c36e8831105e07cc71f87bf27a2509c2b053d18202351271fc7c727a2158428c84fd020e00a471f82a505ea0eba9e8d2f31f1236b20f9d08d03e60eca418d07d02c61b7441885610b621f1c3df94390b621f1c3df858f20fa5072418c5c909ce151c9798f210f8e1efc6a280eb144e1f2c4de8b791452507c19d8a128dbb41f4019940f28264f443b7882f0f8e158437187bf024e061c11082a50765058ea0b8831083e50842e286dd0f7650140288055007250a46108162a80b0b0401c818703064eec1388253280a00a4296940b80ea13f236ec7bf2816146401c84fd27c601cc9f280290dba09c41295421883e505c418856125e613f4a17852d11c6149c3dd940b0072036ca10542fa85e38c2418d40d099e20c42d887c70f7e50dca1cc051007213f42ef9428a86f0b0401c818703064eec1388253280a00a49e3c075247120c641893c70a6e17aaa0bc03527a2505a83ec45920f950d610894338536094aa18d227281141ee22c907aa85f4b3496592fd0e864edc1b5942d9466166c5174f599eb2293aa14d3e30aba0434a10c02904220a6412953c7906215842f88101278d4fce66c86370cf25084353936f1bf64fcc27392f926724bdc4de8e5916f250a2a15c24906c950a619887fb1ade17242a3941f284703f40e853f3a6820a0c9f9542199b218dc33c93e707ee5084a1194278b1e4f7aa12cc1b0dc5508e198855f0ac211649e8810500720d9412a822704861b8c39e8a270f9626f45bc8a29101e1fe43fd84771022048450e85810b3e2b72a10c4e70b925034a07841f28361f1c3df94190ac2163c51383310a8e1f2c4de8b79101e1cf43718243005203ac514941f8ff21fec23b8e7d0e0e2892a0ec2c118364eeaa0dc5b10a524c329f3d34107f23f2437086e727c6009400493e7006a1dbaa0cc1051a89505e8078560a82b366451e530d8ac24c342905413806a4f44a08c5bd0ac1503ea0685b527a21582a06c4590b66157aa05d409244e003aa04c6e322164d8aa03c30f0232034aa02c017060207da11ac783046a1df2105c315062209841055403881a196aa00c34514554ffe5128a211446214450c4b87820a2e1a9fec2ff01794fee62e8a20a15f042c85753f981b6003a9fbc06918114fd6534857b14a94fce9a093f1a7c600e29f7c3af07660bd46d653eb981203f46934e39807238e400741d183a21f3266cccd90d6e4f2c9f553a5a74a177440053ed94b6432c52f53eba6a2163c66c8e2ca7d315ec54353e781ce489c2568562a743296c9d08a64a7cb4f8c22993bb0dc608449da53e38dc209dc37353e185d2277a9efc80f27bb28849edc74314494f6655887cca7af1b9401b8220a7ab06ec0c553d394ea29945c789f6a7a300cc3b793aea79f038400753cd8dfe30f29e5cdfb0c2a3f2c9a886e10aca1d9c0968038a79308dc73e53c7906217c4091815ca78b287c9e1c93b14494e86530893b14b94ad654292b515154e7e2538d6699b34e7c66c8fcb050533669d0867919b24e0423d8565019248343728203144e35bc3e589bd11c228a450993c186760c529dfc04d001d4ef61088038a777187491386e2a773187410a86e6a75f035c07093af0051336666c93a0a76f290c6538a46a76b00a49d9c073001d4ec62af93a30ac933667e586bb0eb633629d7cf37001d4eb651b92cd2757335c52553a994de2a249c78b9ca74f06644fc53a5a4f613f49d1c12d25e54e869cd939fa6a2163c6258e30a73b306c13f5399a732287a9cdc3db0cf2289c3e589bd12e6287c5149399944639147115397946a0dac5244e25951e294c7128a74a72b28fc1b58a52a7271d346585391947a29441b592d6a71f28e41b58a4ca71b297c8d18a88a6b74d6c3fd8d5b1b014e2e4089389a7121d0c3a08a9aa7132a743a68aa2a5cf16cc25752e5a6fa48b289dc6af07f540369738a709ca7) (q (ReplayFast.packedGroup 6 0x3c1c2b280dd0506163c333949502ce0c8c1ed867906620c7c1b382ab0c7e4be42dd803903764e7297cd2f9168a1f2c981c9bd138626ec5d38b79130630043fc92df0dea1c2c54d8a6f1512363c2028c5d1fce011441c52d1838e199c35d51f7838e4d428d1c667038e1ada806d28f156202fc51387cd137a2d4480693ed03a627c486589ec8c7f2a945568ca5152d071e333816307b619e431b863f292a002415e937d0d6200648d18c4b24262024198835706b238f4a4c8f67268201ec2b28283063e062c0d781c70b1e0af42e282ff274a031c95692d9137a270c5a88983144231e452f81d313e1468e33386370c7e52549be86b102c60af43df83230cf247dc78385650506468c109832706a21f1c15e94490b764c6c4199484a347037478383db1c7a163c15e92d1260636ec8d192aca5a3163c96851a38662163c3e38e592892468c40751f7857a157ca4c8d67038e47da9bec1630c6e525415e87bf0cce0c8c9be92b710120d5ca4c85b10f8d4df631b82bd0f7e18fc1ed86790d7a525ca4c858f1e0e159414180dd00520fdc9be930325a316ec2d992d0a6fb06ec9be87c6a933157c2b0847b01ba00a2a4bc2bd0cf2084c8fb8327035e0d445138ab10f9a270c4c1938914424bbc511549582c651e69a694759e0e4f4e887800ea797038c19752b386ae2022333c66725664f2a9c6c2bf0f7d4ace333861502c60c8c95982bd28f239329b1c5b500714ace3338163213e18546fd83232566163c673847b0aba4d8c3dd8329065e090c014810b007204c49af536395c62fda959d35502c5199e0b1866726c61aac7e583fb24f6443c01381ad001e0af430c938d10121efc18f92b2a71b199c9b186790d560f6c5118a270f9626f44b98a1f2556388c37a9490a6c7199c7e49350a46f12a4256867698b70af430c9303038200e2333c1630c6e18fc62d927b07ee039406e802923c21efc333800f23ef084c0c54c5b8d4e058c31b86a30c7e0f6c1fc9341004a118c88785650506157c03d91e10f7e199c62d8809063e4d8a62dd1e10f7e1f1404b86670b1e19e42a39475090e003c2d9818b18b6080c3e593d3137a48dc5a882ff271a32bc1c18aab14c229c48fb8a8aa92740ac4fc549183322842596c82d1659523e5118cf114314f4e3e589bd13862d445bc8989134e4f4ca478a5f14de2e3c4f8548fa01a1d046e98d0f0dde03fc3bf86cd0d9e08cc3038858a8c7518c530548d93121b32a45c3451ba534fe3a68d3ea66b087c1975131953627c450591312669522618f8c1b0dc94e969d2855e968b2ab45508a75154e1f2c3008b44838f00dc0e354878af6297a652cca51a39521601c93031c7609b43d5548381c616d42b15481a71251fe6538a1ca8fb443ca39547b8e822892a3cc66117ed51d63df8667001e4c0e9818038a8e743dc0074ceb8dc24f8c3b7416382c651d467586ad26dd51ae0039441288628d44fd8a2b0e82331aa0fcc81152533aea3a816319d61ad49b753d7a83e28e22e0c0370b8133aea3a816328e651ac7e583fb004a009ca3b852b0fb6157c2b282831c3e389c2e2800927ae33aaa3bd3b109f951d60b194730a6a13f4a358fcb276151cea3583fca8e3284c9c48d98a8df4ec493d8d6728db00d49794cfba7c641f467d546ba8d6058a99ed33d0a4551ae35986af268951a65488a091362292aa33c9a30efd51969f48a5ca7eb4fd453a5463955615ec54553e9a7d22a826a2c56505063512a2dc58f2889482e8218f98969329a45438a89140a18045a44d818ff60cec62a8a2a99b30ceca004c958ff61fdc6c086ef147622dc527416399b2516c0b149538e824f9a0b1d20b19b2058c4048953147a2a9454f874d192a0fdc5ad93919962294264acaa5268232546259390992b2aa4888855e92a7482c66c8163100220244a98c9507ee2d6c41b94618d624dbaa2fc59b18b94a669c49298a74b14643df4953a416058c40086790a8e1724410882528be4e942af8d6727121f2c4e189831022203c9c7895327c9517e9a0944927fd482e9058cd928b71a9c3519344a8371cf46cc540f8e7a4f9e6cc8a12a41733640b188090c6e19e490586b127ce0fdc5ad940f147a2a7c554902d14a1503e400880916b620dca07907d083e506c0e5945b28bb28dc51d8a2b145e00e43a19201081a09544e189bb1ffa260c2d585ad21fb2fe432d80310c0a43f2a2dc80110122d6c41b940f20fa107ca0d94598f8e1efca0c85610b1e38ba9a4ccd71eb2203a905c8010d7a20849b750df99ae29426c2ceed0cb1058e66c867902c6482c6c286a30d62516486f934926dd437e86f8a212872288a86fca270f8e288451187cb1386260c5a6874d101e163c86f545999b236143518163192b4d0464a9416a8af344c5115455969a288a9c9ca8714664e4c5234b4985ce10345a454538f460ed25a2c74d168a2fe24a9c487169a31e4812812104ca217c4a9840d0b5d513607c8396a5a3513496887cb154a51465318a73289f1d343009114a89b26f45a8880f271a1d345508a6d14ba4204543538d954e29bc544908114bd468e9c6874d154229748d18a86a71b4e345535447947a283c00192d6a5f3306c97a52a78b1e3a7e4078813271e1d349f24d85a416058c66c86791d3e511c9a492f90d4e4a9c6c24b3b8f962cec78e5349a6923c82a25c5c926dd) (ReplayFast.packedGroup 6 0x269c571932aa8eb00e40718566a8a34e1c2988d42a8670d1452854318f86149aa12c7db0faa17ba9fec01927f9507e2608a58a81328749f8c59b1c5947163e191c4a7db116c00753d398aa2932973c4c925cd4e9641682a9243a0ecc1d7815b06054e6e2109382a70317e45fc537d85524874129535d81ca003a99ac6a507fd4cce35783fea653281ca0f8a84a63f4874195531b93fe297c52d8cc714813af65198a2d1d7a28da898c3b30fc60eb23fed131152106b613b82730ff9058e0b183cf035a157a98cc535243d42de40488010aca0a0c98c831d216d283e9808a0f15554c3e6b59328a52b16ec94a52db895a1db2953c5b326c545965328a1115322a3c72789f6a14b4ccc5264e2783ae2872507caa714ca2a645078a8e9aa7521c54441ad82c60f3c1e88167035a3f22652c27104da3e1a571ce231e2a282a3eec32704d60eba191ca0b14de297c85289f083770a8c1d941ad835a0c8c0b1800b079e0f440b381bb0fba1aa495347dd8d5e20a43ee83ff004a389c2b247dda8ee1f9c2b28b871c4d06ee0d681bb0ccf206c40041bb835a1abc0dd8163079e0f440b38ae30d521ad42c783db142e19e450f8d6b1452288496d866715de15ec4ea8d5b144506ee0b181ad079e0a0c2b280dd07a2059c57183db07e200a43ee852b0fc217140dd82a919491f760b183cf0aca03741f883d1035a059c005832307b613f43ee8ca58d521abc2c78679143e203c5118d5319491f760148829243a0aa48b287dd075d2b8e0b185b50b6600e40d683cf07a24f8c57153078f760c9a8c1cb910466460a89dc5272276147a963ca3d2572437a0d6c1ad02c60f3c2af521fa43e17b289dc531012106b60b183cf001606b489d856505064c3a806caa528a22a7a0fac2a3007106b689d81ad03ea4ada7b3c6ed141f17ec3a0910c83eb44ec191816307a20f3c0b3856501ba4b1c0d6880906aa0c7c18e833107b6485c005807b050616cc2d880390cf21adc35f81bf10021efc2ee85e50cc209fc0fa900c835b058c1e7856501ba44ec963921707a2059c14183db0cf206b43558809063a484c50780371bc61712507c0dd06aa3d9c1988019001601ec01c85bb0a7a4a3c51180bf26ba4c1c54b8a63141e29cc85289f4a60f1f2c4de8b51143e4aac981819903a62772981c19913fd485e40483f1242d4be640792e38e9a2882963c3f3242e202289dc163079e0f440b3858f227638b2907d373064d482e41793eea3470d441079432a277058c1e783d102ce5074351939aa0fb00e40e2827e9aa71d34550834514953296652931e8c6f297c54d8f6f14dd06ee24f84ad0f5506b62c78163079e0f44a0b8167850641f49f8416382ce058c0dd8d53035a157c2b0934d29322bec6b3831f2592093401b93510c6e4b1a0d6cd530376059c0b1858f1e0e443c2b2831d035a200440d800f25925112898ca6b152a2fbc54241ad82c6059c6a981bb1e0e159418e94752592163ca2281bb02c6059c6a9833128ea3c1c2b2831f063a0374141910f0b1e0f6c33c86af0d6a1aa489d83fd004e11fc1b381ad1052468c01b85bb25821ee46bb8a2925c6274c3fc880f25aa1bd48988a6ea34720a4a4287b91aee01dc27e8d6d260d354e0dd816702c60c8c6a9934d29320af49074d539e0e0a0c2c78ae328ea0af46dd83270432062401c84a9095a3e1ca224ae38b1e1aa4a0b4ad79a26282a333cd13151106ee0b181bb0cce2bc42af856120b22bec071824d08b2003c30e94308ccf06ec0b183232636199c1ac835725f200a2333c1bb0646058c98d93d31f960c8c0b1931b02ce18dc4a5934115c611ec2ae8bf7243a1f6c739810b09f906ee0b183231b624d5419181631b62199c0dd46df9aa61b9a333c6670646058c6d881670c6e1a949058cfa8ccf0c8c0b18db102ce1abc0b181bb9f964f4a0b3c16702c60c8c0dd931b0cce1b7c56b46678646058c0b381bb2636199c36fc6df27a5199e0b3907d0cce468c191816303764c6c96851a382c6059c0dd858f2606468c9c0847b2912159298dd0f70aba18fa36fc7bd0aba1b7a981c16702c60c8c6d891a327024be623d93d29b630af46d851a38cce468c35d41c79296157431f8ae3065e085c10e80290216003c0e3934aa5a333ac905c55d15c60ca28d1c6370376059c0b183232346163c673855d23ef2b9419451a38c6e06ec0b3816306462b5e4a5847b0aba18fc4a5855d0b1e468c1978ad7042e04c400780292383042c02c51a38636509256bc94b0aba0cbc10e934b001d252e2b2831f0dcd18fe15e9334838f04c402c41bb82ce058c191855f0ac2416422c821703762b9419341bb842e038c5788afb049a2b5ca044167a3461dcc3339495038e058c19183db0cf247dc2c78f070aca0a0c0b387f325a2072c9c084631012312c7548331063e484c3c687a1037600e424385bb255a35ac3e589bd1386271c4b989831026213c96f8bfb0c5a08e440782690c7e1d34526870f06de252a31fca8714960b8c1b7886515ba23240a1916e837706ec13f416782c647dc78382830b1e199ca4a82bd02ce071c19183db0cf218fc1938219007216ec2d98813168a47043e5920b2605470655291c1152d482e6b587cb137a270c4e289731306258c96f880f0c5a3474134870b0fea29bc9058a888c7f468c968938108fe009c0e3816323ee))) (q (q (ReplayFast.packedGroup 6 0x3f5a0eec0a502c619240e393890f4206840d28801256e20241ac802903ba003c5bf8af083bb3b4c22785e103b91e860e386bc8633163c68941c7838e507478f41c7944e1ac40b180a50c9225bc0e381a302f22004404879f0f1a1e841ac8029090a112c6c2836906322dac2b0501790264b34812937e9b0b0af4197827f21e5071e35881630c9225bc0d3824d11d250740e348e9857e447a0e3c163014a19249098c4b0d6219e40d3824d100a1e7c3c6800f25a6270c4c181c711d20da4a09881091d3069c123896f183a038c83e41c788aa12bc200841528aa2a6c96692f8814b361430780a511d245fc83d8ceb08b61574229863f038e4b42474c163014a3614474860f15e2405c0d19058a02f058c007900d88b60f6437084ab19d536160528d851faf516c78fcaf121a93616052945b1b093b4e2b0855f01ba113c0144d859da63c7c6c281a115e23e9e2b080dd0052003c227855e9e3f3b4c0b181a50c913bae21d855e9da7029435e4d8582c6192260ec96f2912069a052cd85014a1ac40b1860f137230743714d85814a183c1c281bb0c6f00e42e7c0e30ac10e163af901683af470c0d341bb88b21d7437040b186ee06ea052c0a50162163c35892ad02c619e42c78385168a1f2c2e789bd14122a6c5368b79101e204c134836903ae2a1c42d810f06de13ec28085c51496150c05d849f094a02dc242921d2119075e2c787cb101e1cf440982e7138a223427385470b9216cc2da84fb0a0200e429b932500b627bc1518013185a3f8c0eb45cf8f96270c4dd89831802203c4098bdf0e9a29bc5058405081a363c6c28c5c870b40343e589bd13762d445bc8c01070a203c40986371542297453682690ea2134c7998067023a173c2c28add165b0d2c7eb45cf99721fec035834b15b90e16600880f0e9a18da052c0b10b1e1ac40b186790b6216ec2de92ad070a173c5508a0915362a1c01c82e704aa1f4440789bd16f2216c409811d09f61404296805b014a27ba2e7c3850c42139c3e589bd138627145d38b79181e22344b1880f10262f7c134874d154e282c5448d471d5613ec280852d00b627c40528013185a04747758ac50b9e2b6c435c34b0ff50e1695687cb137a27145bc8963101e204c13483850e9a2a8452e8a8710b64fa47d343859026203c1348aa714be2a242bd9195192502c61c280b10d62058c4358b2d25ae2a7a596c679168a1f2c4de89bb16f230045968a0915364b345368a8705ce204c40783690ea6216c08e836f0a1e292c3da84fb0a0249e42a180bb066202dc8464b2d8f9626ec60089c31306157c21d8b2d14de282c5448b9d0b3610347cd8d8f18ba10146c2c11d0f62137c6c24b2d8f9626f44c486010e9a1b2c37e8b2c96931d5c4324b2d8f96270c4c189bd16f21d345a68c79204a1bec5a4880f04ca379c57b486b8162058c2d5c56107133b847e243858162058c2b084fb0a0214dc43841d780260bc454d87cb1386303c42589bd16f2292c09f81d7070a33bc4a4858708e64cfa1c2c811101e0db41c685ab10d222b476941d78ff61fdc11d838910222e8491041b18eae1952058c6b10cf22cb40588385274a1f2c4dd8c01036229bc544859b0c6d06c63e589c3130626f45a8874d169a31e45a4918d101e12549fa8a0114aa16847c884071dd902ce0c782b7036221aa058ca271e3e2cb4578855f0ac2441c05890d503ad02c63dd832115f6147c2938545016202cc84641d78cf22cb43e589c313061ac40b18f1f0ac2038c06e855f15e226f44c48b790f7e28a421d8505060a151c9bb864912de526c01481a7089605e401c837705460c9c13f83310e7a1fe4408880f0242519450e81d7290d526e4b7824d03460c9c1bb9499801e521622a8038a89f270c4c19454a6ef1ee43dd864925b225bc4de8b7914521fec3fb833104760c9c1b49376a74b298c5528a732572513a96bcaa52572344a8c6cca716913c7e35886790abe10ec1828a2725a652644de89c3144226244c19417101a04845118601169a31e436986cb081609940b7822f12ab3c7c10441d783ae255289dc3d9001d2cb6358913b231a2cb4265856101ba4e94014518da2761ac40b1867925ae51248838561231a238c293518d8f721eec324918d144d4b5e298815b243d46362b080e301ba51244168a29231a0da41bb88110e7a00e4264844b04cf099c014518da5b2270c4c189bd13122de44b7856101c6512421d85050b920c142a383270662093490e87f9034e11e422581790be200e41d3827f0e7a204440781211442288c4aac60118f22d3436986fd092a097c2d78955118944ee358913b2319498e8128a22a31b19e49318a9f14c62ab45528a5125ae29cc1b7836d290a274c7cd9139231a2b2a931c67924c5523e8958adca4c74b4c5598ba724c6270c4c1941714422034a47549995661f345d39263a65e498c8128be71541498e5f38aa6a277158407180dd2892441c57886b102c619e489d87b90f7619244b79497064e0da4514926325ae2ac43e689bd138e2de4427932f22422b2a931d2d715621f344de89c716f2213c4089263265e2e8489c925914462b2c08b9220a92f09341b353a5905a4e941b4837706f2204439e8267292b132401c5485974e5214969840d153d52164c08ba725a65212a44c24d0655521654f8b4d15494cae4e989d512ea) (ReplayFast.packedGroup 6 0x13a69f5886086c3003430d924883d300e43af93ba81cf52a4360858f014a1dcc33c822701ce2a6451a81e9150a1f2c4de8b791fd2341461e857f219907a651a82270d821dcc33c84e914b61f2c4de8b791a0a30f489b85832199067e30d845b07b232fc71a40e78b1e52a40f4816328fa1584073804f0a01039e2b09123054e008c013816301ce003c9d7812b0246067c3c68361076a0bd4418d0c50a0113a60138561224620c497990be83d352a42c781e9145219e4a3e87cb137626f45bc9123004613a400785610abe46ac0709107241a47ac10886e30bee1ee46b789010a4e3cde9768a1689d30a9c0cf83311c4e1fea0f4d4a928fa19e4274884703d113a611386c103961dcc33c8aa114ca28fc2fc8cbd0f9626f44dd897323be264c23b82b503261c3c480837b9e0a263a0f4d4a928fa19e43e585c9054e008c113858f0cf2151c4de89bb12e62384a538f370ac2157ca0680c92356038401c9107241a084437185f70f72149c0f48d6f12024abc1bd8331062228849b68a1686f750d40c6863109d2285a0f4c36104a607a41bd4f378b1e448c15394bb105a003c30e8f3703761e3c3af91cd0be152ee1b094b9833e003aa53d123054e008c3fd8331033e003c2b0855f281a46ac07091070072483410886e31ade17dc3dc89010a4e3414957419f833e0854129437b86f609fa4c9caa114ca17e41f58cbd0f96349c0c989bd1386136426b88411e0a2d446eb8c0f1326214c27b870f00d2529aa5bc015087152d617a815b076d52a62c794a929671c5c82c51df9542477c53254b1821217c2a54c58f295a2bc42b0855f001e038c22c94a8a95f0da419751e191d24782a56c61b08b606ec1c29474a95703742b354a98c3a0e1401c54a7802a11c421c54a5843e003aa51cc4b14a12e2e07282bf15e22e2c19785bd043a00e2726c61d057a3932a50d0f71b62114c90e549f93a62f9c89cc36d227152764698be6a9133e343859488a9371c249b294899582324aa43cf8d15824272a3ec0a50d75518690c871310114a8e0038a349db7208c76d4deda82a37b4951545d80d20522a2dcdef04cd51663af82a306ee471c1d9541586520c9c06e94149ed73dac408825b04ca076aa09c71502c6504a4d4c61b135151562cf85a1158a2b6c2c083490ff5511e0d9875722a550ce23b862ca82b085c01454138e2a4e928a2c9c7109e26f45bc8349228a1fea825cb7912e61c248259204a6db17e44de897326ca270c4c1916916f22d4440681210caa12549b6886ea7ff1c4c82c821706ae2b64474800f0c3a0af46d881bb070a0cb40958038a7b320848a553a588a612129c8c4750fed44de1a69136a23715fc88d537f822e175a9bbc67907b633940b15139a272421a9b6c5ad158a2b6c81cc58520721fea9b2c3ed0e1218b29a5cf0d0286176299fc9bd138625cc5bc8983223a34746ad8c89169a45a4812823708e603fc57b530d824604040ae52d784be1b4a879c19922393bae4c48eeb161130c651b874d1471033e22992ba814b033c8c692d7014a30c430787190c9243cc54f8aa9147a1d0c98681a1034a47b422992bb27214c3651e94152152001a879d18d019e30c438c860f0c924b5c052867921e6072c0d081a523da114c3118801257620dc2298029020a11648f285610b625164a2e50f3a5ae1af2618ca2725ae4e2405280cf231a19e4879930d0dd62e2439693e716b630c4412938927ce38b49c5858f06d2289499f85010206158299fd38927fe1f2c4e185610abe269c08091070efe0a041d682f50a8a4dd2986c0cf25ae02948799389100220249f383ab104a0d741d28fc9101215848c691ab261a13ec28088710a5a4ffa986d18d1b7e4ffc2af9107261a149c2a287b9017a07c432450f3a71243cc50953258b6a1582052c0cf014a2e2406e92d70e32341ca2252f98b36290a931ca131442365c93152d7819e109c39180a528c14b4e2c2858318e9033e0678a26a5a3180c32a520b891612544d28981169940367ac8d989e3f4dc451440cf819e1af4905918d0cf23c7c30787cb137a2de45148a2514421d0c61e880f0dd6163c80686490abe15840d081a508a6003c06d80289e3f3c7c509520b9e3e033c33c920aa4433f142b0520b94261f2c4de8b7914523c8e19d9365144526e69fc8560924721144918f22819f3c7c06787110d6246344dc51c386760ad41874f2783663c9a4dcca130c1e26e4879d0f3102126e639e89b90dc53c8e21a843708da130a19ec5ad10310c1e19e833f060e3c8c74b5195955e15828c6c63b02c5033e33c8f1f0d6228a4a2392d9137a2e9c5bc8a131446033c879c00313f141261b492fc9e3f0294824871d1e3e43ca88fc377007143ce9ef858f20b142963a18a20a11b0d441228326a0933c7ca2d8f1f014a412439b847d0abd412605282450496412478f86bd06a24db49c4855f0ac2441c0718c6f064e482c3dd85270a3e14c4623507d95964292824c0a51e3e1bac33c8fc920fa28a43fc94330abe10ec55887cd137a26249c48a232092288283ec9d3174e4f645134f1f814a1c4478f87329faf3ddc01c4f1fa83a361606e85608f4331742698a1683bb117c88741c7a6962bc2052c163014a071c30786491002077480687a10c460d64014845328f91e86126862283bb183c358878d12de1b8a0e3c1dd038e)) (q (ReplayFast.packedGroup 6 0x1c4c0b180b701ce4f6496640e7a7b219e40734307856a28ba0e3c2b51465039e3e585f91386260c07388110caa454c9c08a1704ca29a465e88870336071a05bc58f0b5602da0b4c52d10e102de510858f0bf21f2c4e18983137a25cc2828547016e039c408865522a604841328a17092a21bc1f58cbd18ce05a411c8ac51eea3c3469340e78b1e157c2298459099a1c4c2b080c922461f2c2fc80e7137a25cc470873d101a12643ab93af060e16842248cbd18ce08e40e38ac4889315840648a2d056a4cc47b1882314810dee3e589bd12e617e465e8c670472071e78681c6860f28cc01c933105424c4452341c78bf20fac65e90351a4d039e38994ad20b20d5c1538306816f20846c8409d81ce0274956809d01ce029496180e7013a4af433c80a501ce02740e380b706f62a6c51b86f50f9626f45bc8c3c86f7039c04e9456838f2d149618d6b06f62a6c53686f50f9632dc4de89bb12e62de46008c9b038e356c644840501fe31d40c982c51072137c480437ba4561034a2787ca833f03e48b740b7813a039c0528679033e4b0c33c80a5016e4af41828d6b0a8e515c54d8a870dea32dc3e589bd174e25cc5bc8989193634740e3880f07be3f9c3a98751032622f41b18209088a1b420e3c70b196e08dc3fc419fa5864af46b5819f1536297437a8c62833f151c4078bdf0e9a297c3e583cb1379027651380a5143e027407386790f96288451486c117be477c50940b7a8923f2c4cf409d813a0dec073947d0cf2112455085f90f9626f44e1897313064ddc0cf880f10261cf41b48e4d001e039415f8af11716398c19485c1038e02dc09891d306cd112604e837b01ce0294a3e81cb0cf2203c409873d06d21f2c4de89c7174e213c274848d016e2884407881316f209a427387730a8e2f7c8258b370e1d02de155844909f6150c17a921d075a02dc280470f8e1e3f9c432836f023a363c521470fa4ce291a246c80f0e7a204c1b48e4d23d5112638a84530aca1214372831f0f3e4fba0cfc45b1d26067a04ec37b01ce0294a3e84e922ce19e42248aa10b921dcc407881317be1cf43ab836909f614a429b848d0f9629d44fb8a53137a270c4dd840d1b1e0ba41b78bb3181e30042868923008a21a4202809d214e2102224c4e922ce172427381cb0ee619e42a3880f10261cf41b4826909f614a429b87cb137a26ec4e38b791766213c246870f14da27bc5258b3705d2315456584771cfa11246ef87b522551c3e5bc880f102609a45ef904b166e172427381cb0ee6151c9f08449142913a60b18fcb1d2637ba24bd21d28291236155882d243a0ecc2f3815928b511261a2926086f70dec51343cb87d617e44b98b7916424d9459b9137032631d442e83631e0a11244a182b91082101c1e5437b8d82039c052947d03961dcc33c848d09d2287c360848d0bf2125c5328ac3147e32f411c82b50f96064c4c989bd08ee250c1bd870e892f1b045ef8497145a1f2c8efc2b5067626f45bc8bb311c2412c6828b2b10263f1c74b88bf01fa03cc16c81930415125e2fc83eb197a1f2c4de89bb12e62d445bc904b23bd12365488a5d15421f2c4de89c312e62d445bc8c0f166e44dc407881304d249f463a89990eb2125c24691daa4fb326c3d8806689d319e42748a5b0f9626ec600880f10261cf41b48e4d1ede29ac8f5cb8b001e186c22d899b0dd208744c7d29520b113a636081cb0ee619e42fc91eb14ca2b0c1f58cbd0336064c4c984770e1e263c4ca8f0509d147ae33c87cb137a26ec8f58a16a4cf0d14171926198aa0dbc73e803101f249828f5c97320962de45a885f907d632f48efcc67047244dc0c98c751e0a240416484f2a32f2cac8cb51678996504a838c76b15822cda65fc07124cd039e0738a26993b0fac2fc859f0b42526c2bd8f71193a1c2c4e98975125e49f264ec5f9166e44dc63a88650eae32344bf9166991b0fac4b98b5124f9306627b84ef00d632325a4c59f0b423fa48cb8c7516922042183c21711d252e2073c0a528fa072c33c854701ce35ac1838a9125aa3064549430781ce02946b5947d039619e42a3830715422a9c9908c198f9624864de89c31312260c63c8b4d204a099424a8887080e04844348919115a31f40b781b6860f0c1c0738921193925360a892f2924326f433c8a2316f225cc273858f1dd61d444a6430781ce02946b586790a8e248454892d515262a6452d87cb137a270c5bc8989130631e45a68cf1204a099424a84070242221c43788bf123215ec64987fb0dfa1bec183844525ad2b0e60c91de9243039c0528d6b28fa072c3b98679193a26f44e1892112e6260c5508aa714ca477c63c8b4d204a32f41f58c8b0df232fa490c9bd138625cc5a88b79181e41c4561857b18ce2cdc490507194ba4cfc52f4cbf84ca05a457b88871eea4faa490c6f50e121fd452f83eb0b0a074c56d8855124200548384ac392e62d445bc8d5b0ff6297c59083eb05a213da073c58f014a19e407386eb0f261e546f791eb26da2a6452d8cbf0f962b0c54253bb96f2324a8f5c0e71bde1e543c986eb2952163c052867923d64db62b0855f25db040c924cfcb0a0147ae2c78cbf0f9626f44b98b7923be47363fb8c3d27e532fe2f881010ac1039ea5480e706c2163c2b0855f08a600a406b80db197e003a85fcb3718e932fe30e81bb03d1) (ReplayFast.packedGroup 6 0x47d68839430a1270a6c13f501b8a6a13ea5f6cbed0ca9126e2f5849b08f2133a7dcc6011f7225fc5bc89891ba6406c3664f019e0228a280ac4d307d64e04993897f0e061c04a024f01943e0aec9e14cdd88a6157a3d0ca9515262a146558a6a8577288415d8a288797284c50c8a15180e287215dca13013a0aec98c86b5000d0aee04e9015013a0aec3d094a90d5e1ad433c85f90796337451789fb145a4abc51591af07d6521c16f834512623e6c8708583293d337635a8f01067617e4413867907d633746b791f5086214ec25885ea99bb280452182df056a3372780c9ff148226c416f836b29390f2e04e94a90d821ad400c86790a8e514c51789fb145a4abc2068f9b0796243449c90930a22278403f8f0102b614ec0625453813a52a46b79447143247d62fc86b50cf2285c1f584d323ea24044958b8ea88f209c35a801905f2056c29d80c50be644040979452a3eb277415a8199120225c4590511582f2003a7f4ca492562335a742cfe9066a0dac5ce8e8514a93fa65208a43193b15eca5847a1813a445464e87a1169328bc5168a3327e652c23d0ca1d16921e8435a8a1d0cf23fa449c94469fd31ad42fc8a1d1fd22cac33c8973193647d25a4c5f9143a19e44bf898512e62de44b18c9b1c4e2d223d0c9d3180a1e8450c5447a88e4fd43d0c59b0f41511e7f48b2b0fee1c248fa448f891e28028facde113f217e4a2391f508162b7264ed30f01393236a4485f929360fac64e8c8d164224c45ef895d12fe25d43da85d3288e204c6a38e4f022a392a987d4a30f864d0c2b051f58caa1d5456e4b499fd22cac5a48ec0a22b027480ac6af143d3bae0a280a89acb4ea43a68e3e85772884514809d0d6a405415d8d1d800e28e215dc679013a1abc15d8a1f1a3a1d34775897f2702286268ed22d0802288c37a874d1aca2b061ed8ef68577405404e86af0cf20aec5488a871536297455086f507d647d45608e22857728a404e86af143e19e404e86af0d6a405488a8a171ad61dcc51183eb0f861bd43a68d1d236a25c44bc8aef0802102c2038b23130e244c4ea851f18f22c243668c930a6605bc5028a33057627aa88ad4ad1ad64c3c53592d525624452987c3eb261e29bc54492bd2963166c575530f8dea1d34987932713a64fd43fb54ad94b22954a2dd47d194d50165a8945b19814b86a3e8cb088cb0fac97042bb9e3a0aec232891f09854cfe0058090a02b0274357867929524c6450c901514414c662b0853526324cfc27e50159ad650145148bf912fe25cc9cc9015142d516ea2d84f2a9531f0ca53c52f0a3e528e883855ea8fb1d3452f545b81fa0292a2bc1a504a546ce2bd91b2a89f129c22f54359b2a2022a19c6230ac209340828028a827285c63489dea7ff11cca1953ef8666293a9d7c0530ac14e961208ad89c531804714499b88b2266a9bbc2a507594db65328c6b14e94d6e30781baa67f048c97953119bde06ea742c5f90af61fec4e9897526ca273446f892f07d62c847b884ef09ee1c2c3da84d706220c3c077816b1d094b5e17389b4a587002c22f52bd9aa62a9a956ca9114b63dbc535527d946e28bc9578c5ca24b4d6c9f990091aa61bd48928a4123ea291a93bc1590be1059e30d845b02cd499e37187bd065d4986045800ea4571c0463a90a705ae3c1431584f2a3d71c0460c51dfa7621402118c3370462357a8e9c7b51e55457e5738804a2a721c493d50f785d22782843c2730302072281ac1310b8908f65d0823c997f039415f8cbe814b00844a78588813b027405286b69ec72aac529902d147d3ca6538893b14e93c266b188009e0701040364edb9046202c1db815517593a1663a82bb9e0a0aec41c4ded857a0cb266ac26b0f551e563ca94b11759318e0998f28968b09d41944921856a24023c3c44b090a1e1c257479f841e0c9a3c7c805229620045d68d63020a49da387d15f137916ae90e8377076512364b98bb31e12250a1bdccd52719027604e8a2681cf22f412f409d9442027433c80a528fa35ac0e580e70a8e1f2c3a689211a25039e04e8a22816f2154a5b409d813a02dc07385ab147a335ca5140e7816e0274a3e80a501ce0dec24685ab8e26058ca308025004e114c9d2910f21ee1e3c007861b25250dee1bd8b450e1d0dee389816306f6312c40488010a021e7c08593a500520d5c718437b968a19e4389816327b2318c389837b145a335c76d8a4086f71c4c407873d1bda17041bd8459209e1b94121880886f71f2c407875717be17e44de85ab021e0dec5624ded8b7616f42d54b458e26058c40788130e7a0da45a28ded18c7114c242879f10012d163de86e306362022561c357042e4e143de832c81cf02dc04e947d014a039c9ff848d946a335c24640e781ce4ffc387ca3719ae3a12073c67901ce4f64387499f85923022387c80f0e7a204c1b4899f22461c4c2b0855f08a611649d78a170b5713343e58813101e1d5c39e8bdf138a258c2fc89bd12e61c3c7e3837b86f6071c1f585aa8e1f00e46338cbd054208e4988870e933f448c57889939c9a003a387ca33145a28ac78190c7210d02de05b8a268b5725cc4a190350c6102de052809d28fa02dc50f44e981924cc2246cc4b1491112619982e3072102de2c780b701cf1c4c0b185610abe202489188010a02114c3c68aaf275e0d5c97940b78cf2)))) (q (q (ReplayFast.packedGroup 6 0x40a46208b5aa4571c0c915532b98524caa92fc2e124bd4b0696492c09f6720b47d9459189a61642a0cc69722e12f2e3408bca97a714d45e953e5a88e3aba8e3c41928a11f761bb87dc8bcb17948e353c18cfa45a20dac60503694df6013937ca6d3185c9b453438f864d0a937c00d24dd1d3e300874ea4ff1a3c93f51f1801a47c28c0c2b5230102ce30280b2a75b0ad49e052818f724a0271bc61d1c6d4c2e254930aa3cf00dc8f3504588ce4112305c60d0c15200e4128802a6b70c74a0c50b9879e42e27c9c2b50af63e4c682530989a631a42e885d90b3a051a7a6c7191e9946762ce813d0ba506d63a381b50cad2dbe1b68b6e96931c449ad461f807e082a115cb4926124eb430f930f0455187e85d881d100a20046c3919d159d08ae5a493ad21764c249f2930916924eb485d861f0456535ca6c930916924eb485d94bca9b328b45198a2f293628d29f2d3e525f9535e30787190c865356a5686448c3f2a2c51d8a71180e293a1ebc3d70c3d534e23e8734a9a3296452a8cab14bd533e52394c9149951c65238a4d1486166c6898a4aa75b2d24a67881f261251c269ec8051002094469e93ad06bd533e6c88b48a99b0be429f54cb952a27cc7278a0ca9931bb488654bd9b2e4bf2a51c81b22954e4e40d850a9f0b3e143d753099692206c6c84e6d942e287473689de96934c3c5a452e18d1a1a145064fb9a7262a22712ca2d14ba4b845204cdd94ba528c5304c9789be325a5eacd0517aa31aa5c3ca5d14b22fbc5304b499c4a2d245c38a29143252f47dc8a130456183c41581d919ba448ca068b17099e069498485f09f73284ca5e9389105628940ec8b8514464dc47dc8882a97b08ac8168a191426288450b8d6f09a608ac757882b0676277c51180690c021edc48088d91256081416c8b8f13f206341ed8b850f72191a5c3cb8714314f769ee8a86970f2e1ca2dca1d27bb4f7465353d7a8b629625c3cb49045640b45108b8727ae28ca5c3c22b1692389441494bd05f21fac3dc8b8718470aac0034b878abe15849a08c230c863b8c39987ad170e09f43b854bd800e20a45c282ab05ee1ee42af8561184636b46b383b70c8604143994e259c4a28a2816d4bd2989403629d94c09c4b3894509900d144240b451254c7a71232c2712c3cb1c4a2d22a62c60f0e22530e32186451e7f4d0479f4e2584563892a60c2fb0fe13896a6087b90ac236fc9478e25104e14ec3f882fb003202fc0ab934f8e664d3c32154c1904e1fa429d8e25942a35bc509833b142e38944ef54bf94664fcc5178d810b36274c602927c9acb284c0038d65297b183c3888643297719149a081a5034247b2a58d3410c8521fe20684d311a6301449282d91ede1444301860500c6047c43f54ada6824e069f190b50dcd3e7617d87ea969328a45a48a209d5f20ac29d8eae96934f145a4882704563e743e1852f0fd14ad65368a0913de474626989769f3b288450f8b491432285c413822b1f3925de17289769f670aac0ff820102f247fc0d583b7049e373a7cecd6f086109e615581ff040205e40e4827b04f21eb42f383b4886317e42184e2586d63892218c4d31f3a10c25a4cb491f66453695a8a8e9f673ecc5a48aa114ba2a44a328a9d1fd345343d88d509f6728a45a493c49df74b3c9e1880e969328845a48a1c9c4b0b840348cf59df62f9a5a4d30f19ea389467a8e85169133d667a82f705f224c69628a1d1ade52ec8b2857b126133d6414822b1fd233d45428a5914662a1c53481c70bf2134c73d897f0863134c2fc88c715de0fac33f9381086218b439e91d099eb3fa411588291f662a84a3292c514da4b341558ca919e93fa611588290f861faa7d9c22b1052157c7d994ad14513ece4148a29296228b452a8fe90b3604dc7d954ad8af652eca5682ab08a6116426687af0daa1eb27f4ca6514aa52ec2cd82ab19ea44bc1da4bb5901e2e744e9875706de24bc6028bb51f2210442864e859fd219fc7424bb797aa2eda5a4cb49146952c650c94b1143d24c60038a350cfe24c2a5dc00714590aee3468a068457027415d822b1b261f8427e856109f6040c0b18acf28dd52e65178a5514d2290c18489e6a96f066491754a994d6290c5008cc714dd1e563f680bd0a7d08ae04e82bb04561e5440e880510022e249d6c1050ac11e5604e822b0d664dba115c09d057608ac40e880510021e541288d3d1b0e0d7c39a919d820a04242b185f108b2133a69ec80516b62bf42af422b813a4c3c15d809d0cf208ac35a8a211ade34f450f87f3233934f654e8a61152a17e469e422b85761ae41158c4b275952265248a3514b62a144f6932786d60c228cec547264e1d0ca4494a3202a0fac260919d196228ba993c7732332207c73b86eb27124c9ca515015a02a29a2993c5f907d644349938a68a94729545f78a58a58b001c51b4d3d94e24b2c9629230926317e40038a2d13f646bc51989e107d6393c3da893084570aec04e86b9103634f41158795100134f604e82bb0d72206c33c92a30bf2001c51792af1466452c206859b186234f2a4eca2f17de28caa4dc59b0eed52265218bef148d514e7058a88a39f29745509465239d0aee15d8a209e030b944ef42bb813a3c0435982bb268950c635981d8a80b3e745fc4bcd87d62f329e1c74315554c6651f8a65151e27dc52993950611) (q (ReplayFast.packedGroup 6 0x2bfe57f873a99bb0094011873698e34e246534c198c1e1c6c2298cfa926b19240b18644850f0a1c50c48558d0a419a143c287142e21545438a4b09a61f24067893518322a84a328c55139a44ac5ce826918e1306639e93932712183c38c86e108a6486a49acca7150d215614387c9019e51fc42a873d0e8624d43a68f7b15162a243888b490c8a0e1437086e3007209040718dc925260afc2e78df30262470242ac7c9019e0a1ca3f8855142e3064529873d09a618842cd87570e9a3d647aa8a4d0c1e1c445a48425070a1b843718aa500720f6c49c810f1b924204286803b1256194420882b71201306650b947f18321d543ab8c718b3615ec62a8fb713a6275c4978c0512c63e447be919d1ac130663e480cf050e51fc42a873d27861abc9908df5084a1c447d848558e7a4e4c9c4860f0e321b843719341042e087c57448179cc6088a3fec40f25a115f62068e20884b1abc201438d8b0215fc86141979f6a065a143cebd0ffa0a1c5218ebd148e3d6465341418282174a143ccdd1d7a109440b8a6d14d229c42fc867b0e86130488686eb0e021c0c143897518e215f2143c95f134a1e0c143838d0b42167c562934b21850e364d2895f071a175a2bec3eb098219ec2fc8975125e234c4878b211a5610e40c98407183215f4786880918ea2154198883923fa005240bcebd1fa24f721c6c817071a1e0a7e8cfd119ba109481687f30cf6151c3a19014a05b3374a4d8fd19d7a289266ecebd19b9109675e87c9019e0c1421291be9f27116ca3a4f7188b61ba2794c8651fa231d2212d14d27421ff42128a6d239e2a72212c4251e513af63e480cf1d7a2ed640d90e4884b15ec5da8b9d20860474212895e9ea70afc6f98e6322d601625dacbb51f362e74653826911dd3af65148a171d7a4fd45368a69148629ac62a85f913a625d449783eb0cfe3dc464d86310e16469275eca171d7a2924958900918aa274c60292ac9d7b3af45438a4b28ca31544e9892f07d6420275ecebd14393bd6409880f06d21cf47264ebd942a2ed62cd857b09a62ed462a4e7b88b252ac9884dc988b652926d3cf2914d5302e9e28a2897ab14ec8804aa58af62d445bc8c0b210121fe10081fd04da0722201c60f080508ae807822a884b30147be40cfa612163c1028a63153e28f406785b50b6600e404e842510fe17e43008a97154a2f545e28aa897ab20b415187110ebe1e9a43fca731f262a7a212c205261228f42c790de819f081451e8a9f14e6298c9848da70bee17e43008a97154a10941c1809d10fe1c64625907b019e33aa43fc601154a17e454b8a8d155a2f54388887e9b4f081451e8a63153e511c212d2c7040b4c242c784251b4e081451b85f90c023d4a102c5b50b1e3af45108e7b0f6617e43008a17040a2f1451242059b960814357902d1445081600b8a9914d627b419d8f6f12722ecc1028dc9140d3af62c793ab0b1e17e430093491dea1abc816938f1025369e98484250b6a163c75e8a5d14da28dc26982b5120225c49d58da715424dac85d8c4b15222a6c6328a9c9b4f20ac52e8a6d09a628dc15a8901119e249c426833b2462372c4f78069171e081416a888307d6282416e8da7152148c651b833b056a24044e68a9d187a203c3fd91371fbe204c23b87491d2d3efe35a94c09d7b4c242c78ebd145a28bc2068d6f24613ece17e87f09d7b4c242c78a17056a4c4c50c4dcb9d5e056c17c853b0d6a00648804dc98d6a369617b8fb32145359615094da884b4c242c78da51aca28dc2128e7b275510966b28a6d14ba2a1c51b87b10b1e4fa45508fbf1a0a274c4978c05210210942864d658b1e17e43008f530bf235946e4858f1d7a35942fc945b1b93312c2c78dc90d5e372c0034dc995324024956833b1b91372e41482f7055637fc2e281331b95359630085f90b1e35947a9ca3514725384357902c9acb163c6b294dc9d8342d43714d659aca163c6cb8b9d1d0b2f145454d658bf235949c994a31ad5359600386b51aca2a647428a849cf74dac85d8d6a9ccb1eb46bfcd7f0f4d3696984858f1b4a2a1c52e8a6d146e134c15a8e651cf62494493895d13a62134a6c8f5327d23b045504f53a176312c54d8cab1539399651b858f27553696984858f1cca3d4c6d28ebd978a29c26d2cf530b1e369475e90bb284136966d28f938b1e4c526d2cf530b1e36927a9c58f1ea64abc93e89391ade250a7a9cc4b142e286450e8a2909a63e4a732d3090b1e39947a994e1978a28ea7a9d3091cca3d4aa6fc2e113bd3d4e2c793489d6b0bec6d34e65a6123ad42c78f53147e28b440d9393146a49f449c83eb0cfe25cc7324f53a6123ad42c78f5329463a7aa5fc431143d26c619982b51e8226c44ee4f9d90361ad47ce4ebd94764fcc75e4f0f801600341604eb58fe652fc2c78f0f29ba134c7c98eb4a9bb335c5214f0f8b1e3c3aa6dc6b50f4d4c261158a2697ab2aa43008aa50bf22a5c3028603151a2ab419d857b0ff621fc4e989d71dde24bc4b180eb1f2220e444b84c1261121fe2bd833b056a1fec5ea89d3125e42041ed864b031a21faa6cc06b0afa13c2a23d447297b4ae45e254518e06066c58f5447951a29cc2698f93155a312c55441918d02064242dc75310b54b0615e92c0a1df3f948774bd3903a2f4a9b4c5c9000d2b0e3908ac2a05310649b44c41904a) (ReplayFast.packedGroup 6 0x6aa3cfc2a10d6a1eec8d38d651b9a1e7c3dd8e73065e087476f4b07812e466c1508033019e209c35a900d002e30649098b07223f0da482d92910f5a07fc258911e960f025c8cd80cf104e1ad460c92130ac203749188def193a086419382b30abe10ec8e78a5d1482297ca3e8b06a4630a8406788270d6a403400b8d650e7a1d7c8d382b30abe10ec9188a4114be2c1e5328b0714b548c641391cf943252fc510479f81ba00a464e879ea34f00cc01b827722160cbc19381fb01ba525a8cdc0cf012e209c35a900d212600e42648d84a23f0b7486aca191452285c50a8a21143e2f9c20683eb0cfe469a849d02d019d41f613787ac9f4f00347744c19812e033c60c85b50b6600e4a0e87110c1e0e1260cc097019e209c60c84c920fa36162f8930d0ac1306606780970b9e30646c2421995e208641078fa69b0b41f4357882705fa36143f5507d8d5e209c29d87e91b0b1ee42b080dd269d306606786af104e403400b803905422f646c282a10d5e1ccc0148d65034a442c0fd43d187a20fe204bc7c9012e08125eac2f902b62f523b4c53b1fd61ae43f4449b903a2d2204bd427019e025c0c29014812f033c04b882b09361da23edc0170401126e3dc85610abe03749a08adf0fb6126a56fd16515be190a3b4c0970ed20de41bb8af1191a52642af476995e2033c04b882b170a30643b490d515e232343df85610abe4d340e280e301ba0c946d38029001e424ca424da7804e11f45744c19819e061460c901498af369c5364c19819e025c415860f1832448c1fc8c5708b2133c2f885eb233605643ed916500513d561bc911e98af448c5788f5528e5025e0678185202a033c0c285cf012e1ee43dd8c570abe10ec51493891442289451186010dde1b2c4c5898d1302275483e4c5798ae0dfc97d8cff8e3a416262bcc1915e25054891800f0c7e0374777949718ad025e0678185012e40520aeccff1a1d025e646934d0ac203742af8af10b9e033c04b800f0c2211542278ed3099e45943598fc31b7e00640ae853b01861f8c2f551bf822e0e4a8cdd12315e2323400751658c8e093c321502d81c64c9280acc0b14413e4e49880e315e218fc0074931806600d47c9479385f638520c2c81d100a200470183592432120457e85f10bd6520c29d815c819f1e4c11590bb019e06143e19015205a20a46d48dc71261405611580cf0f8640b46d486af29891f7603482d88ceb0094011873a87af09ec374437ba8fa29720c2c0cf0456466c8b290150b1e51144148dc70b7a1f0c8df837b012216ec0c281c5252a0ddc1518c1b04fe39941bb87c307ae0c6c19283af0aca1f9c883852487af1f0c1bd87bf07ae19d43f387dc830b0af401c87bf06ee0a8c10c8185273946fe067822b2336459480a858f288a20a46e385bd0b761f0c64686af0fd61fa428d807d001e4a54308837705463ba477187ad07e609dc2d58dad263d01f615f80e5007201645a2810b00f933fe67f8b4ca2cb459480a519b819e08ac3e190150b1e36a4a229165819e1f0c11585bd0b76163c74c91649b530bdc4148da8a2cb00e41bb821d1716003c30d845b0dbf306c374422b8dbe08aa8a6c6b520f53236309919a968b2d1419646df8dbe1e4ea0e90148dbf45348168793142e033c36f91bf143a459450a8e1719192ede2bd8bb6a2cb29944fb9165153228448e0c7b512ed1e4e81691bf019e1b7c8a68a29202a16ec2de8a1d0f260b746468a168f2714cc3e18e990fde1fb401c8793043a0e1456c83d5001e022c2924c8d8af6470452589fd149219fc0cc8c8ca38315ec50f89f921be309c1f58199068a43844e951bf90362d228d9c7fb0ff24af437a9008a34b4d0c2b3519d854207fa8a6d02d142e033c35a907b176a2874514857b229a285274cc2bd1d31457e0d5887ea29b277c5dbcbb718a92ff65fe8c788dbf1f0c30784250e224d041c286df252a159a86fcc55145142de5198a59148e27ac1998f40a0f70bec7725067950a2a2c6328a88a0934b8454e869f141140b6a139015a61e033a7e8d31b14c13ed652794cf14913ec650f8a230dda28927bdc1a50c953d6685b8809089e486277dc3d30abd3af6321880907e64862742c27103fd38369c6800e993b09441b34aff84a22bfa638c48307fd2d268af880091cb1c6490d465187e6190a067c0cf14310a1e47287fa819f288450b8a1d019e19441438c4b1452327450f40cf8ca22d2463882870f92033c684c81f1c052d26328828721762d24635d3c514412d2632893a1229a2a8454c92cf0eee2aaa328c2870ca24dac5a48e0d143a288451488290d5e31ac3dc87eb299a1fa2635c4d3154a24e4a2f4b498d5e183c5a48711298a20a435782ab1dc61eba328c65129012e1e4978c6a8ca32e1c14387c9019e306490e936b0c1e19445438a9d154251949668ef525fa0da4a0a82bf001e342466f86eb27762572328c7c9019e0a1c60c921d2092505415f8db10c1e3a1414387c9019e4bf41b4865129423bec31f4651850e183c75e92fd06d21f240678c19243a505415982bf0ca21bac684800e8ca3166c8d9913d0ca2203a742ce85001e163c22d8d091eab159c77dc0dd1ddd3af6143936b1df5342622d8d091c3e1b82710cd5d144538369eb8a5c87af0c7c2b283d70f7d31c6638914c9b9338345304d2ba8a62a2a601c4d31805))) (q (q (ReplayFast.packedGroup 6 0xcc48d9932b07d63322739c8e91b76487424284a1093a19b26f4c0370f82129c583844b09461ab490e91051f0d369624b87c10d4a2f8a10cc07b15e2125c2af856101c6369401c8de9043234243e08ed307a60d443ca8e1b064e1a949b98731234536962b080e315e2125c3e08da480f7125c739807a9d6b0af49644e7b857a2c2a739caf10ac2230c71cc7c10f7e0af492d93429bd3003c57292c89b930fac6e44dcb806e00d4a42855e80f7125c03d93d113272bc43b29123132501ee24b8af1118601ea613cf930f2f427c01c47958ce619b413d876c80f701ec77d841c80f701ec3cb8dcb260220d424b87c11bd23b4c3df856100460acc7c780e3251e36fc01c8e1b003247c461391890f29386e3e086ad037e19ca6f4c4971b9f1f049bc4dcb95e2125c3e08f931b4b448c6d24dab83e639326d2c41d03e638e203dc07b1b3f361424b4cc9a9a2298260cca610e82297a5fec66f038206049e5803880f7125c3e08d9f18321e5c03d40c38f823e1c71c8181279501ee00c8af1092e1f043df8d910ac22ff41598afb0fc2037494787e300f6202406186eb184f309c6d28cc925e136965268e170645332676687412995309e7e88a151c2e0c8c6138a8b14d228146648a84984f309ca654bfd8f7e157c2b08bfd15c9367e3df905915f61c844044c19892e30646c2caf11185306660c84969acb292452685fb1f69309e50b8a1d1446287c2fd910c98331ab43e08af10f3e157c2b08bfd87a6038c3d1c673221619b23cfc41d12ae003a3cbc4970f8218343528797191a1efc15f800f24b619cc33691a523e206fc253845b0ed91e5e24b86a50c1a1f045f1879f106a2bc424b86a50f822ccc306853f1d6a1e5c0068ee90f7e0fcc3d147978c1a10743cb8b168f3f125c352860d0f821e7c5f1c55f160f129c251866c91d319bc25586728f3f125c35287c10f3d1e8e1fc932323e11e7e3068af10ac203745c486450c863af49918797a22a19ca3c3c8270d6a403239cc02720b1125e06780970f8616c4a534465a0b641f41bf44238c021b321ffc0ab0bd90e7e227848484f347845a242058d0e367a0e2c2bf17c5025e3e48205038a025c0679213104e09e41bc837707fe0f4400c8a290f3e00e49538a1708461d74a598787073d108e15d84231832288a1ffc0cf104e1abc01c85b30e720e7e26485b30f5a0e7c2f84279812e033c90981c5092e00cc6e5827907a2359450b83ff0e7a1d7c15d84239ad6287c95a846512e22c8c5fc8a1887ff025c0e2849704f2033c1e880370066372c9098a171aca108c1518827160e19e41ff87a30dd61e5c1d782dd064630645fe88e9035e080c13f4c19a5aa1d3495a47978dd60cc43cb4bfd9832287c95a8bfd08c91e5e3cb8e7498332a6c53791b915251e8e15192f5099648742d581590bc600a410c87a2960f0a8c4138dcd0f5a48742d585e70bc61fa410c930684f30a8c06788270d5e09e45ec8277243a16ac19381590f761ccc6e787e891d335ac3cb898b1c8a1b323d1d20f26f9125e0678497254e2c1c39c80388f2f287c61391d086470c8c5494739894e157a24bc097019e484c0e2882704f20f4400c87390cf2125c3cf92a715e2024c6d580390f0e1bac3cb8edf1bd21e8c90e8327075e0acc15e82dd001e52149738401142e35ac4748a6b15224b5473948e9a56a0c8c3a691b48f47009c3d147878992209c9ac81631da617c421081590f0e00a23cfd3e50b6a2f5224bd167092e1ef49538e7b1f2600e239cc0cf04f2484c4138eaf254e2bc43cf80931b5600e426487ad0f4a0aa439c87a39da6112c88f479fa54e3e4c01c84c929661e921e8c8270d6a3694806801684f3033c41386af1d5e005c13c879f099648743d187a707a20aa44b781a7057a0c9a3d1c4cb243a1ccc3ce815901ba42bc08643d18d5e35cc1e886448f3f1e943928733243a056406e810d0be217d41d8932500f247cc2d9807c84f3209c17b827921450aee61382bb152107168498097019e484c60c81c50e7a1d7c5148a17143e28645108e45237107160e2917f038a163c849803708461e7c00c8097019e306441387a30bc6132c2ed88e9006e3ecc3f487bb17c2361400581dc9b0b386c05f8dbf00f6042c5a24be18f761ee410e8be08f4707142c79093006e108c04b80cf2426306441387a311d3505c1ffc21d22ce0ffc999926701ca466a3d1c7ad0f4a09ac14e83ff1dbe1ce464e847d09060c9c47487bd057a44ea1ffc7151bde0ffc06e928323350716849879f012e033c9098c19104e469c33c81c506d228a43d184b121a91e8e92886eb2966285c8e891cf142907168d38679212600dc211879f012e033c9098c1915e236143d19305233628a450b91d113a6086413f81c51b760cc472287f8a3a325d44c0846525bd469e849879f012e033c9098c191b0a12c48d3836921ab28548d690d4a39f274c56551a7819e36142659213104e08642b080dd00520a743d3827f193a36ec0e2519b9c9a26a40075093812e424c0679495019e4a9c6c2c8271b0a14ec2f54de99bd22c040068039223f10849734e7389a650126b2ca7514ca2a6450891d113ed2c1e01a8f930ee11e7e04b80cf2426209c35a900d160e16cc2da80390542005c60c911f054216d42d986b52426209c3cf87e90bb61eb43d7910b234e07ec15e824f849e) (ReplayFast.packedGroup 6 0x38e690e83269c3b050c1c94e0f87a638626f4c6170839372e30b87be9b9317ec48b4dbb8a721e4a2cec161020e13f21c6c4c112ba268c2cc85d70bb232842ce838c989f1a4c6274dab801600341608e1c9b3f00e48858e849a7b3f2c2b24bfd9ade274c4698bfc9a133f2c3728fcb0c721ba2664c5391fd53296a348a3698873b5c27d4bfd868a0b4a418c8051dae20c25dec97309823e922bec6870af92e6e3b390da95ff10743d1451b962e3ba40d3802707f1119640e87e88647207469e4279960e0f4c3d141dd945a4abc51a8a3907d64a2a0e2c7eb0bba1fba0d4c6eb0c864c02061c7670dd101f62fd94c880f7125c03d80c30c2e186430a807d01c604cc2f1407d892e0c8c35480c300f61f040d481c510521fac3f482f9118614fc2dd851b00f907161918bb5092e030c30a86190c2e1ef446180e504f200dc5a28da503b906a624b83230d5201ec41381c503524a9a0e2c4970f8201ec19186a91616209c2d9846515fe00e40e2826b186d2bfe24b88c30185264e57e910e8647125c0618615132509e61bf88168187125c12980c304f201ec2da85bd0645178e019800f057e205a191c8290d521f045de94cd0fd509e624b87c100f6030c3548b8b04f20af6621803884f3094c24b80c30d5220a43e0807b17161e8c13c85c508320c846e58e39001d09e65c5936303531d8c1518c371b9a178c2d540c380f606a409980e3018618fc24b87c10f7e0afc70740c380f606a42de8253092e09e401a800d083a030a13cc49704a601ec0d481331a12049c2de85b5006609e435686a519924014898823f044509e603d81a9092e00cc09980e3102e2b9401a87c11cf61e520d4c253035242ec03d8497057a0c8c352827915fe367c01c4aff892e01ec12981a921760af419186a504f200e485d86a504f21ab43e085da86471f045c587a315fe171215ec49721761f042d982bd0d4a09e401c42bd8b660c846d585b3194a4d8a0d4c2531a12125c75a8497057a1a94398816326021ab4129807b0b1e1f040d48a0f06462b9400780e5173616ec01c8b45066246cc995880f1b763d425cdc5c50b82176e0e192368647002c56480391736496c2e241a9892e0af435686a503521cc4129807b0b6216cc01c837723460c8c007841d1ce60712191c253092e1f0403d85b3007220ac2d882bd0d4a1cc40b186ad0032163c5cd83d30aca037401484850bb61fb45ea82dd0c6e32bc1914b9b86ee39cc1ec855d089e4c7a15ec4971d6a125c3e0807b17160c8401c8afb038a2f8c3d18253001e37241e9882b057a0ecc2ef87e8857b125c3e08565063a1efa129c07b0b1e125c3e082530d522e2c5cd82bd188600e40998c1b17f9321e50c8f370a192e6e24b8253176a01ec5cd80e31bd2003c6438e7b87a60a0a643c49700f6094c3e086a90b1e321a5cdc7c10d522e2c1908b9b001e00e471ccafb03892e6e3e086a91716002c01c8dc90ec62f8c4138b0b0f592e2e25484ad0cd9094e24b8eb5092e1f045c5938d04a638e4071800f1736264a71cc49700f61f049c687bf1c72003c01c8ebd0b8a496c8148e731d9a0cac73d92189d9b125c3e0938d0aba3d641ec848326693af640e880524324d6c73dc44f0ac938e63e0800f1b921e8c40e83d3100a4d6c2b24b8b892e3ad424b825300f62e2c352899304f238e401c4aff88324dea13cd09f0ece0874374855d08b62bfc13c4e7384e609dc7c34dc98b8a496c3d14b8b9b92094c03d84970f82264c73985c50f460c845c5925a9ce7264c03d8e3981c637a4707c00f1c13116c1414de9826204cc7a94dcb8b8a491c3d14817902e0cba6e4c49704a601ec3e085b506424d8c65289929b0b14ec3c94ca58ece087437481c527d92f8e138826d0cdd2c2e2ed85e10fd12bee13982770cdd264e7e4807a84a701ec24b87c1006e48dc25484ad0cda1ab48bd87be80f7125c6c284970f82094c03d86a917c518de53092eb152a27cc4bb8a0c830b106c8e2407b892e094c03d8e09030a1f0431b86a50e62058c56493788c6f125c12987c117c518ce4ba863305922492129c4970f82094c3548993188618da4c9c4970f82094c35489928e7341641fec2170e2e1b8a061c2bd001a002401983790eda030a129c3fd00f6061424b873915e2003c6e486ad0d4a06a43988afb16161584071832500723b4c2af825307a6329257dcafb1615372624b87c113272bc44c94dbb9b92309e4068e2c8e73125c75a8738926310743364739892e309c352807b030a1ce44988af103e6003c22d89c0926324c49aa4c2780f6061424b87c10e7241646dd832115e2309c007871d08b600e43b389c09b77125c3e089311c1936960128e0e9b3f11643b28b1496172c2c24b4b05806e00d41bf43218f462f0c582866e80f7367c03d84970f821efc190856080f7125c03d86a915e236ec4618c0d1d6a36926ddc07b15e2125c35487c1118636ec3b0866d082e39ec0074dbb892e1aa43e08da5001a0af4621803901c60cbc0c0918a9b4b2bc424b86a90f82264e2af856101c61e8c1e9800e80f7125c03d8af1132638e42b04ac9882e2b224c9c8c3092d0ff615e92c9092d086640f886680f701ec24b8af11b3e08644c98dcb001e36946f4856301ba34243988ae50f820ff473986ad199236ec193821300521214250849d1f0d332650787a12602)) (q (ReplayFast.packedGroup 6 0x3db638c860f1ed94d6e12582b0a6b3252423b8c750b0e08e4896535589b61694873850d0786111a9a7c2e317cd4d2e5978670a6933d1c72585d2971b0ad45c6534380ea055c05f53359d5e21c2999c023042e2d4a8ebc7b90e3a475a7b8d24d1ee14cae29b8fbca4d3023404582bd001d35fe3e2866d24d2230a61bcc3717c61d8c6bf451d8f8a147409887a29f5b16547d64baf87d61a642608baf18c9243e2608693116a3c7448a890f109e26947ea880d20d14c6e3e0860d1d4a47be8f78672a5a33abc0ad94249a17342c3e5499796f22d4426a906f0fee13bc11d80fb08ea31d4010899716a2135427783dd16a213bc23a8f9125a220e298ac56d0ad228a4989c051142d4c3e3268a1d25e32f1c510457da5e215f2986ca1b261316945e25307a31a406a982c131018939d660f8e749e973a9420c860d0d4a3d2c0bc81e50a354bee29a84fc9e270c44789830ea323464449c49319c1e228c5838930a52b335c509525f9c4e28a28fbca1f230317ec511505b865a0c9c095905aa2fb0da419394289b47368c94a8a54a2d7391451450df87d62a627f9c3eb1075368e94a8da2986f2f8c61b4df98b7214bc2914ac38d862f9401a91f293974604a0089ca82c3398c8b5832882470424091816090fb38c42c78b711d9119a698289d8809b14ac27e852b0cd2163c9168b1b009a13ec03b83cd004a0fea334c051145219a446989d300a214ac3e187ef05ee2b0c29587c30fde0bdc0e58a1f142a2cdc5658c5513be28743848581107e497a334c52b0f861fbc17b8a1500a214ac3e187ef05ba0bdc77c805b158620d43b981cb0a0a19a416a82db143e0ae40cd89df143a0514708916f06de0db4464887d10ca021c5dc8ff301452b0e47d896311ee2de450f88131452277c50e8a1521be2cdc1b7836d028a379c2bf8bb915b919a61a28a2880a34c34561907b260e14ac3e187ef103a47dc00b881f25f63bdc6b68fcb261237e497e83cd08360fec012802700ee45f402885c300660ac40fd86690f7d4bf6292851f02624bf26fcc1e5261e0fec8848df8a61f00940138077001206aa986cac320f64c1c29587c3103a47dc00b881f25f63bdc1fb83f51ada4c3458d929f09524c3c0d281a127694c3e1fa860d1e9a19147838b890e5e4c240398de30b86003c91a803305614c369df91f30342468c0de80331e9a1db47465305909e3c2a8fbcac320f63d0a7c1d21923ed3c2e50e89df142a3c2c5094f438a564c1427d4ac3a60e4bec35986ad261a19e440e881f0f862b0c77b8d6d07b601d4038802909060fc40078f431d323e927a1ca252712287472184c1134a243c716858f1f0648b2561c81d0a561f0c7a185250a3e022c046858f158638b2721cfb119452b0e0118acf1586058c27d4ac380462b3c72185c3094a2b0c9874f43804e3d0c77b530f9b564ee4007530d9dee1ab4982d3050d854c2643984fc8d8714ac3e186c2a60f14ac3e18ef919921ab427d93050d871b0c58d53058a564bf401a813117ca48b297ed1f309f94bee35a881b1df145463809150a5e3242c6009098a5cf14d423252e183321a4c37f8c1ea5ab101c2058ac6828315bc0a04dd19ba22a0c547856914c9438e34a90e2a5a7207440052d192fa0adc3868609128533d61a28cf4a58f1f0435687eaa57b0fe420e84f91e414ad6583845e87af3a541eb52b383fe07f415281aaa5631ef41ec52af8bf232da956c93b14fd4a5626a84d314cd4a4e0df829f03fd4a4617482b900ba0b5a6adc973223a064c3b58b790bf6356c64493ff058a0d344a1885d09c639f22f9c801090217d2250c4a1095a17ca945c523011a00e2941c7c10c1a1a944748fa2a4fb30f4509526783061eec3de88e90cde1d9c36a9251850600e291bd18114790d869d283609bc718346f1523184121b42588c71716221e9a907c6fb0dfa21728f8c28510c936262458d890ef9411e3829046a3c3067416d51dd87a61072494c9290a211c9e39387a8a3a3034c0b58314a1df3f9496990eea39f06040e151b980fa2a628dac0d30629469e12082228de70a34379877ea34b1dfc3be903b2185468e30c81bd11d1466e1f58c08a3173b34554869515293b3634d8ecca31329641f58a849ec30cd47b0517f8c1a47728b3cd6715bd44ee58c81a50051447e0bf81aa9f4718347d144898c2a1ab45cd409b8af626f44dd89c5174e2d4460089631a8e32e45938f330ba2174c244809a86cb0ebc1da921d04a204241b2409b8226026c72551158af63602886c689150d442e34486951521332e6658ca0a20b2a24542902b140943d66338a94a1b7507c5304edf900a3b7c40050d58d1243d2833d06714b142be15487a6a12701cc280507d876602d41d75059a4121f32814c2e12301408e5509023146d409e028800e9fa306940fc4fb595560cec51d4f539ea628da236c47308da17427d9caa70bf62a627d2cd8710113bae50e89df1dd62852390c72125653e4e37586e49f1f3f2c1fd86e508fe09ac3d44cc38962330a7c3c613034619127accb8900522024126864495f3327c57c92049ea70cec5504efb876250ac1da4edf9b2a409a76bca9919662842769c60d160e359c3218cdd15bd3b4676887ce9d9b1a4454b4abb91862aec0074de99bd219c275ecc3d14653a1630b8ac90071383630683f5191a3832739c1bf1d19) (ReplayFast.packedGroup 6 0x158450a88cf16a22ecc85b83c9146228b475189e0919f23dc78548c794a6290488a8a469037025c29a8bd30fd91e3e15a89268ccf103469d8c5c815b139c1914097812e206c6194097812e1aa45108a1527261e3c50f8097015a199c35a89f91d92484c5c68a12815b199c9e28a170cce312c46387b70a72206c3e187ed0f1e163c58d80ad09f9231e04b86a90cce3a8440ccf4314311f7e8f984fe8f6f3a8450c478f976a38c2333c0970d52206c3c7849689db201478484fc8647287c4fc8a1712ee277a115c03500661dc204bc4ed1036025c3f483230cce2eb4402835d0662439438986eb27261edc115852f187614cca4493270fbe278c5208a2b056a393a3efd3270d321f7c52f8dc914591f7e1f58ae312f623644278e1113622782115c7b71036025c40283230cce1c4c9c984ed0fd22eb4082835d21ca1ca437588190a764a8c6b788c70fbe08ac6d148c78bf634723efc7df142e1a645e648199036025c3f588050646199c5d6835d05f91ede40d8667175a20141ae90e5285113b640d80970fd21fac16e83230cce2eb4402835d0662439407587130dd64e4c3c7852b0a6a14e473c8e55271e4e5c2fd88c709da28045178917148513b69c785fb09b613b44fe8a2b0332248440c44ed86d60dbc4fd8a3313c21edc47c895f216226447408cef09d9231e522836b146120664678d5e8f6f234c0cc8d5f0f6e307a3efca05173a28023dbc69913f510c650592dd1401025e1918667175a206c4028d6306ba439438986eb272650a404b878f09fa14d440c40979ade1f046b587c3012e28646d187b7118e23645778ca50576287c317843126050c8e33387131036439419193930e5620146b187df0f821f0c04b8bad06ba50a460b900d1031305e3338713103643941918d6f27261cac4028d630fbe1f046b587c3012e368c3db88d9175a0d7419893d68fbf1f0427e85010fbe14e400b90c1001a457a191c81b0cce20146b190e50e524e4ca8283230cce2eb440d880506ba439438981050e5208ac764881b21ca199c5d6880506ba38c2115c22b0aca1584252845f0c2e34e2191ce6d10361fa4872852f0a6a368c19185b5092e16cc5858b0f182e00e2736c667175a206c402835d21ca1c4c3f48f9d1ade0cc49c98e6d0a6a4f5c46791f712014f5e6b78a1727ae277a736c667175a206c402835d21ca50a43f582dd1f3a541c6b78a151cda284aa83c667103620148728d630e524e4ca82c5012182442469c532793fa27ec4ee932713fd30ee2828a89140a30ec5238dc9146520663e18e551032288c3a6888294f329b42d28a7a8a0f141c53c49ad943e26b44fc426d84f609b43d351cb804a472aa81c15b105a0edaa80c3f50c912efe2e68bbf17e153fe1f589e49a5728cc1b58d2aa3df47bc33654fd904a202a806c81d201953ee20094faa61f4c3c50d54fb8e7a3a9268bc60d1a2d53e63068ee92636146c20b9322a0d31a7c83454f78b2a5112a7ac4ad0b8953ce40f8b84a9e30f3498d4eb38c1e1c4475954ef87620edc13782ae91cb183c4729380a9db1a9447294d6a9d71ab483d49299252249aa74c00d0c323ab2a73d0b9094e1b8a219c60f1d322fdc77482bf08653e9e47486731d5a4c8c7d354e5a3ca0a0a853d09b05ae429c16d82b906863e52915cc61137a2ecc5a8806905d21a3c38194e51812074c3da922aa9cb01a417490a70c564a4416d80ff1f2935f66be87f6a9c72e4c5384e8f8f823a3a1f1c83d07c62b6aa70c6e3094e1b9a702c7651c09537637186e908fa1172896c3452259536e147869303b553463e1841b171648b2a67c975125e249459082c909e953365a8895d1a81532e6ba8a94a9930cb4193812b06fd35062608d40a98b14d492084fd1f7a4ecaa60d21d065152fe1aa8326a967296452b90db2325449e89391169bdb087c6f654ab8eae0dc440852778ada35f46db5243905a49da6cfd2430066367aa53c125021909fe01c81c1244e1d9c13f54a58c2e1064a51d3870b6e147694f851d270d528609285eca9371d044f845db8bb600e2a4ccb8b0f455216542859514f1520e098910084eb47a413a83790071520633788e90ed951f650d94758ad22872a39ca1f1a6e2892a34c6ab055607e2a32c7f91451517e3ad86150e2a1ea423c86e0a8b7035c2b254538e2a132c3d25447a43a0de41d9522b81fe48aa703c6b50a72381aa15c53b20d55096531857315010cf67e3833d1589508622c85bb0abd256630a8958a83f185471a541d94b61a3c5305415847e0aba7ccd3e51f3150060bc81c29d17064c00090a705a603ec74553f59d2a1ba29f6c6950f954f96407826910254f2e35486ad03b12e5617a8b949a9f13042b68d4ea5d73f8c86b4df78b720242672d0b1143110d634f884b181e33346fb8434909b42a440e880506622d246b793d711ae213446a8aef00d24f2c3e084e7103a0fac67284f30cf21a448a592eb27bb14bc23253cb89ce125c9e553d79e8228529e5c3eb00d213cc9e2c4d5143533961f584f310021ec46725003948a400c50153bb87f613fa9dcce0b14dd4ed672a93de8907120c27d53ab89f613f42418aaea74b288c9d0cc65143d4e7637f8db69b83370452d53898df61fda1a7c2d705a603ec11d834ea6fb11b42775373810220f29b1c013124542ae3d982b70572210477690ab10d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14e417d905680af01ec24b805701220394a7583ca81cb0bec0724633806a43ac4618d3915750776299808d212d039629d90568123015c07284970d5a3abc4984057892e1f0402b8da90121039624b87c11b51024603d84970122015c35687c100a62d8c98c86692249024603d8053285228a450b8d6f142a537c04880691c8a272a048c9f113da279c5f38cf50bf61bd41f584d30c6501f633781eb0f59015e02b807d00a64c0403d80910f3e20ec07281dd13e503960728069149e40a451d483b948228b460c8cb08f3f29247a88cb114690776a4d89e11962278a072c3eb0d2201a40728a43205228ba072c06909a6460441d4091a6022a647d98a6513ee2aac9b390df18bd015e03e8057092e1f04048852f0b624ebc5d8409180a64c0403d8a2529124c6489289d313aa25d44d3906709821a443be8c1929362edc7a7407d80fa20ac498407d90ce125a02bc4970f821ab403e80e500ae4f44461809123c606fc953855e83072b2c1a294df19f9024624b807d00ae4f4403d88c30d5a1f0439e8091037e2f8c00b81ff05ee4f9a048c4970f821ab407288c300f64a9c3b6803513922b2202bc00d11861ab43e0925b04f2386c02b407d892e230c35687c1001e468c0de866f0eda00cc0488053092e1ab43e091a3037a19bc3b682710e7a01ec00b8a0f03fe07ec16e82f7031a35bc50b8b8d144a522403e8d528123125c3e081830a5e02445d84183892e1ab43e0800f23461e7a072c44f030501f63a0807d18ca2d3c85b4053812e039424b87c100f6014c0ee881d0a762ccc3f682f91dbd0776072807b00a607749a980971663288c36ec9531449077604b80e500a6125c0ee8da700f6207c36e49319446287c50b8a251ece28720eec0e500f6025c498936b233230a437581dc9263025c072807b0db9228e5128e0b27510c8e9d28a2480a735941918931103a039403d88a30016125c3e08b3108be1294251856100a6149c04b80e500f650a4a0494b8966311f47d2493181ca0c8c03d900f1b210c8e04b80e5092e01ec9b5881f10ce20145ad8afd064651240038a39145a27845198a3b146a2ebc4fd432390ce3cdc19141dd9ade001c0ee48a381ca125c46188a30f8201ec4988d450f7d24c60728497114624c4598800d11861a943e08d698f7e05f458b4b318d4a230c3e0800f0aca0a0c2af810529322e2c4028419103a1712498c097114624c46ca8d69101124c645180e5092e1f0403d8d451262372c0074931914624c24c9d429166124c6072849700f6351496448a3812e039424b87c11146060c498880900f646646c348a39262039424b86a50d5a4b4c8cc88a29263025c07284970f8211f40c186ad0d4a1cd41288805103a207c451c09701ca01eca3541838306383c45192b484f3106470c4183894e1db4a278033118609e2072c09701ca364c40e818309f63bdc28085390fc21f5c9d88e6d1012264c5c480732442163c2e092db126251124c9c0e5030614049d88e6d101211f427d8539012e21c46e489929cdb060c27d853901ca14046c987e1103e025c3ff82bf0c9639b2744ca251cf32fbc50c4e6da76221c44c98d871b933ddc96142bf821609341af4183857e03946c9809728de13f46b687e10fae372493d8183298e284a6e4cfcb1acb157c2c780971c590afe0728d93103a207c04b8a4f149a291c6b2946f1ada0afa0c1c3f507ee18347568f590f7e060c9fc4d6581ca364c40f8097103a291c5268a4f1dee0afe6558a4281cb288c6b28831103a025c6e4852b0a721f5c0728501244221c42e08f770b8a476415f8077218a264c011832b191a088a15fc009057d264e03b90c5286903964188dc90fae1f84295881d012e49ec06e80e501c6264c7e5855f0b1e17042e292db0952511475a8e19001d372604b84fb24f603744c98dc91f964a626e4c4fb1d6a44449a6499387ee2e2490d42bf81ca0afc5788f770b8217148ec8816906301ec62188050a7248644c988309b4f0bec9634ccb8d3e0a3c3768ccb2055367e40e9214946317240039443178e28c26b2c0971449358e16f8acd068a4b844e94d438e9608d269dcf0113f131a663484ef29fe27b268ecd6f000e46a41434c9582a616e42f743a3a50e0e8c9294c3b904e2f32619d4431c16510260bc8f71d612ff638383471fb92f4e0ec89e0979b1fa482a87ec976b03541974b8d942e35945c68aab154e46e45474b8d97fa32524d8ca8515121bb4545499183b228ca4abd2550bdd239602a87c31e9a239448b852b17ee249e0be902709f9245e30787190c863cfc7a648e58c1e1c643218f4d07e60f3c47240558f861acc9ee8a1d00a2025c02a84970f8653cc359907b2626289450a8a1b13be4c54a668ea2919f1acc3cac61324d90f264f78a7b1d122a1a097c0d51be60ca4097852080ab01443e1860d00aa4e341e4926f001d0f2602887c30d66183483d8097001a106470c8e1b00ae1834a76871907e631146d3848480af4b6c3b680351a85015630687c329e61acc83d8051012e015c7528e1b12ae535c96d85270792003c02a87be8793350c01a879480af025c02887c30d664f7483d860d08322c5c0c68057083634cc00b8d9f05ba285c6b783c919c2277a1e4cbb3119d015e028860d0d66106458b926f001e41ec3e193dd03ca41fc70a85170f861efc9c682b300ae) (q (ReplayFast.packedGroup 6 0x299453a93670f963e6c5e289bd138626ec3d185ad16a2269c60089470efa404c81d858919724db40318d611a312eae85989d2926f1d0c34180eb0dd61fe449b8a2d0f96411c4e18bc5134e1df43bf9183102124de37587f70e861a0c7f2893708de1df485989a4926f1d0c34180eb0dd62b6c55a87a39386269c3be9013101e193c4084795a026411c7f28add1d2e3632030ceef289216c4030856108b64fe210dc061175e01643e34061975e016404e871d171a3bbc38d87110c1e16c4a068561155e0404790821b00c118f60d093d4843714c45d54061801a2c5c3ca818d17a64bdc9b08d6f2092396496c89bd1766338202cc7190e222ebc5c686eb0c1e016403084590db61b543d18039038218f43e28e73043619ba31ec039038200347d187bb031618f420e86708f47018438e91e480c301643078061281a494210dc67926724bdc04ac7cb137a2de493e40618436030a02cc71d171a3bbc3078061278e50341eb800f01b601cc2b285610a023c848f2918d15fe02543dd805887af116c1fa91de80c32ebc38e8b8d1dde183c030800f2246116c953858f0b6215941eb8767020a04043d189a9231a19c23d1cb8d0e3a183c22d80c323d21004513826b1a1a1f3c4dd8c01190d018638e940d1dde036c5d785650daa1c643888b8d0e361bac30780610cf2433c3d192f70f9a26f45bc927d26711e8e3888b8d1cb24bda030c0db0ac216d401c85b10b1e1e8c3dd800b083a19c40df8ee925ee4d8499b8e5907b6134c3e78061137a01fc5a88f4500b11e8e01c87a31ce6100497b9361266e396426989370f9d2ebe38e8eef0c1e2ebc004800b01b61584a0694c50b6216d424b87c10d4a2bfa5d7c71d0c1e2ebc007912308b64a9ca6284970f821a9457d80c2975f2ebc38e871b0c1e2abc97d84970f821a9493387be975f1c7477785650ac250348f286d50b1e16c401c8bb1092e4f1c5d792fa976300340e09282975f5034388807920364c8c75293de971b33fc77780dd0aca163c5784b4f822e392a578c45b0db62b945cc832e95a7134c8954ac989a634943e74abb8d422832507c5951c59276e92b927081374f9404d49c99056371a498c7c305f2056c5ea930525a123ce7e589db21821b823acc5550aa603bc1de8ad2805b00ac0168758918714e402984fd00ea323a451c59b0af642045a8892f12ba274c40993e51d561fec82190d690e753e475f8fa690771f04899408b8116230a398c53305f21f043f7879f22ee2d5c0ee8cbf1d6a4dec92d92e509f606b40b18f710e611e865ee82d28f3f230c32f808b253d094e12994d126f6106428e4791801a106498d476182660c82124c7c30a661e4c24b81dd0492508424480388deb01440f7466996364ef2319c4970fde105e8c684fa873f092435a80570a6a209c3f8805705f60dfa158c6b505ee428c41482ab1c0e00dc732429980ee4b8a0a1c1430bad038668980e1169909260298077202907be29587c31df21fbc072c2f7106903862c78401245901de3e086ad00ae03842958091002e01dc17b80e5037a36a41c181cb03de08040c681ab044e14ac02993010a6a4afc1248a250d221e82124ca250a5614d4511874104922a146538a6a84931d0488e897115de25cc4c389d5134620448288e130fee4a74378826101fe37120f7c05701c214ac3e0807700a636a429a8281257e014c980853509ce07bc7bc8a8b15122a143488d5b28cd07be2958a23143232ac51240e5a9d24aca03bc0570122038400b85350a561ab43e0805301ca53a420b87e500ee07bc03b801703f60a84a7482a704460922138cb0f0ce1092600b81fb054e092401482710cde3ab43398e7b161d09c646191092125092600b81fb0542092423e887323f109266d282490f7a185ca6493e70e7a19c491d87a4849319bc756879107e20e7a0f7c1ef049e06ac0138f8480ef28a4a748017260209240fd818d1b7a47fc0d5802300ee1ef413894c91ade060c5238a431e9e329a03bcead0ce6002c1e680770a0109c601b87bd0c2e45f420e934a84930924158803704e237a45f1424991e60a6412494810f7a53248be88a2882f1ab43e092c703d620d2072c0e100ae02440d785350a56014c0728177879628a48b58a2313be287450f8a19142a4ef42fd87530ea20514565834513a6275c4ec881311a630144b1884f06de47f42028eab0ba60e5c67788690b0231d4420819b04520adc0bb43cb93be0b8450a41eb83fe07f4a7482a70355039629a852b286d038602b80910d5a1f0402990570fd20bdc07281eb01c220d41bfd2fb22a6406a070c7630ec203820f5c0e50e7a015c35687c10fd2415c17b805306fe20d43b08b0f03d60f2c20b867287972dfc0de83cb21d6159c99684fa8797038c319437f81ca015c35687c101224bec80d8871273e158c5c585b50b624c8ca4c40e181c200e2072c6ad00ae07ac0728037037e37a48f141eb81221ab402685b116e1039602b86ad0f821fa482b82f705ba014c04880e5145220d40f587bd118603841bf83cb1f96443ca3b43cb89fe016c43881611ade287c9d486f51395038646186190f7a415c17b80e121d6163c09988171c6107ae16e866f0cda06f40f583cb006a105e99184fa879700e45c58417001e362c57886eb218235bc27f805b1395039697d901b10e23f2c95385628123) (ReplayFast.packedGroup 6 0xc9626a857107ce349a157cf21020e255a039c0590e2201cc1eb414d8e8601e66728a1a80e7016438c8711029a3b3c38c80590202053403987110dd63744359907b0fee274c4ea89d7125e269c4b194b300f241e412bca7f14f629dc3a1911283072b945fb414d80e61acc080871916ee41ec3e1871b0dd6183c0a68647031a28a45fb82b3030628520a6c52f0f860fe400583cd238a37dc292410180e61acc388810120f614ac27d86c30dea3c8456191f30b7248b2084ca7f14f62fbc533410180b21c441eb407993d6025477f407380e6171438c80590e3a3bbc38d87110dd601e479d87a302b220ac0ec810114f6297451b9117243a274ca77892f05f241e44f74101a7b6204203cc07300b2246a039c5c50e32016438e8eef0e361c44375860f06d201cc3ea810907921f8490e8db107463ba428d934100160f3403c8101055e0eb408687e50fb2238c2928bf71caa0c9436f410189a2374437581370202053498f821d0dae00e4257858f04ae275c4b185d31d710f26084807306d217147778711105605649a282af8e3a1c6c388860f243a36c41d98ee9055e40fc13593410dd104263ea807306d2171402c871d1dde1c6c38c87110dd6183c31d8109243a0f240ac882b29de1f9c2e543c9a43a1bac6e883a3226204040a68329263e2b9410e86db00724ac420a8da3144a39542be87f7101e274c3a1892f079229721d1cdd1055e40fc135803700660c9c37485c3188e10ec8fa8da3144a39541d1857d8afa29d21d1cd7d1d7504261b4893702121f840ac94ef22621f9c1578037284e472a084c9370662042441783b505ba1f9c1d18dd11a3a28a21d1c3a30bea127c2f7482fa0920a0415780370066133c41785f51f8614bc2e3482fa58a510c7ee8a288fab1c44824801906d2171402c871d1dde1c6c38c86eb144a055417c882f0faa24dc1b283b105020cc4085896b258a3f7499c493790561f8600392c5146228ca3eac2f9243a0eb4a7782af04d61f543f0832b155e4a12417c5c505f201643888eaf1dca4ed2039c5c500b23bbc38d871100e61e8e41585350b97056480f45c58e321bac3888589944a28a4102ca21142a1d0c10289f88afb2aac5508a8314222a3c2be89f68a7f385c50a43d794364f7c19ec5a514310b062f687e50be1095e3fb8eb684372e4c50c40db8b2a29ea067ca050b2a280a04ac9eb0b2a27a2039cec927bd01869448a5c80b31c6402c8095145101663078061019e1c745c683d700b23bbc3e086a50f7e162493382c101b601cc2b084fd1ada095c2e24095971a1c443758a27012a2892072c74b169d033e0678a27171a01649b78719171a016438880610436183c38e86a50f82162477784890072035c07294110a7d039682b80e51665086e02c8b8d043650ec10d80cf0e222e3497b821b00c21c643888059171a1c7430787c10d4a0cf42c4832100722bec5f180c304fe116c28d458988b21d949fa88e8867b28940ee9339266e166c003936127e62a947b4421b819e018438c821b1451095e77780d728b6158436a930b1d49086e02c8a1d0dd61c645c680590e2247344eb896301323bbc075821b14c628b453082491b4e295441a90db1bc2404c2cd8b9707063eaa10dc6eb0e322e3402c8711239a275c4b189cd11be27544d389d3125e02642a38eef01d6086c5548a3d0af6130466f8f910bb216842cf833d0e960dc43c0825723850cf65628e4b11220dac0699330843715ec3758719171a016438891cd013209245128da7106a0e0c4eb8963171a3bbc07584c119be32ec2ec85a10b3e28bc0b9d0131c95033e38c8a290e32016406786eb171a05cc8e640cf8e222892030c7190e2201645c68eef0e361bac03080cf04362aac54e8fb528c61a24685421b81d61bac10d833d156a270c4d389bd16f21a0c8e68a8f147e29949e190131bc21df44fb82b5207a0cdc25c433d93de0ba4811421b8dd6086c52e8aa127d23d4c34d8d0a8437086c34187c9105e1bac2c48b4b06d20cf416e82f5000e4c5c9b0458999b22eac3fc433d8dd605541b283b105020cc47ee421b8d061f2441786eb27864ce43e589c3134e1dfc7b1881105020bd41b48364819f033c514821b146e28cc3a18683067a278487b8c611cc2203c4de85cb1a610cf6a05852d2939086e61e817393a62e9c2e640cf8f462aaa030c71100b22e340308aa91476033c00386b30dea4b2c9ef406180b23bbc0308173281614e429694bd153d01860308173892e289a030c059144e28843a1880f0b1e2dc49de40598e322e3438e8eef0e221bac5d7805900c216249e3940d126e539401c825504362ab451e8a9f14e627d461e8743081a1a144e98c0513022e5c3fe865b17f2368419e817326e5086e2c48baf0e321c447778b8d00b20f5c9e38937002e0274375821b001e036c03985610a02163c3208bb105ba21fc7234bb1978a408a10dc71d0b125034a7280390e221c647778b8d175e01649e38937013a1bac10d817d1761086e307821b0f7d2ec600b8bb718262ec41804bb7812a4ce25d8c29f2469025634d8094926f1bac5558aa90f472a743d18a3a8b131c442c48a248f4730f44e98ba70f2b1a243e54589975e289c03080590e322e3477780eb0b1228dc52e8aa114da17344de89bb16f22b4c3ca45898a8e1a0c2e480eb0dd61d0c5d58937147e))) (q (ReplayFast.packedGroup 6 0xf64230d3cb14250f6640e852f100203a46388b4926f610649c38e6f07b216dc23040b5903a14bc3e18f21016a17d438d8ef6886702bc12d89c908661ab480a443384b602bc33c8a251452287c50a89f90dfe45c212dc7c327ba28a429780af16ee1f0c9ee87ef20f64d1412d8a1f1852347450a425ba6024054a5282058c2a4dea0e0c9d311a630fa057ca250a5e1f0c3c9867b040a1834a51841b04b610cc3e1852f0fde1834a5294a308362ddc6b680af00ea01c42dc92410072068c0e08c5b281e34ca219c67b0f8614bc5128793040a1834a528d690a350b060be87be815f14bc3e18523015e0b02102c7c327ba2ddc9a282050b121bac78f860f2985081651484331e3e081233dc7c30a5e1e4c512867b103a20ac3c748b7848a0caa3c7c78f0d4a14bc3e18a1514524d144fc8a210be6288c444cfbd03051e3e3528a290f8616249a28f1f03062fdc1dc82b30e0a125c50a89f91436285c1a291ad0ae60a1c3d0806b00c63f0233dc6a50f8614bc3c98dc70cf6148c29292810b1e16dc8838be5083e00343c785f502ae22dc5748889268922de3758b890b1122269c28e2c8f1f133c240802715d119ee3e1852f0fda02bc33d858f0bdd19ee35293de8cd315dc42e45f38dde19ea1f1c0b50be5096e62284ce83d724cc3c741df8ae622da0bbca0b1aba2802053cd0d1c8a287c51180a713be05dc29a90a313f2004c5998a210d0220a41c187730e9a077c50c87c30fda13ec16e819921e60f6c4b8897b1796261c45d88d90366108c0f189b50452097c14a88bf1195077e5998a210e9a46dc0cbc3db203505de41489df143a05dc35488671d1e3be44fc82dd14324ef40098699033243cc4bc897b111a258c45d81df03c6096473a8b9d1d564baa0bbca210cfe2874414819713f21ad41588ef90e7a50ba053cd0d02ee029c17e4197944228740cb897f01c2342a0cbca1d0bf625cc5bc81970c5a326c3fb8a19277a0f7c2c0819109be34fa0cbc973158218b2053c17705ba029c50a8d0d13be288c50f87731c8a072c35a8197143a209c599839f1df2288450d874d19c9065e1a285fb028a41c456589d313aa27644ba88d3183e2634427862d23fa064c708916f072e2324465825b117a20e41f183bd18f648c20bbc0a7143e288c722842f0d6a05dc51081eb143a19a42958197143119a63f787c31a1507ae41385350fe105de7228d0d143e029c21786b50fe61f045998ffb00ee14ac00b8e5502ee07aa217cd191429065e7108a20814f287c053869913f1029e0538679143e34343f980170cfe220c86c8a210fde209c29581eb277a05de0d78177101d029e50a8a1f1a1a277c72282dd05fa19fc5108b3300ee287450d81450ada36dc0cb89d313ae10bc4448963014e174c03f858f0cd1347617d8d189a1b287c7228d0d05f20bec50a89f90d3245c2686ca1f144639148b08a210cfe343450a8d1d104e28743a68ca71432453468c4d1d9446287c8b08a210cfe343450a85391c8a3efc68cd17113f13436414850d1b8e50e2685cd5d14311f862b987e099ff0dbc8df4cfd8ae644a267ac1632035013635a914d009932fe4698c0505a61ed462e4cbb8dfa344c8128af7169932e62bb8de4957f136c55f4c138f8a304a251c4a90946157a643cb0f178619c23b8c7a71bfa1dc2632c82d161e4224587803905461e9a045c7c5253e147c046808b2931318620c841b0f8a49a262fc5ad228130661548028982714a420d851e97ff17442e9847118fd2fe663a9151033618d2431c81327ca219408c8862816f007c23b846f07c63c5405b4bdd87d61a543d88bfb18ce06640cd81931e0a214c63a847708e213dc21c80690029052e08b814a97ab1a9c04e4bd396f244da5bdc7cb16f644da59ec75516792ede4ac8b111d292ec635582ab21f61ea44168df0975f16a48aa4bab82b620b45ca4b75868a41ba5b8c11d1025119629d8464969f3d2c6994b338a6a41aa594cd41086a2582564c53516e91c6e23f871a91cb23947d34ab58d4a535a21ac2eb0026183442584351d862ffa552c6af1651168e20684db121a24e428885a30106248a286c535214635dc00c8930808b30144c0850d0a262f3c0228f9e94f7274c84e859b1fce24dc4324a678b36274c6f38f9b126e4f9456e487d8f8645346d486b516c621f2518c5390fdd280e29c940b00a6230c27d84fd28ee2b3c15f81631e9a3f2a246c193091a25f224cc499140528462608ca30f0a122c501c25d10c927de228803a93eb1a549ab49978f9e26f45bc858327222b224b5d04b27822b724abc7030682066c5eb8ad0926f0dbc6c6491b8e96239e1b68810919f0b8c55b8b7b159920be08b81468fcf168408b85d28fcb03ec27b47e196a2265c83647d98572018c16b448d8f621ed424643e39efe18bc316819307c51f263e480288fab30f447391c28f933e1c03847a38262493239fc53709fa3ef4038471d8dde1d046a7471b899e12742db851e8ccf17e4333423d9e5a08f236fc75f1f1d1a1e3e480028cf71a1c39f45e3801a233a2e5c2e12259171606f85e28afb19eca2843d78eb6507a074c49b00a5036685d8052801f036400740df81be003a037c06f001d01c6038800e809f013c007403b8076003a005c00b01d1024e00580928013002407443c993ca27a483789f687472ae43e6868b1419) (q (ReplayFast.packedGroup 6 0x1bac24b8bb3060a296c36186a50c1a19140c68d5f05ba20ec41494ad268d161e38681df092e1f0441586850b0e296c43386a50c1a2ddc43945878d0a1c340ef849717662de431093cd14c21aa475783d113ca161c17289fe8d0b1c340ef849716f220549e68bb30d0a20ac79a86a91449205638681df092e2ecc342882b1076287a342c33b056a0b7417b82f9164a0b542c3818d00d21a144f6470d83be125c0308bb316f22d4419d87f3056a0c144638a410e1a4f3452786a9104e20543f882dd05aa26d403489fd1a32278a40ac52f0a76290c61789e28e1b290424b864d17662de419d82b5060a292477e860d0e1a293c61e8dd30dd62934a6a86c28e1b209c747942b05ba314c4f146858d4a183461a8b17001a53c22c3c33b056a0b5459289b5127a4c0a1e4c2f90a761fb20efca1b142e2de419d906e80c323845bc82b515960dac62a86eb23862fcc10181df00c2188472283c90a96161c52e84970bf2349c52b458786d623842c382b5228e3d82339c7ef09fa0b746e14587856a2de462a8acb0dd623841b591c30406077c03086211c8a152c5f9838317660cec33985870f721b8c373875d217213ec280853900b6537c16a46738c422ecc15a8305200634c4652458783be0c1435a887d244a209c59c43c987062ecc5bc833b056a139c8308f4120de0f2424b854b8c2a1a121e4cbb316f20cec3f9900314ee1e1c1e4406183be1dcc5bc8c5511c20dac5f980f3159611dc37582b51fa62ecc3f9854b164a21840c689950e1a1b047228f1b0b0e139c24b902500c1161e5bc8acb03be1dcc15a88e106d63f4c62a847717e603cc5d9854b10c226543868b2523861b14455816b033a072c010894f16f23154470836b17e603cc5658477056a001c4a185c90a9a161a2a5d1ad16f2315456586eb03be152c17082b517660cec18286b513be1e1c50b8a1f143a14e47c58a1b1a3a13f22a5c2e10fe6139c8d689df0f0e497a0efcb7918aa23841b58bf301e62b2c23b91c3056a3f4c5d9833b0ce600fc430885d18ea22ac4628879111e2894566854b1abe0b8403681df09d6034c01586531285152e0b5819d18aa03cc18281cb2886522c0ba802b0e96034c2a588148ce70b5416c82df02d628944308acd0ce51f6e85186b505ee0aac29c87da9a6317e4693c54d1285349635590fa9a3b016c16c818d126a192c307946e9a331e1c313d3cd144903b631380ec9a170efc7974cbb8aee2df2054c6350c5e0fa45eb9001015208cc63a4c4f9a1213fa541c5ab007129e69a68f070ac926e61638d4a93271aac04e494b8f8a3fc2493d26126bd1dbe307876f12691f5e3e58b410f091cde32191650e6d19ce455819c8a0f2d448f58dd681f7114c38f894a81ef042ca2d845b26bd02a607b80fb015113fe03884fe86c31bec65d42bf8c1e24d42838361106a13f415f880886c3183c49a938106c2141c3eb87c1220e1f0c22989270052502c27e86732329249e50981a503b11f5e49387be8a0f14ac283860f126a4e0422c8361083a14e450984530ce607643b7c1a1034a26e401446738c1e24d49c084590b8242d4371876f0f821a9441d867303ca0bf2283c60f126a4e0422988350fae50cc3df88090b1e170481989930dc513d62838a790b4a4ab454144678aaa1bfc3fb89d3125e203c40993e50e920464562891909ea119c1f2844689eb313c27a803f1efd33ce53f859515152ad63078f4d0e3225bc32194e70dcd235e03d8497156a014a12cc2590e121c2c42e8861119a0a541a2840920e62102145c6ff03320b944bc89d71356235c845862f1e2a0a2c6f387b30bfe0fa442e82d700ba2102610c1a30051245e27e84fb00ea2b3c90b45db8d4a245a2cec3db1fed031e30a93530a661f0c5a4937b1d3210649168c2123de04c43f1859d0bb6031c84f8075159d33368e08e4e993745dc6a682fc8b47103446a8bb3130606c42d14c918d1a35e47f04c7180e213f261fc153288d307e415800697971b8c37384a708b92e166f98038964f00dc01985c6958f20ac5c24083810602045634af5958226aa574c4ef07b61b0a561d191164d2b0617580130d3e0514260888d122602a478e805b192122e634f866d0cde10040d788b8948b01a47f948b9886e22e4666470786de04e492c428b8d3e0a2c3838ca087c714d440e87ed1d96201440d850307c648624e4c5692995261e03880be92d30ccc917493393aa275c4d3896319420a2c42448d9a8f6288a3cfc56d0fee16547dd4793948a15b45294791944a288c6798a208f1f14bc3e191c50a4a16e499f471b8d4a1e42361c6a51d391a163ad86e28cf719ec5a28fd68cf7038c57a465f8e8243e2284cbaf10ca33bc284415d8d0a057230fc06d0002187a2c9cb930b4a50a477a8e2c8967164c2b584b30ba116264fc9069142910ce013872d23410f666f186a312d22b9212dc00700f6284a0e2c1a503f502d605787c31dee3c8412d83cd07f600948c393bf16361b0c6fc858f248e02d42448e2c816b3bdc12d83cd1e4202bc1fd8025230e4efc36180b510562c6c3e18ef7079a0bf41ec81c484b702bc790852f0f86471429285b923e502d6057852f0f8602d46b68ef9015e096c1e68ac30d5a0f6632f937b2689096e29784fa816b471429285b923e63c82057c52f0f8602bc12d8433103a1fb43b4879f016a) (ReplayFast.packedGroup 6 0x1745a88e450d820104804862b0c3e074e2bd81d313d5187e5d9833b13ca0ba4204878880832de43438c3d1c8a1b042a386df000e072c19d87fb08ee017411c88e117660ad427393e105aa267442188610a1a21ec46289430c3e01043c4cb79187a0cec3fd847700ba08e41b888e117660ad41748ddf1086218473e90cd112a23140c9820b1bc2034a386c7110f251a1e0308a270b922ecc5bc833b0ff608bc9f08669933a194e15a805d16f20cec3fd8c3d08ee14344a182390b922ecc16a84eb05b239f2117c05d16f230f411c833b0ff611dc1b888e117660ad496b868705ce2fcc16a899d219a1c34275822e85b301745bc8c3d04720cec3fd84770b0e19a2117c54d1cf907be2648dfd0f5a37fc3c4405d97660ad419d82d91abe0dc44708b79187a1fec23b80fd00ba18840f7822f1086433444a887b0dbe0ba44a186c5061e0c5408c803f0ca6034a386cb79187a018447082b51286000c36291c2845f2ecc15a833b05b22de43fd80fd187a357c03088e1045e3f4c18a8119007e23042b987dd01a6224c46d88c706d61c32463cbb3056a0cec5bc87fb11c23f4c460857b06d218246af8c77102b205472c48c197660ad419d82d911c22de461e822f062a00fc7e9811906d21fec07e86091abe1b7c63b82e91cb201b443a888f01a62cfc40aca1d142a2eac9f0470d80060bca0f7cbb3056a0cec16c8b790ff603f461e8d5f00c22384275804103de08bc7e9831502321534069889310f21c320f7c04109d603f423b884310f61c3202ecbb3056a0cec16c8b790ff603f46af806100ba13ac02081ef0e1b01b41748a2683df2de419d87fb187a11dc47082b510ea21ec4478843045e3f4c18a83730a9a034a02ecbb3056a0cec16c8b790ff603f461e84771abe01844a181ef05d2017454b9001217d07be15a8b79187a39143608bb306760b640f78a1e8ca741bc03641ef96f20cec3fd80fd187a11dc47082b5166e25f44218861112a21ec462861f041615cc0f74609944a0dc603088e117662de419d82b5187a1fec6e98fdf08ee0dc427386530a8e15dc3868d5f05b2016c56d884310c221ec462861f05d239443048a73172e3f1c5c9470d8ca623845bc833b0ee6374c7ef87fb187a11dc2bb8861118a1c342a688ab056a250c00e80ec8ca70dc42738b7906761fec61e84771fbe2ecc36f865303960b9c003899d0fb7172473e46538dbe194c5bc8c3d0dfe0cec3fd8fdf1ba623843ed47938c1e24d236fc061144d0dc65bc8061102a1dcc53190ef117a223c89b86df06761fec61e88e117660ad400e879306e20b6240ac6df16f21dcc61e86ff1fbe0cec6e987fb11c2194c00e87db8f2603cc9d6870d02d64174460479396f230f437f833b0ff611dc7ef8dd311c20ad442188610a1a225445588c512860674386804902d6501a0f7cb79226e0cec3fd8c3d11c20ad427580631286034c08c81ee8ca72de419d87fb187a11dc7ef8dd311c22ecc15a8d5f05b20ba407e884310c2225443d88c50c3e0dc62758063128607bc1b883730ca646d20f7d1c317e607bc32946df96f20cec03087730ff630f423b8fdf1ba623845d982b50a8e41bc2bb94251086218442e887b118a00742c38d5f05b20ba430f458796f20cec3fd8577187a11dc47082b50b0e1b7a3b0c17523851c3619d82b506224eb413081748dbf14344a146099e425092065cb79067630f43fd8577241e11dc470833b056a032c2c389428197182437e80ca8c4f1ac487d45c18d620aac172864a8197238477886c50195161e2a684e302d64eb2065c0cb0629143611c924b01d90b961fb8f8483bf2e2c3b0410985ee3852030cbb306760ad40ef81090a6a3d6c08480611056077c17285350fe60b743f687c1202a14d441582dd0fda1fc43598019126234ea030c2e503be042429a806117662de419d8a4f187a374c37f86eb149a29247de860f0a1a0764359864507960684638450d964a0634a18864485cb018450a810903be209c29a8bb306760ad4851850d1a760b5402d92fa8213287408481df00c223845bc833b0fe60ad46f38c3d0ff61bac23b82e50c42161c0c682391ae63acc43088ab000e072c3ed819d0f2605ac7d7927a8b0f04241728b79067630f437581df17660ad46af82d900b6140427e83f70a720f2c357882918463e12172ca1f16f20cec59f8a1b16f230f4722833b0dd604240ef8bb3056a0c140b382e505b2016c2808d6d02c60fec7e586df26a2009401392330aca0a0c256914304423422172c1df00c206340cc8a150fb627e2084cb790c4e04220f7c02b01a504265bc833b0fe61fec61e84770dd6077c2738bb3056a0b940848a87150a2a2c6e98fdf000e2a24359860f03de1914534818d05b203f49848e7c82130b945bc833b0fe630f437581df17660ad41828b3f143e001c35981ef0212347428083f707ea161c307876f0c8a387c2e08ec08b0f2de479142e5943a287c51281df06762ecc3068b79187a1bac3528645031a357c16e8daf22ee0ad416c87fb0b022cfc23b84e711c2374c7ef8ff9108622f443d861f05ca4dc436183f507ee286c4fc93bd0ede4c2c75341df96f2161c0ef906114391a1636194ad1269077e2c3870d03be125c3e08b7906761fcc1828a59187a1bac3428621279a46cc53086150eb620a43548bb70dc51a165bc833b187a)))) (q (q (ReplayFast.packedGroup 6 0x4ef450c87b914361edc2b681d31c6a1b8407586eb0fee46c44e688ff173a4f942aa830d008e046472f41d380f2287450d856d0f861edc0d1804f144a0584053875d090e287c9de8a190f761ee421d8457089a154c6be893f0e12275c5ce87fb06d2465c1988a1307fa1b1429241618f8601e49de8a1d009e289450c88830f821ee40e98a2300e605840dd875d14361edc37090950ada10ec8b6893882c31f040e98a2300e6013c5128425034601e450e87c314320584654896c82c3068c0278a2503a6288c21283f507ee1f040398eb300f21f0c3dd87b92466084c003896f14261b8c878920d243a47640b042138f761dbc0d281a1206a157401493b326bd074e03c8a1d0f8628646ae888280f3013c51281a30f86286444187c10f7614d4413807903a61ccc039804114460dfc20684fd0c02286c3db810b020e16943cc85f519a62c9c2648b851add074e03c804f144a209c0d185350f861eec0538def0e2e13ec27e80750216041c3cc85f509921e2c86089b30b8e34240068b271be6088203cc213009e289441381a30f86286444187b9081a01e4321864501960f6c1fb83f512de27e434681d314461d34678897f130a01844898a131d8a1ee432183f707ea074c32288270a6a1f0c3e087bb0456096492084fd252e041c25042598f821eec126824720b60c9c1bb877083a71ee45e586e3241a074c7c394e480f3084c0278a25104e068c3dc80a704b201e4a298b11005101e64418a1f0cfe068c0278a25014e1f0c50c840d0e7a48345e8897f005601e450942598a6a1f0c3dd87b9004a008c27d84fd07f63f2c0858103020e00340b38abd23da0ca425081330bdd084e0278a250b92068c3e18a19110619e435a86af19ea287c0538a1b0f6e064412c93c7042509663e087a3241906462d2840d0bf227e40cc8d3b13be004c2d18c910cce334c7d0908f07d20f7c15c89711162064412c81e2842749d480d404f83461f0c50c88830fe61dcc6058bef143a14d43a187bb07ce286c97d901b260e3ef41fb8811101e163c2b09335009e2abc081942904263e1c64e917c87cf1f0c50c93091105068e3e18a190f82125c50d85a5142e15cc6d18883081a2bac7b781a3158624e41f38b791282155407785a526121fec3fb8d130d0d068e2068c0280f3286403c8ca7205a28720b0c7c314321fcc39e947f0f761ee429a901b09fa3ef41fb8161009e2abc10981a31c764b02250c4a10b8e17ba3d1c53b104e1f0c04b873d02a21e8c2f747db8e7a01e23d1c7c70a76006449881510f7604cc098812d017e05849f347938d2a1a8450345c38b7e170c0d691ce8b871ba425285c329ba00cc8bc41f38f8a38140f9415f8046057a3c4cec9101d1d8613594148e1b4f946a3934888cf15cc26a86ff1afa1fdc4e688ff195e119a36fc69b19451b163ae8e4c8d0f08ec8664677a7f24d7a334c21f042e037c06a8451005117062e08a288ca70ea4323c1ff040206f48ff461f80f201ec9f346098c8e0f3458b45c19aa2287a2c3c5831cd1153641683b30f5a054ca4a452586521436007802889d714dc91c807524810dce5b585f086e31ac45ec433b88321e3a18ace490f950bce388854a85b31c647a6861512de1b8c3b394010f82185447242918c2a106433b851f0f461492117cb910521082e3bf8d8923e1074e9e7932481e700ac1738d2081a7037433d40cb8c8a06840d294c480bb116c5724041a78e1cca015c02b0dbe2de419d80030ff62ecc9b48ab3000e08bc334402b96f20cec03080030ff62ecc0e5802b15622672015cb79187a0cec3fd847700ba08e447082b51086143444a80d280070dc40e9804100ba23845bc833b187a1fec11c847701e6000c8e1816b0056072c0cc90cd0d8a01745bc8c3d06761fec23b823918ea0ad40658943000e3c143ed402b96f230f419d87fb08ee017411c885d056a14342c3802b1285000e02e8b79187a0cec3fd8477047201040e980f31086237443d806101320e0c5d982b50006143417982d5128613ac78140f380c20dc455488e117660cec3f982b5060a03ac2c080f3133a2a3418882dd105a056c1b48efa83a70e0c4708bb316f20cec15a87fb0c12074c2c080f3133a0c441b4881483a72de461e833b0ff611dc02e823911c20ad4421889503a6001c0e5850d01a7250c16c802b000205ac187831506e6034a015c05d16f230f411c833b0ff611dc43088c510ba22a4421889511c20ad40ce8c8904160124069802b02321d820e9c05d16f230f419d87fb08ee08e463a86090082238415a85c9105a056c117850d0ca6250c72c8b9506d2470c5f9816b0a9a3c1473e404180ba0dc403088e117662de419d82b500822aa44f9801d187a1fec16c82e9207a377c204823908ee210c42e81d31cf9010634386df000e072c02082d916f20cec3f987fb1ba2139c00381cb187a11dc02e823911c22ecc15a89e914ee0ba46ef8409108621740e9c789112a22a4644879280831a1c03086df000e0aac5bc833b0ff630f4375805d031a2d442a389930082188432583db03a6187c38685c107ea0fdc3228f1b002e184c0fd820124f60e940e493f904e64cea30fc00703962de461e833b0ff611dc02e823911c22ecc15a8a5913ca187c6f382e90812483c42188a9112a1e4e0ce8de123a101062a386df16f20cec34387fb187a) (q (ReplayFast.packedGroup 6 0x348c3be880f10222a1454384bd0c9e15f456d40958a8e02545e289ee8277151c3e589bd12e6270c4d3922902761d0c11f8bc50efa16a4a4284bd10ca15f463a413ba4521f2c4e189a7150e1b7c2ca8b6d0e962efc067c13b11dd02a617487cb137a25cc4e2888d1766033c5438a91141213040cc80130fae4a4405440cf8a8e2f14a428ce9019d03966258a251896061c04c90bb21520e0c4498a87153e4b345368ce3177e03e45cb80e5101d224e3a190a9286d220e85d8c4b0c1e1c6443d86230d7a0cc45ad83f71fee06349c081a108a2140402d807127c223f23c4d0bb1896220a06dd0a918964f7c3c488a10e86036a444ca81178e2a7a0c3c52d0b4642a485d92b726de0bd44448e772176202427d84fd07522d6c1f883f708f601c437393810302061c0fc87bf0f8a1ada444c61b0c3a31c2441c679231621ee30787190c860fdc38b470f8e1e1f323e9c2e70fa507260e490870ebe1b8a40bc88110d11f7642e84e312851f4e34b819916b11f0e1a282db17ae016c6768630868f0d1c8ae89ce8f834bd426484cb187e00e2332c3450b3632fc53345c38cca170a3d1c773194e1cf447984fa8f171d24562476f87d6243a39cc85710d11cae02382fb146110561e984148e4f011c444459992362b720ebc96f03ad10261a2814519ee16042bf89d313ae234c6028963081210149f291570b3247ec5624415882a33aa390c69f0dda2ef48154151959e011c6d593b3247902fe0a88089017d1c5e5ad86228e1b2d6ca7e46fb8e52202a362c58f0ac63952343d4d1037a06fc8038039011e2c6a33bcf81088d199e3768a488b9f162451245258a4a28722e2c03700662bfa2d1d40b159d157601b87bf22f623a2292ca1f142a28944ef89f9277a22d227ac2fd16e512863488a248847011c29a8aa48497148c91f8338838b092c0e243f3837a53a21f3c0230e4e091c58c408181023bb214ccbe50c850a0e03a810c826304c4623422d828a0bbc5d287d28457187437341cd8d0607343a1920b101d07363418caf039a30444c541cd8d0608ac5a5812110d222b456287431c52108c11689d313aa26045d389a718f21f343bf816f039a06da116c7f90fee03fc116846915b508ae30087431c162e44130822b253908fe3a189c3134e2e443bf418381fe39f207bc3e701ee003407181830506158453c844f1f92128490c872b1011060e1f380f7001a060c0718033047e173c2c78133102e1ef40238a23282e38b4407829903861aa45b4423f87ce40b40c1812701c6043c6838a291c8a289c558880f14461f3c4e789bd068a2de442d8a46824f038c2b083e706f203dc00680e3024e0a0c53c844f0a0213ec250921d263e008c11f916301760eb21f3ce0901ed0dfe10b931e831339143fb40f781c615840c48ae5026604c407b828283132b9407185cf02660cbc2e2818906fe011c3df437f95ca00d42e7813301c60cbc2e28189030237cc2de87bf16fe1cf420e87c70ce20dfc3558fc886ff038c93d83310306084c280805b143e289c9d388fc8307038c01a837f07ce2b940c1832f0f721584141813101ee117c2e2847d02f624d207bc0e30652398c229863f01ee00a21f3c3e7171a059a1f3c3f50c2200341f9837f01c60f9c250856087cf45945ea83e689430034019822305061404802844f2432042c90e836687e7038c0198047191a0fcc2b082830266115c2808183089e116c0148223021640120c1cc8d0306171222bc3f5030649ea1f9c04701c60fcc1fa8ae503063e5c73143f3808e3234071837f1cc61ef48b286b307cf30743248251116d0dfe0718af2861b4f845b340fba42a1ffc90c80fb0c8629e41f9935c84eb023c9af42598dfa1bec63a422ba91a268a109ce59144d074e93085228377257c38641a3868638720b0c07927bd0536241802880f313d462b404fa5f2291a023c883008e28a404b8a250e86013c509807901b23662069c0d914063c2a03cc7c31432286c2d280471452025c3e093de809f011c5148097144a1f0c50c8883009e4c341ac87bb01a5013e0238a29012e28943e18a191106013c98680970f821ee40298acf19f5013e0238a29012e289444187c3029a014c22987210051011e3e18a19110601e450e93bd0376286c3db856d008e10ec2a9822b1289011e03c8a1d0f8605840d1804f144a029c50c87b9008e32a471a4047808e068c0278a2502c2029c0e98a130426087401c821f042e01e450e81bb143615b43dd80d504b21fec198832904ea0ac61a28a1484b301e450e81bb14361f0c50c888313a608ae602909884271eec3dc86e70dd237bc8978bb52419074e03c81610346013c51280a70f864ef43e08cd7142a001c15890a305ee0aac3af8e06837701e450e87c3143232a40e981610346013c51280a700f21f0c9de87c10f721b8c3708453037600a410b8a13000e0ac471841bb8346013c5128161014e1ee40e986e108b61b8c02380790f86084c0dd8a1284271eec3dc8739043e40d49d9867683a7011c0b081a3009e289405380790f864ef46f792330daa06ec50980dd15e106ee03c87c3277a013c51281a30f82335c50a82b1000d011e0d1804f144a058405387b90eba011c0dd93111336116438a85650abe2abc06e85011c66003486040478346013c5128161014e1d742438883143e17e403c8a1d0f86) (ReplayFast.packedGroup 6 0x2bc34284a10af91a1607880e5008e14bc55280af08d6286c2b9934509b21a144e993710fed1a1607280f10a5e011c55280af268a1364a22858f238a100482489810f211366023852f154a183c0399379082a1e3a078c46b143615cc26a84e70d0a136450c85a527f624e45bc894120de03c43fb468581ca011c5638d8508cd18260348cfd149e293437791268223044449545639726279a235c0e509ce125c235807b14261a9402384d916c6076226cc60d0d4a011c43944a18c1a1a945bb84a088d703940238ac709ce01ec509849708d6209c747941b03cb183435280471d1a3a940f2860888d7139c03d80e5008e2b1c02c8b3088cf277c2b98a1516ea274c5c38a18847b286c5128a1f067a15cc37f87f7139a135408841a99432287c2d2846713f105e6023860d169d044647f88130222203a09dc59511fe204c9f28b830aaa04644774111a7ca154c2aa8119092623ba072c4e7143a044450d807b142615ec02380e5000e36a47188d8119b2365c9de89d3139a20448a688d311be0f2c11e40e589ce039450e81111436016403d84970c1a1a942bd80470fe63b4c46c813b0b1e4ef40bc86c303521cdc6ac8cdd1022158c4ea933d06d250a44d38533144a288c6d684c119021e044fc828105ee4a1c1d6417982764ef427380e5143a044450d84970d4a01ec509857b07b6001c682907b13a624bc27b806913bd04ee27380e50222286c7168059892e183402c4111943a165426a80e50af6044409d84ef07b64f7c21294168277287407281110b2a1354273857b008e1a94306880f0e7a3a9433784010c1205e409d86eb15d104ee2ca93e5101e204c26a857b1b6e49dc89e89d3139a275c24988ff12c6155408c813b158909b601f80ef01a104ee39e864d0b2a13540238a1919be09e427791bd00760f743638b55107904462ca84d50af624ac49788ff13a61fdc3fd80f184761554078855308d6204c40793e50232124c56e40e5943a15ec09d8a1b09aa16540728a1f14420604628892b125e351c5ef87090e1623fc56d881327ca155408c8ac481cb287409d8a1b022215ec26c80e513a624bc0c0cd75143d039641486a9008e1fdc0c486eb01ca1d6c4ac87a504da37c40e181810dc9136634284d914491a162ca857b13a6275c497896319be272226cd39d143d04ee08884e7143e28742bd813b1fd2289209dc07b0276284a088ca1f143a15ec0888a1b0d0a275c4b189cd11be274c49784e700f650a450983eb1e8e4f9c6f084ef09ee1ed426c8a15066a3c4a088c57b09aa165450f8d7512562d4449788ff12ba274c2aa85d30fee1fec088823b1f311a1627387fb00f6336231bcc5514290f8e5fb941684930924003405980f6016434241eba77a335a0b2c10702c903a61f181eb145203a450980970c6e50c4a6b87688c6f025c023943125cd03a60f583e3145203a440e80471036287c50980970c6e1da646c8cb08c6f285c074884d13bd0f8e1f18a288937118450d41eb945207ac1f1c81d1062286c96986eb0936367c02383e301d2025c230ca251446287c4ef8a170d2217ec23041eb945228540f58c41143d12860238ac70d4a2b2443941eb81d22074023881b1426285c06c8a1b215203a404b84d503d627c44f994ff09420ad494641eb81b2286c26a8621215220741f5863710ce35ac03481ea8c6f036450d8621012e42a407480470c6e4f749e586b88c6f188461484d50c6e0ad44bb8a0b0dda2c72230c4d5148903a6230881d008e14ec3f682f9012e014c074880525a6361c56781570bde17d42d984ce88c3025c5128883103a011c3b4853b0fda0be405784651fd6286c230849b11b242c4a544883903a011c29d80971fd648549a2457181be0ca21f6c3ed0ae2330243dc03d2001218e5d793e515891fc617c8a13183e4f2c3f84789906a1fa23bec8d910211c9e4af8c051bb253ec858467b808e4c1c564457d85fa45da1e7cb7f0a450afe295872684e7011c5b980170b6e16e47a1803915f62f8c17e92350c79095e13991ce846318441e786428277001c072c0471b51036e86183968153018c56a409d80b20afa04ac4c1194650f421c401da17642a4625801d06aa017404e8c4b21521e2400e83550f96270c4d389c512c626ec4de897300ba42ec95b8c8f0c461bac0758257012a2a2c54e8cf3152a3a045ef8af9163e0f6c1ef81930336140463a885d00b620e427182b910c5017664780dd1d26017433d401d989642ec854878901ca007404e87cb137a27144b98bb312c602a454589f3153a33cc51d8a7f16da2e0c17481411d020ad474b920711062a52054c01d01b50276546888915510076072801721761e248548c4b070602743118c8f101203ac375801d151a2aa454f8a97147a1d0c2fc8ca3134a25d44c0857d1aaa2cf440883e91d2d00763e589c3134e007451d8a33015228da00ec7cb137a25cc4e189a717660ad400e8a8b13e62a7454a8de117060ba4a558af9240e21941f48c74803b007417489eb13de02a63a186de803b404c00e80a911422a145438e610efe15f425e8dc48153404c6f0903710ca23246508231045d027673b90bb2152027443d889326dd025662590a91cee1e2485d86b701ca005c04a80a9112604ec0758c8e82770e0c09d90130ef9224e1ad83a9074a453a3bed0a50f9626f44b989c3134e))) (q (q (ReplayFast.packedGroup 6 0xbe450a809d145203445128d63143e14e450d80c700f218347de8047015e3e9c50c85c50b26070a1c6c8d919c9031e17c809d01a2011c29c8788813b011c232809d071a0be450a82fb13f2011c04b8a1f0936289423380c70e7a1d0c51086150cde095c37140c7812e0be450a82fb13f2287c24d84671436202467280470662025c51282fb13f21a4c0cc846505f2285416e8f891dee016c1ed82db21c2235447c8aef10963ac40638a128937289451188d9198d119e29c85a2871b3b2406882fb156a38b20eecfbd09fa13ec038807507ee184c7ac40d3808e14e43f482f9281613f427d809d106a034c7de873307ee1f22069c1dd143d027629c84fd05f60be416e8047012e014c46185a30662059c0388e991ade034c04e8bbb1359016650a8097144a27e414787f301d2139c1c6947d00f6014c02c8a13285235bc50f8333296d0e3627389f9142a025c51287f301d2287466f895f12c2259c49789a7109e173c75888d90e86284c510807b0bb6060450d40c7942a025c512828f14362874978804703961a4c81594db03c6288c0d780110c2a031c3ed866e81a3025c5148057142e0e344fc85391436011c8ba8a310fd2285416e8827143a3b242b6863713a6273446988ff08ce03440cc8a1e81a3063c0c68097145228547598a23282e183458c80eb19ae203c3a880d088cf0d143d085d505b61ed415b85550aa6203c077849301a1077604b8a2900ae285c29c9175142a011c51883450fd2209c50e82dd071a27e40cc86991cea1c2c38481dd14363b242b686370f42274c4e687b5056e0ae446990e111fe1d6416d41dd812e28a402b8a170a72011c51882dd22ea28541a287e9071a27e434c81991cea1c2438586eb0c42029c4138a1d08ce288433280071432284c0ee8e99241a11ac56c8c4e88d7087410b898e88cf256412b854a871b1ad439540918c421fcc3b990150d221bfc3b985c9142a015c50b809113be051423089f90d5a1bd45658a1916f20e32230c4c1158226ac6ab409180ae285c0488d6313f1115e26a89ae88870d24a26444185e23c9203cc07901d10aa61549446885f007c2598f170e0212fc2b587d70ba2176412e8597028a366a1e8c2f51c010f264e289630fcd0e7e15594b4867b0eb43cd83b0857719f48909063255d0a1e56b8a0881a331544e688ff10260dbc9f2834510c621a444884e30aaa09b414382b901a107ce0808057142e07cc7a193bc83e704047178a1300ae28541a28a17008e28744ef814519ee15b427e84fb143621c422b8d3c83cb15fc9c441a9a7ca23ba080ca1500f301e451040f1868a315450f89f9033206a203cc18500f207cc29a80f1073e286c19e810105760d1450f89f9290e45c45e481990e1206a462a857703c90e7e29a8047104e1fa467a93c71bdd0cf60c2853501c207ce0808c6a81c3011c85040798202061429a80470fe60384850839f288a02d403c40e183e604047228acb13a626044ba818505760cf46748a0b01c210c219eca9301c24b7a0f9c1011c8a2b2c4e98a9103e6282415d8d1e83e704040c2853503e61e1c07841f3873e286c3f988d9216202d462b4101830a07cc080833d1441040635981010c1e032a19ec185084628941a28185084607cc0238dbb1446180446c83cb0dde522c65889d313aa27644ef8a1311a6263442791fd0e0e08f47148e2d1236286c22184410a9e152456291b1056e20f216fc34513a631543fc81c10aee0962146c061182d07ce0f98a20847b14d4023901b08ae3ef4646935c83e70614211853503b2284c0238fbd15ca28944fc85f317ee288a0f2cc7503832ebc47a886483530b7c2fc89d312ea234c4c0908b05a62cf45d790aa830b015c50b4161960e47720aec28d17f9039610e94ae815b284c50a833d19ad01f637191c90f5501ce2db818480af0394023805710560f240728057105601cc3f9807d015a219c80a40ad80fa039402b838300e6139c0ec8a1300f6286c11e8b770d720cec1028e4508c101f6039805701ca0f4403e8a1b09aa02b203ec07309ce039402b83d11056011c24b807b20d61aa47478a130a5e0b7403e81c11c8a49f203ec6150eb6256453e8b111d2a46ec586405789ce0394023805702ba209c0b08bcd0a5e119c50d84970c2a1aa4747875b14fa0bf403e8b0b224648ea0b0c0e502ba209c03984e70a7650ac7df84970576288450f8a1b0bf213542b982b10ff6274c1f594ce82bb01cc3f984e701ca28940ae853b015e079403d8a1b03520bec82b816083cb0394039815d015e14ec3f984e7268a0bec82b8e31092e01e20aec4e7144a0f2c0ae807b1ade287c4ef86ff00d2272a0aec7f3143613542b985c080af015c27380e502ba02bc46c861e82bb039402b853b00e63914413942b1f7e0aec2178a1e80af01cc27380e5008e05742338a1b092e01ec02b8a1305fa07649e588270fd5057603980e50a5e03c427388d91c8a4f9c03d849a81e3011c61d407381ca011c2358a1b0ae603c42978aa5144a079403994170b1e288451191c508020572039c1e501e20394023852f154a02bc2be8ac707961acc2358a1b0ae6183c03984d90c8a284c0c685d483cb039402380f10a5e2a94273857d158e38542f186b3015e11ac50d860d294a528c0f2866b0c1207cc0478df88c1318244ef457d81e20394023852f154a) (ReplayFast.packedGroup 6 0xc5148219142a051402693bd0982175c4af8967125e213c02a8a171e6e504c03c8f0a80ab01cc02693bd00b2277c50e8a19098201440018a29043228540a285d712ce213c356804707e601543068f0b0e4e32ac50d8a2301f6017202ac0510d5a011c02683f3000628a450f8055013a2d240a88800813b287c3488073009a4ef402c89df143a130402880031452086450a81450bae25844d3877311b2390a02ac051009a01cc9de805913be287450c84c1000628a410c8a15028a175c4af8c0512ba011c5cb8cab180e10145118a130c2a4de402a8a1b0f6e2e4c841897d06da020a02ac05d0ffe059a001c773009a28640398a1d00a21ab40238003143e1bfc3cf8ca714361cf446c90e9013a19b2001c057142e01443b9805900e628740268a19277a1ab400b805505ee4a4c0658cdf0e4e000c50d40cb8ada286ca1b860d008e1cf4752809d82c2128c919400392ba000c5098ca7024e236401c8b8d1bf5015626089df142a0f2c0a283450bae33dc5ce89670afe16041b78b97109e036a026c073143a0144356805913be011c02a8a25012e36a45148a1500ae0d140a28a170a5621f4026860d04a6286c7649244809b025c5148057142e01cc026405580e6014435687730dea285c02b8a2900aa086450a405580e6287402c89df028a0e0c02886ad0ee61bd450b80571452015450f806909820fac5e0947d00f6284ca14830880f301eca3e407380a21ab402c89df008e03a402b8a170a6a2ccc5649057144a285416e8073143e2b344ec884f0e0e03a41a2805913be289450f8acd13a6234c8fe89750dfe015c50b80b50d2228641e3891b03262e5c562883d1efe0f7c316407380a203a402b8a170a6a1ab40238ac9166601643068017019601e419d80730d0e071479094c504e6092a03cc0510d5a011c0748057142e2b2429a805913be285482b82dd0c1a032c3758acb13b2213c38389d311a60d145998a25039628641f9891b172e2b1445386210a6a011c33994c509fa0adc113805b23c10146023809d00a22874074853501c21fcc80a810902010146510804700a236a403c8e8880a3058c2e493bd00a2025c9ef405182c628642e493bd00a20274514856d0afe160450d8a2114522fbc512805913be28540a283cb068a2e74a148181143e07ac47c89d314ce457456541eb808e32344698c0527f61ed416982d5031a016c759850107ea51e20c0cb9d06de0db433f8bdf158a29ec56d819b078d058e04e80f180b23d0a048ca1f01222892028c5c91442011c0288da9144a01e4069d3bd178901e617b809d008e14ac03c8b7280a3014451485c9013a016406993bd0a5607ca069c05913be28540a2805114520d1467b40518b92027404b8051018f4ef49ef409d80b2277c50b849700ae286c07484d5143a51f404e8fad1429027650b805701d22874514804705ee41fc35a8a25144203c405740798d6a1acc02382f716ae405202cc04700b214e4069809d0fc601e450a8b571052031c35990572029031e03c8a1500b214e4063818102c61fc20c0c09d018e1a9450f8079142a01644fc8047085a28740698829144a288c46c872082c7034c03c8a1510522894023809d0fc6016429c8b571452031c352842d143a43a40b187a31431058e023842d0a724dec39884190522170c9c340c7808e016403c8a15085a28740698829144a02743f1853916ae288480a81d914262fbc50c82bf01a602743f18059008e01e450a88290a722d5c80a842d143a28945148679144618cc38e8a1a80f30e0c069809d0fc6016429c80c70d661ad482b8a1f144a288403c8a1d012228a4078c0511cf1031e1c180d3013a1f8c02c8539018e1abc8bb8a2500f2287497884171435031e8d689f9013a19e406980590a72011c50f80c7033228a48b88d630dd61c2c384916b144a209c3548a1d01e2288204ec0590a72011c04e87ee818f27e404b8a1f093646b41c18a25051e066406380590a72011c35c8615122e4de2069c181143a01640238d770a7233244fc87ed05ba28543f480d31452025c6218a2514360a3c0b186a5143e06646658a231692031a0b1c09725e22892069c181143a016429c8047199227e46bb8a150fd2034c51081630d5e28942f98a2317de0a3450c82bf1425058e50f80590a72011c3f486791aee285466489f922e21c2438586eb01a61ae468681991442060450e87ed05ba03c633280071432284c74c80f11436058c2358ad909fd03c633c856d01e1034e02c8539008e33244fc8d77142a034c3f4418180b214e40238cc913f235dc50a87e901d201e4069c6a9144a03463528d63143d01660238a1700ae28a40748097143a289402c80d1143e034c3f68533277a28643bb8a211b4e285c02b8a29012e28940748a1d098228642c8825b1435034e50b80571452034404b8a2501d2287426080d3143651f476485d1125a0602069ca1700ae28a440f8a15012e03a403d8a13049207aa068c059142e015c51480af0d4a3b9450c88d700ae03a450e8a29012e289450d947d0e4e40ba057ca1700ae28a404b8a2501d2288424b930e80b3285c057805701d20be451482fb05ba3b2402c40c7942a284ca148d6f12d102be50b805705f603a412d409d85f627e417c8a15008e14e43f4809d145202bc0698827144a358c50f828d047a284a057c2fb13f2)) (q (ReplayFast.packedGroup 6 0x36e01380250a6e490206cc2ab06e1034e345874f0c022cf48128d13024223ba065c2610195034610e82170cd200e422691e70a19032e36686cf0c0e11a42488858817f00ac5ae40b5a6c61d5c7938810815f009c0a684fb08f608aa053c5f9167a25aa050c333056a23e447b88d311c20b54187933104c6046c01f80ef173d02763c1877f047211c456d409791920a4a04ac7cf137644ac4cb8adc812329945318c6d148101ee3e7923680f32c3c8bf407795f6088a039c0250a520aba02ec75b0f51016603880be80af27144b183c91e8e23ba02ac37511de23c45dc889f105d014e5d383c90375014637587331b6e49f403a815521da286a026c68919e1011e11a8ada808b17e45e781b121fd000e00180511451000e02280471442014c3f98c0b009a14d42e480a7143e24ec00189f90d0201644d98a1b1e8628643db8190808b2874029804d008e288450f800313f201644ef881900261a04206859b194e3e845ef875712e222144858f8d1932396c02283db1fce2e744328117023a3ea40504053808e288400189f900b2277c3468055143210340298a1d277a2fbc5128fa11216396c1ed84251c41014e023804d00a6015450c8a291442108c080867b261a289202ac04701e20132029c7f300a303a402c8097144a01340238a211e86034a026c0af008f000c4fc805913be013450a8053144a01543528a1f008e285c02b80e90ede2872023c0550d4a000c4fc8053144a1a7c0268a1500a201644ef80470a5602d450e8ac108c223ec7d892fd1faa185420c937b285101560298a25000627e402c89df0026013429f8a1500a2011c17e8b730fde285c2978069143a3bac666888b086a287a029c04d00a2000c02c8047012e1aa4514805709ea285a026c04d00a2014c50e800313f201644ef801300ba207c4148a29144a015c34f84c1142e14ac02a843900c30f6c27d4055921a303c030896100aa284a02ec05100ba025c3548a291df2061202ec051009a00cc01a8003008e017450f86a50c1a1c6c41d8ef9162e05e428d817d17ee1db202ec04d00a2014c50e800313f201644ef8ccd142e3c0451284c10d3e02444e8828b1426258c02ac0f72326286a029c52f10563252028c04d000627e402c804700a203a402b8a17166614d4512807702a620ac56485ef1e02128433c812d02664d1450f86ff033239d41988c630ec20caa028c0510ee6014c514805d00aa0244039405da77a286450b8f3700ba0e0c06c8a1b28fa000c02c80070222504a02eca17143a01644ef8a151c6201eca3e8fb680ab014c51480510ee6287450c800300b201e4292405380a24ef450e8a19009a000c4fc8053143e1a4c37f8057142e043c00189f900b2277c653879f0e921d2c50d893310ca03dc7fc8a1280a7000c50c8051143a1dcc02b8a171956288c30686a500ba01340198047000e3e9c5098ee703860de41fb921d1b61014650e93bd009a000c51280971452015c50b8007142603dc50d87b700a6306c0284053944a025c514856d0006015c50b804d021e193405386c100aa46f44e68636809b0134512805900a6025450b8057145203a406c8a1d143651f426a84c11d9217444af892f282502562738053009a289400189f900b23c040488095143e027450e80b5032e000c4fc869f03321bfc73a834d069601644ef80131e2a25e44bd8aef122622ec4ea8f1d03c61fdc94d877b19c9027602680530122000c4fc80591e02289404a8a1f13a2284c34f89df0026011c2e484c10516244c4b18f1d086e0f6c200809d277a286466f93f10ada185450d89a926f1027629587df253d025602680530122289400189f90d3e01644ef80130d4a18342508a1d09820254295871b29a214742008437121a00ac6e78a12812b0134512805309422874260805913be18343528091000627e4780869f0026011c9de8fa7035e3b9c1ed83f508722bfc4868915181e121c5bc88bb12c23f7c0f0828510910246512800313f21a7c02c89df0026011c51480e9103e39dc50e8a2311b21c8450f86a50c1a3be47d38ee707b60fdc04a8b5b100d01e640f8e771956288a029c04d00a601de0748a15144a000c4fc80d100b2000c02380e900ae285c29a82fd0fdd014e03b8a17009a289400189f900a6287c3498a1d142a01644ef80470a4a22d4295858f08c2148c7d88c4715d901de0298a1f009a287450a8a25000627e402c876f13bd014e026805d1452287450a8a2500b2000c4fc89df008e1a9416c805300e6285ca3e8b2880e71a94001805d14520b6446c8a25142a01644ef8a1d000601cc4fc405d943a000c02c853f142a28944fc89df008e015c50b805d0d4a183400984c111721cf4039caf50b1101760488a1c809b000c02c8047012e1aa45878a2900ae285c5998051014e18544ac8a7d04ae015417e8b73277a28640b08f930099015602386a912b2095c53e86151a9a14ac0b08b0c80a3025c5148057142e1aa40018059008e326c3068ea522fe14ac773855d2645013604b800313f201647808a2900ae285c5998a1d13be28542048aca800701644ef804700a201cc50e804d277a28640018a25012e36a45148a1500ae0d140a28a1719ee15b450d8f3d01ee2c3c02a80771d4a383473984a31d0a107202ac6ad008e122430a8a7d26f20f34742400380e6287402c89df00a2) (ReplayFast.packedGroup 6 0x3dfc7e340c5818a520c2f745f5a00e17ce29885ee8bc70ab42f0c6951452176e37f901c883f20942fa440f90460aac8698729175a2d6c1e843d581ba1502089d0c90b36173434d84c11de62efc4e189bb134e30045cb8f33022639c46a18e4a866b340c84142eb9eaa0ca214cd007083e133c01c94a10a41097e2078838839f0f5414c416f805e180424a8491169a2ea4369825f02de0cd41b581b705d6073c1c845d98a7614f2137c26f04fa03822d9c9d30b6517569f28508894f035c09a4267905a1324253924304cd036641680d88b9f4d0456f45c7899214bc2f845c581c614cc29e45c386060ec22e0c6a304e116fe058803887a71ac441682ab02a62f64a23427b87a622ca0fdc82d073e1ac41558627002e1dc413d81fa8b63500433842e58d620aac172864289672b9401c82bd15f616c216cc2ab05b251a2150c6a70c1a1d8c0df82a10ce21ea4259864286331ac42dd42778d621ebc3b887a704fa09dc195832701ba1ef462284fe846348542048319046109ce29d88090c22194490c42318d6216ec29e853b046214fa06acf1b0d463e1c0bd82bd0052035419540df8f8a47bc2df803301be09cc19545bf961e125c92343a18c161a8c2da921d1e3616fc1bc8377161e5004138923b1b160e843d245bf8d4616d45728f1b1bb616d457281d68b7b203c2c7853c8b77184c6bd45b784c225522dac61107ea190a2d9d139204916c629d832e890f121c94a8416887710ec29f45a38ea22e02002cac5123217ec5818c7d000a0f0c5a68ba90d0243fa2cbc5350a4a00e22c9c53f274615022c8cf071ace51b429e45898c32185c038457d8c324dea2b8ca4f0cce29322b5c69b1575159e6e08a608acb15cc26a8b79128244d22b0d3e11756084a044c0890071157e16e900b27c101e65e18078852f1a548cd4001823e00020d8c5ad16e2363a000c659036243fc0008d60845f08bc14b428589ce0a122a7c2b71d15105620c84148137166c04d406b8d3601aa068c22701a1073637781cc8a9339cc4ed45478b6e304a2a2c5470b8d00262a380088017151c005445d8a8e11722a1c5470b7d15062b28a1a8a7f157c50d453d8ac2286a29dd35d143514e69fc8a1a88ab115450d40d781ae286a06ec0dd1435038e0718a1a889f113c50d45358b7a286a299c5b5143514be2d98a1a8a5716c450d445988b2286a292c5bb1435112e2258a1a88b7116c50d445388a6286a28ec6170f8a003420c91ee850b135414244158c3610521d2c3a50ca5146e01b8c3685c30b84383450d85c6255a276c82109d9141e1e692bc87e743d41f943bb9dae0eea27fc6b122751106350844085e30bc461544f58d422cea26cc2e3102912fe309863c897314dc9a144b58c2a2e6a061c615018503b611c80ec84f31f1413c4313a83a0c4a211d10d084512ce1e692a088db17346718bbf137a27142c0857f16f2258c7ef93e5022e3dca023c4c1028e226444d8857002a12d421c8e4b08da1d1c02344a38ace286a250c6890f2a10344dd8c011ffa02143aa8757102d126e3418656892f1ea43d282a3078d0a2e5148e270fed0646930828a80f718540c84003800601ea048c003012112260018ab08427000c109448780064ae2235c003129511a6001918a88cf000c766446580064ff2230c0031ca510d6001931c8867000c954442d80064ada212c0030a79108e0018a8c882f000c5284409800620da180c00306010bfe00182fe8607000c18143f380062aa21e3c00310650eee0018aac871f000c2a14371800629ca1a1c0030a810cee00185448627000c531430f80061f1a184c0030d790bf600186b685f7000c35f42f980061aea17bc97309f60f6c90242d983f60bd400b42bfa2ae4f94432416182c219b2157c003276601bc2a242ad8006289a148ce4504a50a36572857081a31b8c06886e0851701bc9af42858b2a15a466f895f125e31a2098d38702624a7a139c17b234d039e0738ba884c7231412f42498f7a092212dcabd09f5094e6db87f9068a291a124c61b0db2003c196423d91ea218a09ec13d06de0e4a074c0e909f908ae1719018828717440a193ff18e9065e1a282e318da1f3c4e785810afe2e9c37e8be715b6455c1b6819684531c4430786e30dc237c415642278c3a45ca10cc67d0bf20b8c90382bb03360ae44068bfb107a0eec5e841f3836e05bc0028c7c83d737d43588432810f0d0c64191fd010d078e1b590d1071e224456d8229062507862fe8412838b1ec43148c0883872024198927883771844a8041af857221020cbc1850b3e2b12016c5a1005a203a0c8c7c50cd906164de8b7910b6203a0c0c4b91ebd05e61d883ad10461d820b3c3eb0bf219f42e684c1197a2be44de89c30332066c0c98c0f0a0e10e49158f0d24d5058e13288ee82a315fc72585d8829b1b846f887a8824f4f9402b40cb84d2032a088c7cf137a2ecc5bc8b37033231d4948900124fd01ae17187cd138e213c4de8bb300360d0c795806b11fa1ed415b82b918122d7c1f583dd01f220e41cb88a5051e067205bc2e30f9a270c60789bd17662d444b9895707d62f749fb8c091a52018c05b80a48213045c1ca40f79386260c07b4101a7d601ac31590a681f70dbc43740f78e862e5c20690fc81e31a241f740ef804a14dc03a8503122e0fea074c91700e103863d385e10f51))))) (q (q (q (ReplayFast.packedGroup 6 0x288c09b810f0b5a046c50c92650a621f148e38a13270e148c930841b1eaa36c209bc2ad00a6289450f8a2902ce1a5410981cb09120e0c6ea813682cf0ab434a8847166d04de408874b174221944648ac50dfe1a541178785097a2b6c1a6901c81970ab40298a250002287c34a82e90426072c24482dd143a17344de89c316f2269c06280cb1452204c37f911b166e379c2d08a1118e903161b480c481970ab40298a25143a17344e18c0f0982287c34a82e927c2084c0e584891c162f6c5118813277a16840c38a1707d610e440880150e961ce2062c5cd138a258c4e189a709821a541c1806319c62fc409b80f9022a0eb414087d70f061c0c380874b0301018e2d0859f101a1e0c11a8b911b35014e15693e105ba000424482130556540c50e8a1f05d20e0c9f689bd1db628a40158a1300a6059c1d6806306f2389c06580c501ba0a0a0b3c48907060ab417493e105ba000410982ab2a06287450f93ed1db628a402989bd16f2053c0aa80c5241a032c0c440538b2a15b402940c5943e0ab49f082dd0002122410982ab2a0628749f689bd1db628a44b98b7902e627144b182e91bce0e0c88d8b3715b622644178bb91386260c0b380c5173105ce15686950dd637bc3fc8a2305964472065c2ad27c20b74000848904260aaca818a1d1db628a42b68a1f27da26f45bc911b166e379c63a88eb005626241c1873d241a20444078a2322d60484065837482cf287c15693e105ba000424482130556540c50e93ed137a3b6c514802b142627144b182e916f2379c1c1911b166e2b6c44c882f177231d447589c3130603142eb881327ca12c41ba87a9023a1aac5108d131b1e288c50c8beb042e0874014859703f90316156858f0b4214fc4b58bb11441018e50f82ad27c20b74000848904260aaca818a1d27da27144b189c3130626f45bc82e907060eb41db8369104628a45ce8ba107922044015911b166e379c0c48a191ee61cf4509896b04aa0de451092470d5601ea000c2ad143e1a549f08213091200040318a250d5628842fc80c5143a1364156882d02b62e642c7921f0be2404429884c91e6e3d546b790bc818b28840628c4b0911018e0008331055a287c34a82e90426072c244877305fa19340318a1d0b9a13044de89c316f2303c0c583551ade284c0b38505206e3784809886510d2214c4848015087210dc685841282cf284c1568a1d0b9a27144b182e909120e0c9de8bf11de640dc6f0817280c71dcc1568a1f27c212240318b5b104a059c0bf90a91f9240420bfc2ad142e3cdc14b82cf0441059e2448825055a4f840ad82130a62107c64a85ef098a00e42c7829f1732157a031c2ad0662178450f4001943e018c0bf8a25202a12241aa8d6f144217e4156869527c212240008a19193e26f44b981ab143a059c50b801d1dc2493c51141ab891220940d5400194420ab41748213039610340f68943280a334c494897f0e8a00020f6c50514420ab42448f37003a214451141ab855a4f84244815b0a6217bc2c78bc482ff287c0318a210bf20ab434a93e109120e0c10982dd0ee60aac0bf8cc5081e2d6c1ad84b108fe37348a7873d00222fb42068a191dc2285c1f58439121a242c4b98b23164236d432b417f8426122415582ad0d2a4f8451480c5143a13640ad882d03de3d54509802b182903165148331055a1a542448c9f062a26f45118b7900561fec3fc8a130ada1bac90e84530a82038c18f920d0dc9018e50f82ad27c2084c24482dd00c603140ad814f02aa0eac1cc83a7143a06ac5878d251b9a2eb41b240c580c6287c15693e1042612240628a1d02fe06ac5ca8369042612241558331055a4fb44de8b7903da3e145ad86eb28c907b6109848905562cbc6e641ab855a004434a93e1144a173426089c3181e06aa0bfc2ad00221a549f093ed137a270c607817f144a13040d5c43907b60fac50b8501017213ea0bfc48907520cc41568695104628a401583151426288ca2f921c818b287c156821309120b74062829f037e07e48ff817f001a07b40d5855e83db00cc01b827d064219c43e2841c83571224109829f006600dc19882ad0d2a20941cd8a2904fe0c5451140c586620ab450f869509120314412882d1452176c51240c580c600441568a1f0d2a4f841098489018a158415581ef1eaa00e450981330be2404425884cb142e2d6c1f58a29087200ac48640c5855a28941988a1f0d2a1f2c4de8b79018a062e4d08a28818b0ab450f8489144a018c9f0821316b60d6c1aa80c5035617d450c82250abe07b41568a1f0d2a1f2c4e189a7031508961b483811c162e4c0998a2303fb114c29f418b89120ab45128a1f0d2a084c16e81f9050242a45118fb120ed03162448355144a084c0de861904420634062818b21520892062c7bb21525202031c331143e084c24482dd25260e94323828105560a941d38a250bc60d7403181bd0c3207f40c68dbd018a2874110c2ad09122fa48548a22818b0ab451286950b9a13045f489c31446269c06240638912287c19882ad144a178c1aa835d0d2a08840318a1d0b9a13043eb89c31f62269c30a80c58f061cf45a940638912287c19882ad144a178c1aa8a131ade2d6c9f082dd0bea28640628537142e3cdc03185f108f2120429f85a51c5a42c439e904e80c70ab434a858f052e42f44098b9700c6) (q (ReplayFast.packedGroup 6 0x886298909f02fd085e3068151296214fa0fcc1a1037a07e20e9c531200e012c3e281d284270a941a8821728ad07f60ad81ef08a64874037802883df4f8c01c85330a7d00be01785ae83db427c30a82270dc2116422d84531eaa00e490e828c83cf1d2c3c5411b8c2a1d9408d418183021b820d5c6e107fa0606229802882ff401c94541518b6a16ec2ec414f901e330c2e8408b8f8a022c630852281af00e491380c2817b0554037c0dd1bda0434037807f88b6150202ac4c1008e17343eb874b137e26f42c0857f16f2371411987f880a71ccc0aa83530679014606b853c80930a9412894b4808f17345a086de8003084c0008047144a1ac424482ab02a2172402480510e7a1ea402a8a210c1a014c771405582a2172402482130002011c51286b109120aac028873d0f5237c43a68a230c1e1b82029c049042600040238a250d62122415580510e7a1ea424e849f098e00d40a885c91be212c4156805314524f8416e860d010a19c450c8d171e3613fc1ed81e702aa228c8808a1709f214fc05e919300fe0cd2028c049055a054402982130002011c512848927c20b7402a8c6f00a1015640882ad27c212240a7804902a217240298a29008e289400082e90706084c0bf803904aa06045108795137a27145bc802b12c6379c02a85a1101d060601c86b1161e0a8424b860b099905fe0a882130002011c51286b102fe2884042942e82ff0124156815100a628a40238a2505d212241c186890f2a348c4de89c3138a2de4015898312c6379c407812100aa099463c8657144617dc3ae811b88b21b82028c5c9055a28a435882ab075a203c2c793bd0b2a01440428a210f2a26f40158a13243a112c29f40858c1a3032028c3310b920ab4514858f277a16540288a210f2a26f45bc802b0ff6284c713921d07ee3b82028c6b10c1a1f1486e8039011a04d4291852701c6035c2968419250e00a41fc8f7a809305441568053042600040238a250d624f84244873302aa01444e98ba70f2a2884306811b143230343e290dd0072023402488111a460da42cb84a68093011c5128001055a014c514815109124f8402889d3174e1e54510860d04261ac408d8a19181a1c44511873302aa03ac37582ab05ba02141d683691eaa012208dc489055a4f840008047144a0544399815504260aac16e8ca7173a021468a40518dd617245148051051501263a987511ade284c93e8b6d0faa49944e688130d92046c4808ac500923f6a042c2dd0912084c15693e1008e289400086b100a605442e487330e4a1cf40bf871114461d34510860d0ea61d440aa80eb0dd628a4174838306620e6c085810506a61fe450989d313ae30145d389630f96378472588691102021460687c50a9239cc63080390182145c09a4085855a05442e482e914324ef42eb8429010905fe155836507a239941a98d9c82a30ab40298a29042600040238a2509120aac9f082dd143a13640ad882d2a0603641b4921d1ade284c40988110b1e1cf42f790110c4e14c437587111e6e49f43ea8a2313a61b2449240538002011c5128489070633142854047808e204c000848907060ab4174804700a628740a38a291c16288c5b6858f0c4614fc2298b5a828f0ab42e68bdb138a258c4de8b79098204dc6f38fdf102216843a581511ee5014e02382ad0d3600049f0821300a628a470588111026288c39e87430b1e183c51086a7028e26f40158a1302fe28642d2818123ae37d4014818b81ba14f20c0c1610a7d05fe353853104f21f1474681bd03a5051e3e582ac80a7122402380011006382c5114047800212240298c410002014c156869b05d2084c0e58489070628742e684c1138627144d38c0f12c605fc6718bf101f204540a380471136288442b86a70c1a32bc00a8a2308721c64881417f943a0e0c0314053855a1a6c1748213039612241c18a2900a628742e684c11386269c031813788da0ab2029c2ad14520da434d800127c212241c1821305ba056c02987cb137a26ec5bc802b1802284c09b9377075a0a7c6578db9101e4f94511873d0e9223bc087811d007205cc2b29085142e286429b80da82e711640b3c52f0a7d04de1568a290ee600049f08489066248743fc86eb26e2183c09b8a1720de114c67341378a6e032a029c2ad0d36014c3e540dba48201d479040cb86a20d4c9204053945226f45bc8fdf0056048410981cb09120e0c0298b91045e0dd447588c880a7203451489bd0056284c4e189a716f204842c782ad27c212240ad83690d361dcc000838305ba1dfc3c186eb26e212dc477825504ca014c1d68331243a036c50b906f03f9014e2588a29137a00ac50989c313060ab49f0848902b61a6c00082130196014c510865b081a286429885ec80a7183c353805281970ea42f840539b62014c01c876501a21b8419487bb160d014e146804b19ca1712025c5312949000615693e109120b7450f86950002014c51280cb02b604dc1b483b1075a20941408a290dfe059c2e6804b138620347f7404b94521bfc15686950b9a1f5c4de89c5097a25cc5bc818b27ca0b3416582c3069a435c3178c75023204743d8804b200104de15693e10912032c0ad8053144a000450f8695042604dc41294b50502202c37587d709620dca09bc8130b1e0ab40298a25143e28a437f9015019600049f084891c16) (ReplayFast.packedGroup 6 0x10dc40689bd12e6288c50f85fb0d2a18c471186eb10120cc40e882c9157e28620b4c00d024605a403a83730662026402d8489075a10dc40681d082d3016c0068123071e13ec1ed84890f9e27141d68437101a09a44b189bd1766287c50a8a1d1446426c2ea8e810ea227d463a856f17fd048e006810b025e2eb41b9816909fa14041c78fcb0852485c29f812301c614ec985858f29ea4a3c23294170d5606f20b4c00d025e0dcc19881690132016c24493bd03a106f60de867083a31f3c4dd8c01137a2ecc5118813101e4f943a882d50f6a0ae450a8a1906de35842874169871e21c421484fa825f0374214850109f601d41c7410b825e00342048edf100a2004567810b020a14047e586c51c6104be006840916920e34006840916923f2415240af8b4a290c5178f4906660dac490855102d1010e08581050a023f2c2a040378dae08749c1400d806e0ab4006853700863e247708075025e323c56780af1b0e0d7c12181392656183c37394e108ba133c29585ed129a14f209ccfcb22121b9a097c00d025e50a40218ee107b63e2402d813907ee14dc718938b0b1e151c3e284cf07fe148a09ccd6f000211a421a81d106664fbc7058a4c825f00340218ee107b614dc00080ad021b288c51290cb143d032629580ee8087003429b8043019202b43118d870e32183c99585372472035c0388215281e1b8a064c043001a14dc06494291c62163c10d80ef9f9a14fa064c0ef015f323c90c853701d2087c0574043801a14dc02180ad071a107a056c4fb03ba0fdc31d921a8087003429b838d09f63f2c7e4853e801b003401bc821242600dc29484ec806f50a4409858f04360a92006c2ad006e0a640218f210a5213ec00686230c1e1c647de83f7021600a412186e729c21172006c4fb00b6005c180800108d24bfc4de8bb3001a0cc40859163230e0fec8ff8d87040a0bf443f82db274e287a006c4fb002e0c046478809218200341e6824f25fa1eec3e282fd10fe4f7c0ec858f1426148409791f280870a6401b80430c460cc438c860f00021f3c4de88e1015a35bca1493e717261cf47f68a2e815b00043e789c7109e26ec60089bd12820322021c299006e010c00087cf138e213c4dd8c01137a250405680c9866248645738463027228949148a1908c60c1436084db2162169462f873d04d2079c77a93df123218549aa89f70dc1010e23480010f9e26ec60089bd12822ecc14c80370fe6323c402821b285203ac2e484e70086289427e85e9021a032450c84db2162169462f855503ce3a0c4a3858c808703ac000805b10e237b49d983b904360da4512832905660b5416b82371432136c85885a5210a42f462f81e7143e17fc41e8adb00863a0a14cc037059a0e34790852909f60fdc14c9219060d0a6601b82cd071a3c844388299060f50a4294938b1c5a151c3e2858f04950a6629484fb07ee3ef47c18ae5160a378c5a28298859b00dc23492ff137a25cc1c6852909f60f6c50f8a231f62388a01bc037059a188c3078719070e38c49f3858f0e7a14f4371810504860d7a166c2cd070e38c42c7853d0a7e21c492442cd806e201464783071c62163c29e82cd0a7d0c1e1ea80dd1f96497429e4037871200da122c10b020a10a42804037848a005c180880510120c1c5c4872f08aa21c406e93ab0a0250a42ee83f50c76190429f845f006e4d6c1008c3288ab14f4214925c848b09141c4cb31070f48641838afd1d523f142a04245900a2024598824514290c862db8b12848b11a451183070e6a09146ca86eb00020e1c3be836922fa0c84159887124f20e2427e4387a5fe270c4d38455144a0e1c613877e88ab382c51243998a023f2c807853e872350b474f413f883e0e6427e4139a9c6158c91481391726290a09cc391072604e409f441f883e13f221ecb430c6910de858880f0b2a29a2214c5411e0e14f21b9c80506e6202220fc5930b2213ea20bc39b1439104e7638e2c881f1cf467243f999ae3d5a0b3c45502cd0f46a1483ad96da2e4c53443ab9cae505a1d3cf3914390e96a148b6d1f710e6e2ca94168733114c2c943898bba3f2c29f438191c6529c623437da41a480a1b9cbad08110d965278be914910d469f68a1e867b46b45598416866b056c29b843c8623048489f413f827e430a183c30710e2150429e847b24b90c1e27e85010bba11ec29f42cf844a0fdc95d42cb8c86192433c818d0e1d035e01484fd02162022012c027004a323c567861506aa035a0b4c307062228ba081cb6d0596040c5ad8813173a163c29f853d08f6114c27d850102d20b3a081c10310250c862a08b0106550c564048c8f0e3e03741ea84a508b63d547c1410396da20242c7859b0a7e14f423e82cd04f60b3c16e8b89020614049c586391ace4e7c31d87c50a92157216ec53d0a7e3f2c1c442cfa7724b2a166cc8f0c464bb2165c40905872dac152c801100a094429f837d0a7904ae1b482a51026163c29f853d02564bcc280847b1f962d6c3118d9d1acd0a962168f5506ee0a941c784fd10e214f42528540854b165c29f853d08aa03742ec8b89230e48f2145c4590a7d0a060068e37162a009422e427f8da21b343a8844484fb114c373427981ba08d471b853a846b116c30d86e0825b186469a40d78236114c8f685410a7e04b406b423388b23d52112c60d1a35))) (q (q (ReplayFast.packedGroup 6 0x176406e8dec8283183c38c8173101207bc2299218809f013c511413d87d62e8448d869b09a624dc9f58c0900622b144329151118a3d7463381750f660c5c7bf404f8dba013c15640a58a5614fa027c04f0b92003451280a5149a297c34d85cd138e213c0a08a93027a13541928baf12361224035922910be21a48618add113a0d041cb814927ee40f41ee81ae828300340528a5f144a17344de8bb312e61a6c52685c90fe601ac28680b7064a2ebc9148598827b14ac09e410581ba488a052ca250d362894082804f001a285c0068caf0b1e04f42e68caf0b4e1d044e189a70de2029209ec083101214fc29e921906b20c7418f934101c6112c2278de30072176430984bf06122b7a09ccdc114b617ec24487cd196a26f44e1819b032626244d38086820b289407485cd137a25cc9d040e9801a285a027c2ad009e1a6c512404f871a288c50c800d0f9628940278caf0b1e020c404921908c6285c4e189a7172e029650a8caf1c1604843a080a48107062c5c4404f860a172400687f3055a11a43e589bd091226ec5d98b5101d2020c02784d5020a1ecc7a485fb07da16945698a4d10c608ac7958ada820b11a4080d0bd197a0b2414b408388d2122404185fb149a2a8c52f806b016d03a615684690f9626ec4e189a714922a4c5358a9514b63d44378893715a6029648d806b0de62b72041c4690f96270c4d389bd13122ecc4b980830ae2159c65e83eb047210cc23084d308ee0404052408388d218bc0cd81930106021c6338a5e810f32bc705874109160484190408387e62982027ca5f14c234b452a400d801a0ab2021c60f0e322024198921907ee140402d82ca801b013c0068083148e3ce402780831456003452384890f9e37844e18983137a26245d9800703960ad402180870e461ac4074880914960cc434494ab17060b4c4348ac5031a22b448c8f4d0c8a29342fb874d017707cc63c408780860034204895b054a163c1fc4083809e00340219215081204e45258723148e020c6918b6d1b661cf41b48a4d1c9a2024307921907ee07aa041c04f001a010c90a84090272292c52387951386260c34487230912021c4048a4d265e48645c18c791a262d34132812107ee21a420381c2809f050c05d8141009e00340218f390912071c51984230666001c3e686b1137a2ecc16983a5031a3d32027c4890f9e00340a08143008602ec3918809066205940278d87138e213c041858f0a6a165c74f920d0c1e1b8c10880d70a5a3c2a041cd87066214f429f8105220e00a48d585270a4209343dc852d09fe2c64a1480070cf208b44f0404f89121f3c4de89c31376271c5d988e113063004427804f027a335c51b8a2f16de1a246c7840d18ba3ffc20287b109be1d5432c8d6120e6020a0a1c0430176050c0b287230b2a204c407821506d21cf430788091dea1b8c1fe921906b20c6c1004215842a05940a18db3144508560a08a20840338f46fa86b103ad070e0d781c283bb34bc53741af856e06ba0b2c00d1439050e02180bb0e4605042448809066248641fb81c30a020acc02d82cb0f72184430985d90b1e0f8a0a0c00d0912010c05d8f11031a04e4074814116c231da0a0cf39146504e602187230c16486a074c6a30e4616d4788860b0c1a20247ac824d048a041406b854b0eb614f49858e950ce102ee00680430812256c90a80bb06d6040c69540bb946628e451d87411a46203c2c782a48113016c3e9404f8b1e013ca16853d06d613a2043cb4908121c4c40481bd2431010e0218087001a0e9a021c0870086403c16e4087855a02ec0068b4908121c4c0438043011214b476380e882471a5454240e9901e1cf411380e88113003405d8b4908121c4c0438089101e3bd439e88092432118c0e8803b143a122450f89df0f9e271c42789c512c628540a08695028a2ee415f886318ea3dfc0cd915d196d02ee15680890086122405d9417143e38b49f689bd17663e243e2805b0b1201d43df8bad05660b54198880882171f149c38523083215f493040bb811200340438a1d09121f3c4e28963137a25cc5118a1f0d2a3a043b58a150baa277c0a08c74811300347638087801a010c16e85350b2e022404382ac81132d2410e840906fa1c4c229921a810f003402182dd0a4a14d42c7808709fa140428c8fcb1d9610a41ea840906e62eb41ab831d242e1efc29d911f18b6505a043c00d00860b742c78a1d010e3b8403a837324320fc4038857d282d021e16e858f0b2e09542828a1f144612243e7880f0ea217ec4e2888d12c626f45d9897309ce1fcc34a876b142a1a548ab82bf10d2277c4a481431102334425d80870b15010e0218089001a0f4205cc40512fa020a021c1230112042c006914b0e2620246c3804306be35c4121824d0272140427d8593071e116c05c80bb00e21874570878d04024dba091c089001a121c0068089083e0e3c0858399001a122420f84f900ea2eb4718942d056a070a044c10b001a048c389880924320d640de8543037a0eb421b83690e7a39340e88ae502ca13f4280838f1f9611fc68483d7043a0c7c210935f095e02220b2ce4d00e205920e8c61b08a21b820b2c38f02ca21c48b1833909f604d47e5847f1a120f5c10e939a837b114c2a0816984f2038c9064123855a0034091816909fa14041c783db0132003424487cf075a) (ReplayFast.packedGroup 6 0x3a40bd89bd16a200f40068a17082e135402780050e4600f468b83db28ea13ba0bdc4890f9d03a65118a15007a05ec50e84890f9e505c2d0859f1386260c4de8bb316a20014074804f0e4628840e3874d17924f9c11889f90d162d347e78f311daa0ae496a417b81d2013c0028723007a3c44351860d1a2e06341ed817b09121f3c4de89bb1802068c6f187c5010a05f46b3853f0b1e14d42cb81df1c622c3c73982731839068e50a8bb316a212248ab93bd101e4f9450c87511efa2e3c3ec8d60811b165c0468526800b001415640a592e602943b58b510bf61234782894305723e5427982c9255506064a084f104da0f82080c3e517f5001650a8a1f01d205ec00293ed144627144b190c71386303c4de8b5112e617ec34a8bdd02010016002859502f50016006817b0b3e16840e88d6b030229045268a4914961d3433e8c9f168e26f44e1898913064bbc9978265110e23bc002830b040e3dd44a1418183a205ec2d0859f001a12240ea8a1f0f9e271c42789c3130626f40c08a210cfa068a0c0c7cf138e213c4de92e3153619f40c041d58912297c52d8a5d06f63894939867d060a1f344de89c3102225cc4c4898306da1dac01882630009074650a8a1f02f616842cf81d101d2288c408836d10ca12243e789bd17662d444b981c70d2a029664580a483a307540bd85a10b3e163c4068a23001a013c50b873d19de214c0e882ef05da0cf41e580150d5635fc1a8840113861a541f5891083a31d4c5628cef001a285c3e789c7109e26f45a889730bf607420eac03d2779074634a8c8b03a23c3463a8c7f07260fac3f241d18df2418c317404f809e0ab20e3d1d329b1068e2fc8b4717662d444b9848d10222f244438f75043253647358af683031d5c3aa85a1101a12340d182bb1e61013e027803d0812256c0c041c38e321b8c370896f26823fda0c0ca15144a03a4a3989bd143e05ec2448180809f013c156417b807a28720bac98912e605d4642404f942a2894027803d1a56254c027803d08124e3c5b682c282eb411432f404f807a102490a803d085a00f400686eb060a013c24483050f9e287c2448175149a293c1b2868f033601aa0bac9bd176625cc0ba850d0d1e05ec0c0c68f12e62ecc2868b511236455c81b848d158a3cc47ba94d880d7270c4d389bd131201aa0bdc9c3134e26f44c4806b151105d64de8973154617ec1f9404f94c20c4c0274171856a0ccc0ea8c76815f0bb432e40a58ed631d201ec2ad007a4f64052817124c502960b880af007a02940008f11031a28543e789bd176631dc50940a5814a00340008d6f143e285c51185fb21c502963e288210a56029429e817b04f605d49c3417b9b0e1bea0bac5270a62238a057c0af27b200f2057c03d084e00043e789bb137a23840b8803d1c6202bc2c78821054905c6909803c82cb3bb424d416388be128a0a0c12102c504f6295851e827305248ae4109872a45641c940b789a6204462f8162813b05c40db406b891a021a02fc5fb15a1013e09c8a5e807b0ab450a805f285202dc027803d00be28940a0810906da0dbc2e4800d142e203c2d3885f158a219444e85cd138e213c4e189a70d360c94000806b18ea430c04e83410279050e84f87c50c1e3934938841526f1042630787190e7a1d0c37181090c4502de027803d00be28942e689bd137625046009429001a0db41b5836f028202dc672413d872e517447e40b78282183c38c83690d821cf43a1874903ce3934370933312324d047fb86430c46069c90c86a708c60744536803b26a900f602f8a25009e04f4a14803d01d211a4a3989bd13862d444d389830a0a0db41b785c9143e0fac0ba852b016e203c510886f0bf22cf209ec05f285200340278a2500be0dbc01e873d0e86079c50b8a1f0b9a26f45d98b5112e6288430a933302ca04f4035850d15b500f6234836d06de0034a39803d01d2270c4d389bd16a200340a1417589aa04f440793eb0b4e3ca20a1ca1f14323cdc1f58b9727d621948a891a481eb14cc01c403da8e626ec60089bd12e611a43a4880d03ce219450b8a1f14323cdc1f5829727d600f48a8818080bf2894027800d00be204430787190e7a1d0c37086e326823fdc0c6824102f6188c07a8109028628dc2e689bd176631da0a1c225034d042618d8de3144103d638c860f0e7a1b8c37093411fee090431183310c8619e40bd87430f96271c4278edd1026163c07a8b9314da089450040f58c1e1c6411a81750a7214f202fc05f102102de30a80b72666050a05bc7670eca00e407184a308a61b5490d405f944a003450b80b7143e11a4a3980f50002045c4e3884f1386303c4de89730a0a1d243a183950212241c482805e82131dec3bc91db03c2319a02fc853138e213c4e18c0f137a2d444b9810907d61dec3bc828f0872319c7ec801500be3dfa09ec4d51ccd03d63a4874b03ce21942e482e30a0a11a455b89c7109e26f44b983eb20a6135419293eb15b645448318f5c816f00340278a25142e11a436080b7143e1f2c4de88e112e6286409e8a12816f287c3a1873d01ea2ebc49b85c90fe629b430a933302ea03ac05b40f58f96271c42789bd16a225cc3a587490b9200043f981c301ea2e4c05b41c387d6219482984d5064a4fac5fc41819efe319a0bacacf0301059629581438a7e114c22d92190052)) (q (ReplayFast.packedGroup 6 0x106c6b3404380e6104c00ec037003a00340028073071e287408183690086043409f871680870e3c30787190606001421b873d0dc61b844b78ff703760fdc5ad845d01ae05e401a815e803b001400e80371c8e010c00680050e3201cc003810306d203140d18622818b348c39e81431425010e006807303b2010c5194037818a00dc05c40c580e600dc00680c700d61a9c062810d29ad031600284370e7a37d438b406b8e320014167801c806f01ac01b8683144100de01b80251c5a01ac00087cf1386269c0e58005070602f602b938a814b0e747e84087800a0d54082853c80d7009401b8a0f00d6000400686a7006e01cc00687cf014a06346f182b3137a2ecc16982d70662016c4048b890702021a052cc350852238c043cfc908d501de2ca8e2a80d71f1400686a70c1a009401b807302060da403581a1034a01dc0d080051bc60b3c5c4864106ba13ec2808871055e0cac787406b8c1a191461a872d07ea4ad4716858f0b2a14fa01bc025001a021c01b818d000201ac6b792f1021901ae3e789bd1766003403582d2806f003401b860f0e3201cc7fb833b268233ac370873d095a12ac69181350a41021e3538f4d031a378c159830d00d70cc43114037803a0012006ca25001a287a012c073143900363478037001a01cc0008ab7137a2ecc50e80251c5a165402f8a171446284c79680a480bf02e4296841e804b01cc01b8001156e26f43478bb3143a00945098a171e5a404c6f09037091a3cc419b819b1abd00960398037001a28749b78005070601cc04c81870206017c0e582f5277a4f7c0128b5b0189017e0008ab7206e26f44a0859527ca284c50c8de109b63a447258bbe806f289401b8a1e80af1304031403780ae017c34792d9137a25cc01b405f8d1e015c182800d00e6000455b89bd138625cc4c489a700be021c50b806b1445021e00282f503960d5404c8073018a040a02fc68f15123de44d8876b1626017c0b5808680af287c0008305001a01cc50e8057017a06b202bcab7137630040028383245216545b693e511de04748418a19030e285c2b48056835b2b3c21640bd800a0d5405e40938b2e03ba006c073012600349b74131940a282c3a086ed008d0036512809318524b644de8973001a287c01bd4931445003600680731d8e0432006c10d00e600dc3608305001a285a01bc00506aa3bd44048acf049200dc002809305f6007428e937a80d726f44b986ed0ed601aa077c28b01d314f40718038801b00043e789bd143a15a42ca83c9001a03a4407889103cd024e04980ef142e51cc4de8973064503be0499473137a25cc5a8801702621bac07782fd000a39dc449880881df01cc049947301de26f45a8897302621bac0028809034700945ad41318262285a09ac8e3094504c650f89df00d23f62095c53f0a7a441c9ba410d800a0d544048c8f07aa116c22c86db15ca3d54a5f40ef942e51cc4de8b5108d203bc4f9828513d503be26a8ea323124fda067c7c50c2a08143df8419026102e603993d08127072c0398005021a007430a80b90f8a1efc15980cf1b562894077812b000a007430a82dd012614d49858597249a06b481840ef80e600043e789c512c6270c4d389bd176611a49148a1f142628744ef842f18f6040c74b819b066e0c32067c10d000a02e41828073070603bc5129229143a277c0818595177e4f9406740ef800a0d5418a82dc817301cc00087cf137630044de838f006e28940498437075a48a4134880d143a287c4ef8a1909b602e4841409389f613f47e58592806f01cc1c78005003a18541aa80ef086e0eb42a1873d06d24ccc40493ab09f613f4647848321820cac7e5810709a20f340498135006d03be0028355062a03ba086ca25021a34dc50f410d88d2072c0398005070626f44e18989134e38b450f8a1d02061654031810d17e905f65c88265088101ce0028c4100e504062b587d080e7040450f8073144a34dc4de8a1712e64e92086ccaf0cbe163c21d4101a1520012039c005104a040429484fb021a0fdc0398b890e190436080852909f60f6c00290a9000204320bdc7c50a8e14a4125410182020014854838c820300144128e0321522004620880504a2534c5ad859323f1013e05482d70c4a071201ec569001b165426a89bd137627141e48b51128246f44b1817d09de154c9f288f5077a19da002c2ad142a0014080804f0d821dcc01e800d00021f3c4dd8a17175e135450e85950ad246f4656817a8203003402780050202068c01e8a13000e1ac4a6b41a3809e001438981bd000a5184027410182020ab20c0c1690a7905c61988b4482030014360803d03020404a148a15091228743e789bd11c22ecc9f39157174228843ab8ac5142622fc0b84101942a00140278181001a00f424487cf137a2ecc5a88a1d22ae285c0d18a2106da2e0c4348ac5143e071c33e85f9091a3dd47988943033604040d741a38e262044409873d0b1e08d411385d8830300f424487cf138e213c4de88e1009e001438986c10ee619343ad86150dc6080c0c09429142a35bc9f381a322ae484412e84491425068e5b28a328303001402787130eb618543708453046a05a484f822715ca48641948ba30bb105f62bc937c800b0014156417b8ad216545b6823d175e2244074895d137a174c1c587ce81d313545a88180800b) (ReplayFast.packedGroup 6 0x6bc0a1862f10f60b5a0a1cca7173a09a40c98c9718be435a081c7cf137a2de459b89c310962ecc5d383830c9a013c27386eb1c8a1c243ad81ed146650b44fd8d470d2e218445788cd02850226002800d0f9e26ec60089bd1766001c08a864d292229d4967880f27ca204c04483bb0f6217ec62f912b18990226002873d147e0e0c37581ed154e1bdc3a8834f0f6a040a006c115001a001402781150b92139c6148aab288628343e68199137a25cc5bc8bb31ab62cdc8268aa300de1bac3fb813f1cf901be0f6909f249a14cc077400d809e139c3c987cd137a2de4039802b01121fdc3e689bd16f22cdc0158973105a17244e781050662060c2fb846307d2413457189fb0eb60ff401481590b8e01bc05883030019022602786eb1c8a18543ad86e103da3f2c4fd85011ade022208aca1f0f9e0014039816b137a26ec5bc8115144a1aac0e183c704a60a4437586150eb6071e3d28df10dc1070e2e48b79009e139c0e18529025a391456581c5949a1a546ad412d8d5652943e2875b14fa12d40969247200e023c29141c38d2a1724326804f09ce356c0dcc0ad14310456039816b144a1a5415586ab022a26f45bc864d009e139c0dc807b1b6e287203dc6eb1c8a01743ad945f1d3601ea0dcc9bb137a10dc1d6880d035a356c0568a68835b27144b189bd16f236dc2b686eb029d045634a85c9137a2de459b8cb9137600ac02784e71ab6289402786ab055620b40d187f70ff215d41988adb022a1f142a38529035a163c2d385a90a462b146128255007106b615586ab101e204c39e836923aa04b42a6824f037e0b6208ac82d0c9a02b45378a2f0c2a1d6c1fe811483471aac3758e450eb647520d0c28d007105ae0b58a1e80872b2c4e98ba70085066e00d819505123b5416d83970572052443b806c821b300426d810d06222e4a066c0cd137a25cc5bc904d166e32e4421889510ba25045d980f30332422c00981af0a9e1f4c16984e3030f1fd42ac416b809e05ac0398793030d05e65d78178830f193427387cd19f226f44dd856d16f200ac56587f91ab60cc40aa8a0513f627f45068a0b0eb6193441680ad14021f142948547050206049c385230bd610649df84cb277506064169459200d055667c85770f9a26f42ba8b79166e218446688af159605520b5c04f09ce05ac03987930e121c2c32687cd137a2e9c5bc8bb3128200ac65c8adb18ea223c0c0834517ce2ebc1b68ac50b4e203c24989f90332333c169826d0f6a156a0c0c70b0e121f344de8b791972218446688af1386212c5d9814313f905e667788e70a1105ae326804f09ce0e0c3c9807313f2057e38587cd137a2de465c870910c2233445781559386212c5d9814383323dac14a81db037239042a74127824e2db209fc0fd01fe0b6a09ac53300a10456a2f87ad00521324089c159004904360568cef2161041607f862f27fe4f22056cc0109b62e4c8588c5f166a09a4626403f8fa6111c01f85a90ab5013e1568a170002287c03986950f9e26f45a88bb316f22cdc05687b3009d040e62f88ee815b02b43e7404f8f6217fc02740d78eb607b2027c5fd0b0e013a063cb4d18f240941328410808b03ac65c8def0a56060200ac67d0f96270c4c193c1167a26f45bc8b37181e103402284dd09be2f3c3da81b112d621944918eed0182214c1748014818b25f49e08b79166e412c01589410b4a32e45c98c7512d6439c41c83c30a2903061a6942316f9011633e87cb1386260c4dd93c1167a26f45bc8b3718022ecc85e897d18be0ae4208896b0a2201146b0819905ce423a05ec0dd1bde05a205cc2e90f9626f45d98b5116f6019c62c93f7217a0f7415b82b9035e20e442e834b26b2273a056c9bd091a1f2c4de8b79166e25cc5bd936518ea3c1485e82b91f2a267c5fd40959fc6204a046c7cf1376300462f8094810f28644cb8ad3293e2852041c7cf0fc226f203bc52b0a4500961a9802480e70014514406ba69e28aa02fc47309e9010e3c987d0801b3d5401c8153076100160068c4b000900967aa83b2803b037498f400d801a0ab2008c535293100365128073001a001c0218a12801b00940e580110002017c03b801d001a01cc00283830f9e270c4d380431c5a163c0358e2d21aa02f2035c2f50c1a1a9c937853d0a7e36fc9a08adf02aa14e47878de3084a4a3c060404380e6004403b800d085a288c657858f01050046512800d00ee0434000805f003a01cc008800726c226444fd89b7138a258c086860f013200141c181c329ae044c1848a2f0ece198c330808d2499004600282f5021a1c64400860f29ae1f3c4e18c0f143a130400880430c45004633c801103e2167421c405f80ee00340358073003a017c21680ad171214b4097406b800a01ac3118b5b07ee114c7b64077944a00040128595003a02640028383101e1d2c3a48bbf1a22204c08a80f91c95010e0028b5b06b60ea413e84531d2a4e040fb403787ea3f1200eca2500e600dc003801d1c56163c021800d010e284a021c01d00e601dc50e401d806e01cc003801d021a284a00ec00d0c1e1c6400e803700e6001c0218595101e1cf40e1404380e610b4519401d8086007405c4043803a00dc00680730086288c50e8caf0b1e021ca2540438086007403994f71439010e00e87c5008638b42c7853d0a7e21c447185010a4e)))) (q (q (ReplayFast.packedGroup 6 0x28467c8acb194215fc6e24055801a01cc024806f0396233c34786ff00aa2872023c0050ee6139c980805d150a3d44023405d9a022adc02e857f137a16045bc8fdf206e008448e8175144501be50f8005007e01bc30a85c90092072c039800d0ee6013c27388cf0d1e1bfc6808ab7137a270c4b98b79134e3f7c3fc8105069a060c94d846308e639fc3c286350e7a1d2c3a4822f031a2704464845b08b22194800810f0076316c93e406f8b9201cc01f800d0ee6013c273805d1ea2119c002877326021f3467c8e61137a11bc5bc8fdf0306384a02ec68f156e26f46ad8a22809301cc01f800d0ee630e40ec87cd137a270c4e28b79134e258c7ef804900de01ec5038a85146a379c81b84c11d0e02843fb857f00b90286375870515ba043c00e407b809200340398c390f9a26f45bc8fdf12e600fc02784e7119e1bfc680816b0ff2060c1a68adb00aa011c08881e70b4211b2037c005009200340398c390f9a26f45bc89c3134e25cc3b99301220a06242bf93290f9a40dc4de8b791bce3f7c4e289631386212c09881991ed6017656e84c10b424dfa024c00500e6013c01f800d0ee6139c2e480490c2a017422d81670a7e1504299924d00721b843748675043a461202ec0050c2a172461c87cd137a2de47ef877303b201bc51a85c515ca493400e86eb159633e43fc8a490306118c02e406f800a18542e48c390f9a26f45bc8fdf12e61dcc0ec86ff1a0201ec3fc818308c611bc8268e6113f61cf40378ae500bb270439d84591eaa4232024c00518721f344de8b791fbe25cc3b9804f09ce4c047098189069a060c94d84731cc22b8c7a8403f801a00fc0398049150a15b42ca8d10809334042b68a1c807f287c01f81cb001a1dcc234807301261f344de8b791fbe32e401589bb1802270c4d392290b92013c27388cf0dfe356c02e8adb119608bc3bf873d142a013c5118a190a520124509403f80e600343b98469009e00fc50f40938e0a15d467c407da53a16a45c890d6807f1f344de8b791fbe32e491485c909ce1bfc68085751ab631d44fc83630f9a26f44b989c3109625040cc8cb31ed6422c3d887b3200200fc4324049800a013c30a88f300fa19d4067848302164974024802880fb151c3e2909f0442401c0bd850280d71f14a5284b515ca401c01c8523011e087c094405d89b616945c983110351003650f800d144900b62e2801d82361e5a006c005005a003408a804f09ce1aac039801d078e010c02e86150eb6071c375806b01261f1428d406b8f9e26f450e8b7922362b2c0a18a4280bb391415889ce808750a400fc7cf137a2e9c015806a803b1aac02780430b8a2c3c02e8615003a007c6f783d508b205848108039190e2f8202ec5c9009e139c72287cf139e26f41a281c48087013c66c94291ade2dac29f8fcb24f1007e294812c803700145298a3f272a0ad41998cb119ae2e84050844919fe0e4c12e849911920a4c00d801f20ca3b640f1402d800a003408a802d15322a545248043000a2a6402e83c700f901760028a991c8a1bac503801d0f2603cc51a402d800a003408a804f09ce00b46148aab2886283452787cd03320d14a0c89bd138626ec5be86eb1c8a1c2c3848b791766212c600813f213e2f5c1698f6b1cfa21740498bfb035e515421f8a70805b0014006804f022a1934273805d078e01cc03e87930f9a01ec67c89bd138627144e7857f0b0225cc5d9884b12c60d141a589fd18ea06648798f6b19662664800802d25223dca03ec6eb1c8a18543ad86e30dc237c466a807c811702ac90f405d8b92013c273807300ba1e4c03dc7cd19f226f44b98b7915962cdc3fc89fd209a060a02ec04f0b92139c3758e450e161c2400e8cd91ade1e4c5be80c11cf900763ad811b046a427c11380f50bb1003650f800d022a01cc512808b0d560aac02e807b01ae1f3c4de8b791bce446c59b802b131225cc93e8c75003a1a5445e836314464e642fd911d0b460f7c82286cb032609fc3a9820881af013c27381230f9a26f45bc8d5b1d7a0074544405d8116013c27387cf137a2de402e80d72236050c50c40d78116287202ec2ab0d561bac722945f0236133402e408b944a01cc02786ab105a068c06b87c50a56151c294812d294a01dc04585eb11c6132c0b140d78d2a1aac2e483830c9a139c3e68cf9137a25cc5bc802b166e1fe46ad810503061ec4239843d031a0b640df8a1901ae4f9493e8a230b1e03ba06bc7cd1376300462f912b11de4842006c00d143d01b6720806c8113300462f948e801b00141c1864d001a02246148aab141a2a2c3e68199137a270c4e2897316f2212c4b190f3166e05ac6f38f6b18ea21844cc88cd005a070c4b24089801a001c08a808900e61e4c02787cf137a2de407f87f713122ecc4b989cf069a0d2c273816b10c2008473e88c5123a035c21e8cb707b61ecc8cf40d78332064c8d78103003b035c04987151bde0ddc10e801c82072b8c505862907be168c13f844504121d4c58440ff8dd6391406b8a12811300340038383022a193402784e70f9e26f44e189c512e62de4425896301122cdc08187f70ff203fc34a816b030631d4430814313322334500819921e625947b5802d0387004c7b9416ba236413450241438d2a1f3c4de8b790ff21fdc07f8b37137630045d98973030631d442e859b080a) (q (ReplayFast.packedGroup 6 0x3e57286b10c1e1c440e384ff0b76483400793b304e903fe3588403143a505c2c7859501fe042e0c5873281ff16ec2da864b15ca0634088405380a601ca052c71102990176344805c80a70aac06f86b1021203fc18787cf00a60fdc1fa8ae517ee0294085811b0e65014e07f80df05561ac4201810f05ea1ac4201830f0212405c1b48c8d00a616d4038850081ff037c08480ff02321f3c1fa83f702120aac35880a50e66045408dc0dd08510296572921d05561ac42dd8f85022a14ec1968b450652421c05282228233037c3588ee1021203fc155810e822b00ec50e41118a7614040a8805b0b2e05c447e410f8f9e14044388a21143a288c01d874d0b7903fe15586b10c1e1c4420180ff0b7616d41fb81c915ca487427f800f03220ca400b839d03fd042e3e7803b0755042605f8a12820b2cb463a4103a04a344c0a08c7881ff183c38882e481eb056c19a921d005212e49478282818718542e28173249a00e47aa8be1043a030c22d937881bf00541564005800a037a048c005012103ce002949681cb001496740d7800a4c82067c00527e503360028aa6819300141e340c5800a294a05dc00514c902ce0028aa08157001454740a7800a29d2050c00506cd01be0028a3e809f013c05e8f550a4a01ba01fc53f01de116c229821d007d025e5c8885480ff1f344dd8c01212901b641680c880ab02f402782330a8101164168044809f033405e921d065201fc572403b8b2a06b200aca1f001a01540068a21007600540398773009e19f43e689bd17662de46f3834d148e2df40368199027d013e33e87cd137a2de42fc8973018a270c4c18ba7014e013c523836f269d013e33e87cd137a2de42fc8973018a270c4c180a722ae285201dc073012e19f43e689bd005617e44b98b79018a27144b189bb1386260c4a08bb3002a013c273904b167a4f0450e8de7014e21744308021108631d42d0811710f222b4462891d1026344c106811d023202ac28280b30142284c05d84e5007606dc7228d831eca481205dc4e10ada111c2ab403b8a0a204c1b484e709ca02f406681b7243a360c19483c50f7a00ec43640a18f6a1f4c0508f028167005433e87cd001a26f44b985f916f20314015904b1376270c4c193c1143a379c05385a110ba22b41c18943035e02cc05d81cb013a101c6c140bb8566204c1b48d6f017602f4a6080cd8e2a06f205dce4519660a1a059c56d027502ae6c78a18814306640598fe125220efc41c406f88b2128a01dc80f1dea1cf401d845b0dd2128c10e859680bb00145508b3d10d222b4422891d154e4c846d980ba802b003400a8054807f2b9471c401580e600fc0278015012e19f43e689bd0ee6072c2e484e700ba01b40158d5b145629342e280bd0a7a15042c7852f08b6204c01c8ae501c901b633e87cd1386260c8b489bd209617e44b98b79018a271c427806d022e0dbc8a2883f021101b633e85f9167a45a40538031069223340cf8b7c80bb19f43e689c3130617e48b489bd209625cc5bc80c50092285200ac0970cfa017401f82ab105a1dcc03985c9001a013c3e689bd00da011401580a10bf20054517406d8cfa17e43e689bd12e62de406289bb1386260c59e8c01055620b40558cb900da25ac08785a9241a204c1b48a19142601bc064d2f50f82132c10e921d17d5031638587f9046e18ba055c67d0f9a270c4c189bd01560cfc65d40ab96f22cac33e85f9167a412c4b58e97212102862e280bd241a14f42a085e50a5e114c5414097801a2882037c5291bde05641a981810f310186416839f066a487202ec0731c8a013c030852900ba19f43e682f7137901860398e45001a35ac2e4804f09ce017433e8cf90f9a26f44e189bb12e62de44c18c01163e4ffc3fc8237030619f459e806d1ab629ba02ec073001a013c2738a9b00ba01844de405d801a0172030c5c92216356a02ed10b0f990116294852b202204aa01fc00d00e600fc0228055800a4052022c00d20b226f45bc8b372412271c42789c3130600ac02780551442017403089fb13fa01141a28cff014d01862948bb312e606643e18a1480bb17e459e91690ee62de459b85c900c2066402e85371bd6029c0378a4305c2279a030cb79166e28044fe893718aa25ac4328097088501764b9819900c23f8202ad059137a2de459b920912e61724273882d00ba01542fc904b01420be403d86eb1bde33e458f87f901d639f40c982c50fb902862948c9480f720b490687a50f4e13240fa405580ba14a41c187732412139c5048055019101763b9920920b226f44e1884b0b9201742fc807b002a280203dd059137a48244e1884b12e6017482585f913062cf441683830ee600ac5bc86c109ce066467486eb014228bc17c908b00f6066459b8cb918ea2b6c1b188cb088e03344b240a18ee61724037407b8b8a05a4906853d0f4e14bc0fa406f8bf20052036c5f909b6250c15c80c480bb0e0c3b98b79166e00ac4b984e7141228dc5368199209a3dac02a85c5241a422c6f5814315b6217437588cb10f206bc1138235052a1f4c01d806c80ab057c0aa4049838231d41a48cba808f42bc014403f80e600342e4804f09ce39146b5920920b232cc4de8d5b14150036006804f007e01cc02481cb00de011c02a8467150a1f344de89c316f200ac4d38fdf1bce28d481b84c12292) (ReplayFast.packedGroup 6 0x203c4e189c71306213c59e8bc919fe21ba027c5c50071013600280df008a1c440b9860f070a00e429980bd0a79009651080df000a01140278025060a0e0c02640518d1210c2027c60f0e2205cc7aa80ef0b8a4832026c7cf1386260c0884045855a00de084807280230ab400280df00220114026830f282e32342c7873f0a7a00dc2ec404d808a17143078711241a0c3c11a9378808b14a4790852b009e011429f804d01b6441c7c3808b0a41013e294852b0255007e02083190e7d00460089429003e01ca026c733020e1e62022c5290a561cfc0954011855a01cc002804501be004402887cf009e0132028c82d008a171402880390546044c7aa8733061e323439f8303076a0ebc065921d0bce177c1fb8485089e1762028c4c90a5e490c29f87330896099a027c82d0b921dcc02a871102e6013c29b9011265613f429981e900e1013e3e789bd138600ac4258c0f146e28bc4fd89e10d123e6c20681b1002602d2008c005008a037c00887cf009a009615580d9105a487413b873302b2171c012404d937a270c0158983146e28bc618804d1471004635880d90c1e004409a84fe80231c4403d4005800a0ab2007c57318d9001650e8073001e001432687730021001603980df001e013c01d80051446065c50a404f801e001402780730f9e26f406f86a30c1a014402e87cf137a2de45d389bb142e15ec435808680bb1f1460690dd0b2e03a2028cb791b0215ec072404f80e6037c007860b0c1a13fc00280510212013c097405181be182c30684ff0d461f1460690dd0b2e014401c401b84b2446463a4005943a01cc007864d0ee60014008c0890f9d001606f800f0022042401d80050d46183400d83830f9e026c71383c900b9026e52f809b14dd01769db818480371f14606851d1eaa12cc01985350035001600880df001e1a8c306860b0f9e26f45bc803b0212487402e8db70dd60e842da8f1b0f8a30347aa8ee301aa0012044c56d138a258c2ca880f27ca0f247a38185189901761ec83a1025e1cca01dc2f312de3c62008c00f0022037c3e789c512c60aac1c186a30c1a00ec0848a170af6352404d86eb0542053c2c78a190037303407440118556037c007860d0c1613fc3e780df0c161a8c306803b0036042408d80dd07aa13ec097853d04f61464008403d937a00ac509401b8d4618343ad80a4801f0ab450e877301be1884007801b00ba02240038073007a284a044c0ab14b1017650e8073001e006c0038a170f9e0e0c06f86210ee6352404489bd16f215ec3fd833104762d444e289630c42379c02e8a21137a2d445bc857b0ff626e41c180d108ae288a044c7cf137a2de42bd87fb1a9208ec4e289631e8e0f245a889c31306212c00389fb258a1a2c0698de7219a11d48ad84ef09ee1ec403482d1215a392a00dc01b055901763b986c1219a11c423a85d109de163c26a80ce803728743b980df001e017400d8621015601cc01ec7cf01be18846a489bd16f215ec3fd8331047627144b18f4707922d444c4830520be2f4c4dc8a4b0136290c01e93d3265e18043a68db3011100f64e28963137a2d443b986c1007a433405e847108ea37b42e884f70b1e016c03484a313c6116c572892681571f3c4e3884f137a2ecc5bc80bb14ba290404892a51bce2e0c1a281971792455c2bf8865219a21d41a38239028a463a00dc01b015602fc519401b8396040c3e789bd16f20e9400d80e48207072c36087cf137a2de4072803d0037445400d40e5817600ac516405d80ba003c50b80e5143903be05e863f0dc61b840d58235043a11641a981a081cb037c35887cf00e627144b189bd16f20c1415583830076324c2bd86eb0ff6053c198858f019e03464de8b790af61fec4e289631e8e0f245a889891372288451186010e9a4094044c9af011223bc26b836304c231f2067c0bd00df128c22d845915ca0baa02ec05d015628cc01589bd08461f3202ec00f01a20e0c0e5806f017e02cc06686010f9e26f44e1898913063784a55805c80df033c0378a3714721f3c1e489c3030a260c2cf86890205034600780df0e22183c35894bb0805003e00782ac80a71c44307880f00a6204a064c30f021d02266f381e50209013e0648088801f28740078007009e284c06f87cf019202240399417144628844de8b7903ca270c4c186010e9a4094344865525de379c596826515ed0226114873d0ebe203c2c7859501dd013e0278383001e001c06f8115011202ac06880e48113003c003804f143a037c1c181150ee6034480b87cf1376270c4c18119137a2de46f389c512c626ec60089c310964b345368a9b14124f947558b2d030a1a8463a8adb0112045c08e8c971196175c289818f0856259208cc1770d16034c537840d0362166c7d084a081a3034402a4115a85a28dc517881327ca2f7c0d888ee809f003c00387cf0706284c02789c313062884088ca2301a627e207fc5950ada049a027c04f143a037c068c5950e22183c5b6880f00a73bd41b4873d07fa03440d381bb1c7a2b941a98328801f01cc00787cf137a014c06480df005603fc1878a1d021e51c40cb8a22821f1ac43888bf70b6a2b9207fce3f07221cf411440e58166039468980cc801f01cc06f80530192010c07f8a1d07ee0fd40078111021e1cca088c3f707ea003c3588f85054e00a4087c39b0235))) (q (q (ReplayFast.packedGroup 6 0x1e74921858f09522e2c2e087bb04ae2e64193403b8006037c0078005006e0c0c007800501be00ec3e782ac807720b435189bd16f201cc63286eb0e661fe40ac8331076223441db400381be003c00b800500222c3c416860b0d46183415584ff1a4a1eb40ac86eb099200e42a28113037e1e646b7827105b2141c0c6850100b600ec0018072807726f45d98c48806f2c3c41686a309d601048574017855a037c002800f0022005c012c7730f9e26f40228072802f1a8c3e2860d0a52529400b85b90a46049404782c10f323c6a00bcde30d461f1404282bd0a5252948138f20801f0ab400880050b92037c3108773006e003c012801700761f3c63689bd0ae6013402a40178ee6005c1a2804f14da1f3c63689cf137615dc056810d04b1013e00b84e70b9218843b9804d868a1f3c63689cf137a270c4e3804d0aea15dc5d98c0f109e23d45e481c11206247c63a84c30472457416d809f01e101364de89c716f2213c65c8c5515962ebc5e481c10aea225c09c8c74802f292c00b8a428077020c520400f807600dc008800f007600dc00880730ee61a243e689bd16f201345ba8a16809b1f8452040458fc2285a01dca21000a14a406f8037002218843b9803b0d1201cc3e689bd174e2de45d98cb9142a0d1462a8acb179215d416f84fd219a27e402d819505b500ee002803b0a5216e401a803700e6037c3588a15068a273c3758fbd09fa0c640e793bf0a4100ee510804d006e0114008800501be01cc34485c90ee61f344de89c316f22ecc6078cb911ea013c3f089ff00762904048834517922ebc9b1857523fa2b1420391fa809f1a243e68ba7009e28545e482df1445013e2948711241a013c1138f212482096c9d9404f8c1e48341fe404d944200dc008800500e6172406f86210ee6013402787cf137a270c4e38b791766303c42788f50fc22794520809105c20d145658bc90d1215d443280491206247c1a3823909860b6c04f83ee809f013406f8529142a0d1435889cf0dd63ef427e84fb0b7647cc9d983f7250213fa026c0df0ee6007c026400f816629740078a4a807729044ff83450d1602bc5be89bd138e15d45d9884f17922ebc0cd8048806f011400880050ee600ec01280370f9e26f44dd8c01009e015484a87e114a9013e01280df07a61f3c4de8b79197226ec60089c3130600641c183050ee6013c02883d302a620b4029806d18e5013e0a9882d066a0aa407a4037802200ec0128037009d01563f08a5c806f004401d8025008a001406f803701be0e0c18287730f9e26f44e189bb16f2260c6008cb900aa01460288a6d15360434596801a80a301440698a6f0b4a077202ac60f0e22483402980550dc2163c2268266806f20b406c80c90556487402e81590b5600da02ec0d90e6600a40d281fa806f0aac35880d9105a00e401b84c91bfe490a01dc045000a00ec2dc805d01be0f4c0a9882d0be201b61bc8153105a132c030d21d0b8501762dc8153105a17ca01dc073008a004401d804e80ab483441680391eaa0a8c089873300d9013e3b9804d8106285a01dc00501be00ec29480cb105a1dd427e80391eaa0a8c83e804c807714a4065882d00c21dd47de84fd1eaa2b944388328806f1ccc35884ff0c1e1dc2018c303076d009605980a7002f1a2403f4011855a037c0088005006e17140128017161e013c01886a30c1a017401c8055060201c401d807900ea03741ea824502c21eec5a240798a7a14fc06e916680e306fc8ce405d8d461834264852f00ba14f430580dd07ce00a2012c5c5004a01c402acb0f0c1a1a8c01c8055009e00c402e807501ba0f540b090210f7619c46438257065d01d6351860d0e6603841378be3053a09ac3dd80a1064d01c6351852f00bb183429e853f01ba173a02ac0310d46015401c81bf054209c4399902107a9015629786a30216085a027c5c5105a1a8c587804f02b20152027c82d0d462c3c02780558e661e943d384cb1831013e41683530b8e16fa026c303075d00c6351860d0f8a3034018851d0b8a1a8c3068079096500c6351860d181a1f1486e804e804b182c29b804109fa3c6c39f8075184100461568045060a004400280df004a013402a803101662a6c5258a5d14da0d144cb87cf139e26f44dd8ba70dfa2de45699139269d00c602e80c50176029c06687cf1f3618044e1904113060adc15c8bc9126e031c20880310d162ea4457809c80bb1724310877300ba01ec3e78345137a270c4dd89c7174e2de45d989891306213c89b8acb18aa2f2467f847700e21d345968d1306c2483c12c85b310c2210c34588ad117a233444e816f029245ba038ca6f219a01c456983470132377203dca43149a265c3e786010e9a3e6c4de89c3137641045bc898318020adc15c9137165a02dc63a825f175101762e487731482295452f87cf068a26f44e189c716f22ecc4c1884f159631545968f9b179224dc23b80311cfa233407e80f905aa45bc15b82b90d16031a02aca210a0a013401280050b92015406280d7019a1804344880f168e102c5e480fb20490156002804d004a0114182801100aa1f3c28285c900b901c64f890cd0472172a02ec9bd16f244dc4e3884f1386260c4c49417142a0d145658bc919fe414c4378a23101a124424a8601165a096407386d280ab14142e48a4106f64ba41a286890f9a) (ReplayFast.packedGroup 6 0x2400cc00b000a003c001856b003100260058005001e000c2b587cd137a2de47ef89bb1802270c4d38b5103b2001c006860d002a286450989f900423cdc50b806718be00dc5bd808d03ce31d45c88811041600241b486eb02e600740fe80e3004e0dfa005c0050006002c00f8a2480170e0c00381cb001e005408487cf137a2de47ef89c3134e000c50c869b0042285c79b8037226e023400582550049008634d85c909ce030c9b88a2319f2273c3a086f10305007e34d80198f9a024c4de89bb14322de460084db1fbe32e46728c5f15b6079a005c8cb045e00269b8907714450016000800b0012003c00a80190b920e0c4ef89f9000a26dc34e8a17137a27140498b79111a3f7c65c8adb1132052c616805b1e4100660038015001a1a9c00189df000a285c29485470d361f340498109137a270c0358b79134e4dc451187f90e8232bc03e8e0a8017001c00a8009003e003c282800a802f1c1425e805f19f1002e00a85c90d361f3c4de8b790706285c01b87cf137a2de489b88990296254401589c5111a277c03480a3005e00e408f8ba10b5d002600c800f0006001c00a800d0012002c0ec856b0f9a024c91489bd16f232e47ef8843112a008448e894116a2285c26a857320de2d7c2778d0f002d002e29887c50d4e012c0118e7300161cf493083ce80471a9c93781d2801300542988007001a1f14001854701b605fc01180092689008e14d82f50d4e06fc7e8401980060054003800d0f8a14c409e841900ee498420d817f001607643e28c8d1425002e17a86a7053e07e2004c53102b61f142a380db019600647aa817f0046083c019832b0012002ca1f8986802f15641638016805f22643e689c5111a052c4078813014604740f3401f8a56000c0bd8f20802b01cc00087cf003e005400189bd138627145bc89a712c615ac0078a1d206e3f7c4ef89f909823a1c01485a11091007e00a8003020202640018383137a270c5bc89a70ad6003c50e89f9098204dc0a38e87024200a200ac001002a1f3c003800d003e003a014cfdf1bce40dc5628ff515b5007e4de8b791fbe27144b189c3134e00ac1c18a1d1426277c6f3903701fe1a6c26081cb0706452442485a100ae2b147058adb003e288a00ac7cf0706270c4d3800f0d3602640e58014803748a40498adc802b2874260813700c6051a003c073000228840148305002a18840078383000e2ae44de8b7919721a0c0498fdf1386260c42589a712822ecc0e68743169648a4407812115b631d4430885d11da2b144478363115608fc0da82650062138c24d819d0f66180c16982d7088e061a003c041001e2ae401d8029002a001c5a58743039a270c4c189bd17662de434183050c4217241c1801b007a1d0c40781211386260c4de8b790d0600bc89b80c114aa1ecc15c8f9b0ffa0592017c743101e04844de8b791fbe270c4c1802f006e2b6c52a87051f3608fc477402f8e86203c09088ed005e00d41ba403d9fbe1a0c4ff8a01226e411c3fe8044803726ec3a1880f0242163c1b48c011386260c00d803d007e29bc4f894031f361ff40408da08083003c01d804100510116430885d115606bc82086050152067416b404195722d2c0e681cb0d0600f63a1880f0242163c1b489c3130600fc537940304ca03da01dca21000e00a401d8305001e0e0c01e8ab9137a2de465c8fdf0d06024c55c89c31306212c4d389f915b623b4018403d802a072c55c89bd16f232e47ef89c31306269c5d9868301260c1431083830e862d2c914880f0b1e16a4477803d2292056c29884b10bd900f634189df11de06d413280110c06126a01dca21000e00a400781cd16960da4295803f144500e601b802e800b135400240379fbe411c89b8ada805f04844768951005e0dd201ac265280500c634187431696203c2d48375229206cc793842b0cb500a60078a21007a2ae2012c5c502e600e200dc73f061e3232008c86110ba22ac0124007943a00441c1800f000e006c5104025833a4a44420401f88c615fc90e87f70dd611c410985d10052163c06e806e8037396400183a30e862d2c4e1880f134e16842cf809711dd005e68584468023287400081cb0706000c86a800f14421f3c4e189a71696015c5e2400f944a000e00082ad0006009400840058ae6336a001c01701be003c351860d0c9a004400287730c16000c01a801f05fe00c400d80eb0e662c6401480f3006e16d4120803315ca532201bcb0f0c161a8c3068733163200a42da8f87048e0f9c5728d8b0992321c0eb4031803200c200fc00301be003c30580170c1a193400880050ee613fc075801f00370ab476889bd13762de403981b9165a006c0bc810d148500c6018860b0d4614dc88081570e6600a47c3873e806b000ca1480170022204c2d28371014e02fc5174003801e037c3058005105a000c0a98037006a0f4c1bc8060806b0ab406f80050022003c00b8003006e00ec1818073081e054c0198035105a182c3518041008a1bac4e78331076e0ec43ce81332485011635185b51e3610742d840418e66011a01dc2ad002e1f3c03989bd16f20014007882d0022339439e8d250dd649f201bc60b0c1a14dc018940b09fd00c629b86a30032010427585b51f0e0162001c005105a037c007860b002e1a8c3068037000600ec90e83a10e66056405880310072)) (q (ReplayFast.packedGroup 4 0x2b2ca458cff12361bac5118029005a2872004c0010912010a002c007068a000424487cd16fa26f44e3857716f2213c7ef8cff1236006a001c2ad000228540078073000617245108345000212243a18683240205745a58005101e2df44de89c306da160c2c28b791766269c4c1885d15b62bdc56588a90c9e195472e80ed17ad00161a2800109121a0c900815d16fa26f44e189c716f2260c42780050e0a2b2a003c001142900161a28cff12361d0c3418049000a39f41478442800b012473e80c10f660adc24d8b3d21fd000e15680730006000424490d50f9a26f44e18b79134e4f7c50e800f0b4213048a4802880030ab403980010032001c00a85c9000a002c0048025001a188400180210f9e26f45a88b791766003c7ef8a190ad60d0c00880132072285a009c9bb1802270c4d3801313ca134c4cb808d18be31d43a593e517224524105858f253a12c437589f120ea0072009cb970026005c00f8adb004500464ee89ff091e02e45c7899716f61ecc1e08ce102da0042010c0090016001c0028003002a1f3c4de89c316f2269c012800f1fbe0082012c7cf138a22344de8b79000615ac0ec9443266e27ec4f08fdf172e004c00f801700462b6c1a680650ff603e417840239386212c0f38ac502fa204200fc7cf138a22342d680948013) (ReplayFast.packedGroup 1 0x55a01cc007869b0012003c00383450002122400187cd000a26f44e38b79109e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312686 : (runProg 6 (evenMask 217) (s2312686,get4 s2312686 0) p2312686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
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
  intro h27 h44 h58 h59 h61 h63 h64 h90 h91 h100 h105 h110 h122 h125 h127 h191
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u26 := (R (R (R Z4048 u27 27) u90 90) u91 91)
  have u36 := (R (R (R Z4065 u27 27) u91 91) u100 100)
  have good : Claims4 f s2312686 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1003,Z4038,Z1003,Z1003⟩,Z1746,(R u57 Z2499 57)⟩,⟨⟨Z478,Z3425,Z478,Z478⟩,⟨Z1163,Z4137,Z1163,Z1163⟩,(R u70 Z1947 70),Z2651⟩,⟨⟨(R u70 Z661 70),Z3623,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1424 u90 90) u91 91),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2765⟩,⟨⟨(R u65 Z830 65),Z3787,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1586 u91 91) u127 127),Z2345,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3304,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z1051 u69 69),(R (R Z4071 u27 27) u91 91),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1796 u67 67) u100 100),Z2541⟩,⟨⟨(R Z549 u44 44),Z3477,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1196,Z4156,Z1196,Z1196⟩,(R u71 Z1994 71),(R u36 Z2667 36)⟩,⟨⟨(R u7 Z706 7),Z3690,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1466,(R Z2218 u105 105),Z2788⟩,⟨⟨Z875,Z3826,Z875,Z875⟩,Z1622,(R u63 Z2392 63),Z2903⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3321,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1089 70),Z4091,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1866,Z2586⟩,⟨⟨Z576,Z3521,Z576,Z576⟩,(R (R Z1263 u90 90) u91 91),(R u36 Z2028 36),Z2700⟩,⟨⟨Z752,Z3733,Z752,Z752⟩,(R u26 Z1492 26),(R Z2273 u100 100),(R u63 Z2808 63)⟩,⟨⟨Z937,Z3861,Z937,Z937⟩,(R u1 Z1650 1),(R Z2431 u127 127),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u26 Z427 26),Z3378,(R u26 Z427 26),(R u26 Z427 26)⟩,⟨(R u7 Z1124 7),Z4119,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1902 u69 69),Z2625⟩,⟨⟨Z619,Z3591,Z619,Z619⟩,(R u26 Z1387 26),(R u57 Z2081 57),(R Z2747 u125 125)⟩,⟨⟨(R Z789 u72 72),Z3761,(R Z789 u72 72),(R Z789 u72 72)⟩,(R Z1529 u90 90),(R (R (R Z2325 u105 105) u110 110) u125 125),Z2838⟩,⟨⟨Z976,Z4018,Z976,Z976⟩,Z1698,Z2469,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1025 u5 5),Z4042,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u36 Z1751 36),(R u57 Z2506 57)⟩,⟨⟨Z501,Z3434,Z501,Z501⟩,⟨Z1174,Z4142,Z1174,Z1174⟩,(R u7 Z1965 7),(R u36 Z2655 36)⟩,⟨⟨(R u70 Z673 70),Z3645,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1431,Z2183,Z2770⟩,⟨⟨(R u65 Z837 65),Z3803,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1590,Z2353,Z2887⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3308,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z1060 6),(R (R Z4075 u27 27) u91 91),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u36 Z1805 36),Z2551⟩,⟨⟨(R Z553 u44 44),Z3491,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1204,Z4162,Z1204,Z1204⟩,(R u71 Z2002 71),Z2678⟩,⟨⟨(R u71 Z723 71),Z3703,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1477 u125 125),Z2250,Z2793⟩,⟨⟨(R (R Z895 u66 66) u90 90),Z3830,(R (R Z895 u66 66) u90 90),(R (R Z895 u66 66) u90 90)⟩,Z1628,(R u63 Z2398 63),Z2908⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3333,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1097 70),Z4095,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1876 u5 5),(R Z2592 u122 122)⟩,⟨⟨Z580,Z3545,Z580,Z580⟩,(R u26 Z1277 26),Z2045,Z2713⟩,⟨⟨(R Z761 u8 8),Z3742,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1497,Z2278,(R u63 Z2814 63)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3866,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R u1 Z1659 1),Z2435,Z3052⟩⟩,⟨⟨⟨(R u26 Z437 26),Z3385,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u7 Z1130 7),Z4124,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1914 6),Z2636⟩,⟨⟨(R Z628 u69 69),Z3602,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u26 Z1391 26),Z2122,(R Z2752 u125 125)⟩,⟨⟨(R u1 Z795 1),Z3767,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1534,Z2330,(R Z2853 u127 127)⟩,⟨⟨Z981,Z4023,Z981,Z981⟩,(R u36 Z1705 36),Z2480,(R Z3099 u122 122)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z141,Z141⟩,⟨Z1034,Z4046,Z1034,Z1034⟩,Z1763,(R u121 Z2522 121)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3443,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R Z1184 u8 8),Z4147,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u7 Z1973 7),(R u36 Z2659 36)⟩,⟨⟨(R u7 Z688 7),Z3656,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1451 u61 61),(R (R Z2194 u44 44) u59 59),Z2780⟩,⟨⟨Z849,Z3811,Z849,Z849⟩,(R Z1609 u64 64),Z2383,Z2895⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z3312 u127 127),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z1069 6),Z4081,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R u36 Z1820 36) u44 44),(R Z2565 u58 58)⟩,⟨⟨Z560,Z3508,Z560,Z560⟩,(R Z1213 u72 72),Z2011,Z2686⟩,⟨⟨(R u71 Z730 71),Z3712,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,Z2256,Z2800⟩,⟨⟨Z902,Z3837,Z902,Z902⟩,Z1636,Z2409,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3341,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1103 70),Z4099,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1884,Z2606⟩,⟨⟨(R Z601 u5 5),Z3564,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1286 26),(R (R Z2063 u72 72) u100 100),(R Z2725 u61 61)⟩,⟨⟨Z772,Z3752,Z772,Z772⟩,Z1509,Z2289,(R u63 Z2820 63)⟩,⟨⟨Z962,Z3875,Z962,Z962⟩,(R u65 Z1676 65),(R (R Z2456 u44 44) u64 64),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨Z451,Z3401,Z451,Z451⟩,⟨(R u71 Z1146 71),Z4128,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1921 6),Z2643⟩,⟨⟨(R u6 Z641 6),Z3611,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1395,(R (R Z2140 u44 44) u58 58),Z2756⟩,⟨⟨(R u1 Z806 1),Z3775,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u63 Z1549 63),Z2334,(R Z2858 u127 127)⟩,⟨⟨Z993,Z4027,Z993,Z993⟩,Z1724,(R Z2485 u110 110),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z1041,(R (R Z4067 u27 27) u91 91),Z1041,Z1041⟩,Z1786,(R u121 Z2529 121)⟩,⟨⟨Z527,Z3470,Z527,Z527⟩,⟨Z1190,Z4151,Z1190,Z1190⟩,(R u7 Z1978 7),(R u36 Z2663 36)⟩,⟨⟨(R u7 Z700 7),Z3663,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,Z2202,Z2784⟩,⟨⟨(R u26 Z860 26),Z3818,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1616,Z2387,Z2899⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3317,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1076 6),Z4085,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R u36 Z1825 36) u44 44),Z2573⟩,⟨⟨Z568,Z3514,Z568,Z568⟩,(R u57 (R u26 Z1226 26) 57),Z2019,(R Z2696 u100 100)⟩,⟨⟨Z745,Z3718,Z745,Z745⟩,(R u26 Z1487 26),Z2265,Z2804⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3854,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1640,Z2415,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3372,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1116 7),Z4115,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1892,(R Z2618 u59 59)⟩,⟨⟨Z612,Z3570,Z612,Z612⟩,(R (R u26 Z1294 26) u58 58),(R u57 Z2074 57),Z2733⟩,⟨⟨Z781,Z3757,Z781,Z781⟩,Z1517,(R Z2301 u61 61),Z2829⟩,⟨⟨Z969,Z3879,Z969,Z969⟩,(R Z1687 u105 105),(R (R Z2461 u44 44) u64 64),Z3085⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u90 90),Z3415,(R (R Z471 u66 66) u90 90),(R (R Z471 u66 66) u90 90)⟩,⟨(R u71 Z1153 71),Z4133,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1935 70),Z2647⟩,⟨⟨(R u6 Z648 6),Z3616,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1420,Z2158,Z2760⟩,⟨⟨(R u65 Z821 65),Z3782,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1563,Z2340,Z2863⟩,⟨⟨Z999,(R (R Z4033 u27 27) u91 91),Z999,Z999⟩,(R (R Z1741 u66 66) u100 100),(R u57 Z2490 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3206 u122 122) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1004,Z4039,Z1004,Z1004⟩,(R u36 Z1747 36),(R u57 Z2502 57)⟩,⟨⟨Z481,Z3427,Z481,Z481⟩,⟨Z1168,Z4138,Z1168,Z1168⟩,(R u70 Z1950 70),Z2652⟩,⟨⟨(R u70 Z664 70),Z3632,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1425 u90 90) u91 91),(R (R Z2169 u110 110) u122 122),Z2766⟩,⟨⟨(R u65 Z832 65),Z3789,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1587,Z2346,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3305,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1053 u69 69),(R (R Z4072 u27 27) u91 91),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1797 u67 67) u100 100),Z2544⟩,⟨⟨(R Z550 u44 44),Z3481,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1198,Z4158,Z1198,Z1198⟩,(R u71 Z1997 71),Z2674⟩,⟨⟨(R u71 Z714 71),Z3696,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,(R Z2219 u105 105),Z2790⟩,⟨⟨Z878,Z3827,Z878,Z878⟩,Z1625,Z2393,Z2904⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3323,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1091 70),Z4092,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1869,(R Z2588 u122 122)⟩,⟨⟨Z577,Z3522,Z577,Z577⟩,(R u26 Z1270 26),(R Z2035 u8 8),Z2704⟩,⟨⟨Z755,Z3735,Z755,Z755⟩,(R u26 Z1493 26),(R Z2274 u100 100),(R u63 Z2811 63)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3862,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R u1 Z1653 1),(R Z2432 u127 127),(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u26 Z431 26),Z3380,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u7 Z1126 7),Z4120,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1905,Z2626⟩,⟨⟨Z622,Z3593,Z622,Z622⟩,(R u26 Z1388 26),(R u57 Z2083 57),(R Z2748 u125 125)⟩,⟨⟨(R Z790 u72 72),Z3762,(R Z790 u72 72),(R Z790 u72 72)⟩,(R Z1530 u90 90),(R (R Z2326 u110 110) u125 125),Z2839⟩,⟨⟨Z977,Z4019,Z977,Z977⟩,Z1699,Z2470,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3210 u110 110) u122 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1027 u5 5),Z4043,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u36 Z1752 36),Z2511⟩,⟨⟨Z504,Z3436,Z504,Z504⟩,⟨Z1176,Z4143,Z1176,Z1176⟩,(R u7 Z1967 7),Z2656⟩,⟨⟨(R u70 Z676 70),Z3652,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1439,Z2188,Z2771⟩,⟨⟨Z840,Z3805,Z840,Z840⟩,Z1593,Z2354,Z2888⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3309,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1063 6),Z4077,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u36 Z1806 36),Z2560⟩,⟨⟨Z554,Z3495,Z554,Z554⟩,⟨Z1207,Z4163,Z1207,Z1207⟩,(R u71 Z2003 71),Z2680⟩,⟨⟨(R u71 Z726 71),Z3707,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),Z2252,Z2794⟩,⟨⟨(R (R Z896 u66 66) u90 90),Z3831,(R (R Z896 u66 66) u90 90),(R (R Z896 u66 66) u90 90)⟩,Z1629,(R u63 Z2399 63),Z2909⟩⟩,⟨⟨⟨Z391,Z3335,Z391,Z391⟩,⟨(R u70 Z1099 70),Z4096,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1880,(R Z2593 u122 122)⟩,⟨⟨Z590,Z3546,Z590,Z590⟩,(R u26 Z1280 26),Z2051,(R Z2721 u61 61)⟩,⟨⟨(R Z763 u8 8),Z3743,(R Z763 u8 8),(R Z763 u8 8)⟩,(R u26 Z1499 26),Z2280,(R u63 Z2815 63)⟩,⟨⟨Z951,Z3868,Z951,Z951⟩,Z1661,Z2437,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u26 Z440 26),Z3386,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u71 Z1139 71),Z4125,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1915 6),Z2639⟩,⟨⟨Z633,Z3606,Z633,Z633⟩,Z1392,Z2124,Z2753⟩,⟨⟨(R u1 Z798 1),Z3769,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u63 Z1538 63),Z2331,(R Z2854 u127 127)⟩,⟨⟨Z982,Z4024,Z982,Z982⟩,(R u36 Z1707 36),(R Z2482 u110 110),(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1035,(R (R Z4063 u27 27) u91 91),Z1035,Z1035⟩,(R Z1772 u3 3),(R u121 Z2523 121)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3445,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R Z1186 u8 8),Z4148,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R u7 Z1974 7),Z2660⟩,⟨⟨(R u7 Z691 7),Z3658,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1452 u61 61),(R (R Z2195 u44 44) u59 59),Z2781⟩,⟨⟨(R u26 Z854 26),Z3813,(R u26 Z854 26),(R u26 Z854 26)⟩,(R Z1610 u64 64),Z2384,Z2896⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3313 u127 127),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1071 6),Z4082,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R u36 Z1821 36) u44 44),(R Z2566 u58 58)⟩,⟨⟨Z563,Z3509,Z563,Z563⟩,Z1216,Z2013,Z2688⟩,⟨⟨(R u71 Z732 71),Z3713,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u26 Z1482 26),Z2259,Z2801⟩,⟨⟨Z905,Z3839,Z905,Z905⟩,Z1637,Z2410,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3351,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1105,Z4100,Z1105,Z1105⟩,Z1886,Z2607⟩,⟨⟨(R Z602 u5 5),Z3566,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u26 Z1291 26) u58 58),(R u57 Z2067 57),(R Z2726 u61 61)⟩,⟨⟨Z775,Z3754,Z775,Z775⟩,Z1510,(R Z2297 u61 61),(R u63 Z2821 63)⟩,⟨⟨Z964,Z3876,Z964,Z964⟩,(R u65 Z1679 65),(R (R Z2458 u44 44) u64 64),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨Z454,Z3408,Z454,Z454⟩,⟨(R u71 Z1148 71),Z4129,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1923 6),Z2644⟩,⟨⟨(R u6 Z642 6),Z3613,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1400 u27 27),(R (R Z2141 u44 44) u58 58),Z2757⟩,⟨⟨(R u1 Z808 1),Z3776,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u63 Z1550 63),Z2335,Z2859⟩,⟨⟨Z995,Z4028,Z995,Z995⟩,Z1725,Z2486,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3301,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1043,(R (R Z4068 u27 27) u91 91),Z1043,Z1043⟩,Z1789,(R u121 Z2531 121)⟩,⟨⟨Z528,Z3471,Z528,Z528⟩,⟨Z1191,Z4153,Z1191,Z1191⟩,(R u71 Z1988 71),(R u36 Z2664 36)⟩,⟨⟨(R u7 Z701 7),Z3666,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1459,Z2203,Z2785⟩,⟨⟨(R u26 Z863 26),Z3823,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1617,(R u63 Z2388 63),Z2900⟩⟩,⟨⟨⟨Z368,Z3318,Z368,Z368⟩,⟨(R u6 Z1077 6),Z4086,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1852,Z2579⟩,⟨⟨Z569,Z3515,Z569,Z569⟩,(R u57 Z1235 57),(R u36 Z2022 36),(R Z2697 u100 100)⟩,⟨⟨Z746,Z3719,Z746,Z746⟩,(R u26 Z1488 26),Z2268,Z2805⟩,⟨⟨Z925,Z3858,Z925,Z925⟩,(R u1 Z1644 1),Z2419,(R u121 Z2938 121)⟩⟩,⟨⟨⟨Z421,Z3373,Z421,Z421⟩,⟨(R u7 Z1118 7),Z4116,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1895,(R Z2619 u59 59)⟩,⟨⟨Z613,Z3583,Z613,Z613⟩,(R (R u26 Z1295 26) u58 58),(R u57 Z2076 57),Z2736⟩,⟨⟨Z784,Z3758,Z784,Z784⟩,Z1522,(R Z2302 u61 61),Z2833⟩,⟨⟨Z973,Z3881,Z973,Z973⟩,Z1693,Z2466,Z3086⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z3417,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,⟨(R u71 Z1155 71),Z4134,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1938 70),Z2648⟩,⟨⟨(R u6 Z650 6),Z3618,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1421,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2761⟩,⟨⟨(R u65 Z824 65),Z3783,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1582 u91 91) u127 127),Z2341,Z2869⟩,⟨⟨Z1000,Z4034,Z1000,Z1000⟩,(R (R Z1742 u66 66) u100 100),(R u57 Z2493 57),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1009,Z4040,Z1009,Z1009⟩,(R u36 Z1748 36),(R u57 Z2503 57)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3432,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨Z1170,Z4140,Z1170,Z1170⟩,(R Z1952 u110 110),(R u36 Z2653 36)⟩,⟨⟨(R u70 Z667 70),Z3642,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,Z2170,Z2767⟩,⟨⟨(R u65 Z834 65),Z3791,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1588,Z2348,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3306,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1054 u69 69),(R (R Z4073 u27 27) u91 91),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u36 Z1800 36),Z2545⟩,⟨⟨(R Z551 u44 44),Z3488,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1200,Z4159,Z1200,Z1200⟩,(R u71 Z1999 71),Z2675⟩,⟨⟨(R u71 Z717 71),Z3697,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1471,(R Z2220 u105 105),Z2791⟩,⟨⟨Z884,Z3828,Z884,Z884⟩,Z1626,(R u63 Z2394 63),Z2906⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3328,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1093 70),Z4093,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1874 u5 5),(R Z2589 u122 122)⟩,⟨⟨Z578,Z3524,Z578,Z578⟩,(R u26 Z1274 26),Z2039,Z2707⟩,⟨⟨Z758,Z3737,Z758,Z758⟩,(R u26 Z1494 26),(R Z2275 u100 100),Z2812⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3863,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R u1 Z1655 1),(R Z2433 u127 127),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u26 Z433 26),Z3382,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u7 Z1127 7),Z4121,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1909 6),Z2627⟩,⟨⟨Z625,Z3595,Z625,Z625⟩,(R u26 Z1389 26),Z2086,(R Z2750 u125 125)⟩,⟨⟨(R Z791 u72 72),Z3763,(R Z791 u72 72),(R Z791 u72 72)⟩,(R Z1532 u90 90),(R (R (R Z2327 u105 105) u110 110) u125 125),Z2844⟩,⟨⟨Z979,Z4021,Z979,Z979⟩,Z1701,Z2471,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u63 Z3231 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1028 u5 5),Z4044,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u36 Z1754 36),(R u121 Z2516 121)⟩,⟨⟨Z507,Z3437,Z507,Z507⟩,⟨Z1178,Z4144,Z1178,Z1178⟩,(R u7 Z1968 7),(R u36 Z2657 36)⟩,⟨⟨(R Z682 u110 110),Z3653,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1440,(R (R Z2191 u44 44) u59 59),Z2776⟩,⟨⟨Z845,Z3806,Z845,Z845⟩,Z1595,Z2355,Z2890⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3310,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1065 6),Z4079,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u36 Z1812 36),(R Z2562 u58 58)⟩,⟨⟨Z556,Z3501,Z556,Z556⟩,⟨(R Z1210 u72 72),Z4165,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u71 Z2004 71),Z2682⟩,⟨⟨(R u71 Z727 71),Z3708,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1479 u125 125),Z2253,Z2796⟩,⟨⟨(R (R Z897 u66 66) u90 90),Z3833,(R (R Z897 u66 66) u90 90),(R (R Z897 u66 66) u90 90)⟩,Z1634,(R u63 Z2401 63),Z2910⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3337,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1100 70),Z4097,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1881,Z2594⟩,⟨⟨Z596,Z3550,Z596,Z596⟩,(R u26 Z1281 26),(R (R Z2059 u72 72) u100 100),(R Z2722 u61 61)⟩,⟨⟨Z768,Z3746,Z768,Z768⟩,(R u26 Z1500 26),Z2283,(R u63 Z2817 63)⟩,⟨⟨Z956,Z3873,Z956,Z956⟩,(R u65 Z1670 65),Z2439,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3388,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u71 Z1142 71),Z4126,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1918 6),Z2641⟩,⟨⟨(R u6 Z635 6),Z3608,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1393,Z2126,Z2754⟩,⟨⟨(R u1 Z802 1),Z3771,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u63 Z1543 63),Z2332,(R Z2856 u127 127)⟩,⟨⟨Z983,Z4025,Z983,Z983⟩,Z1710,(R Z2483 u110 110),(R Z3101 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1037,(R (R Z4064 u27 27) u91 91),Z1037,Z1037⟩,Z1783,(R u121 Z2525 121)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3446,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R Z1187 u8 8),Z4149,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R u7 Z1976 7),(R u36 Z2661 36)⟩,⟨⟨(R u7 Z694 7),Z3660,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1453 u61 61),(R Z2196 u59 59),Z2782⟩,⟨⟨(R u26 Z856 26),Z3816,(R u26 Z856 26),(R u26 Z856 26)⟩,(R Z1612 u64 64),(R u63 Z2385 63),Z2897⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3314 u127 127),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1073 6),Z4083,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R u36 Z1823 36) u44 44),(R Z2567 u58 58)⟩,⟨⟨Z565,Z3510,Z565,Z565⟩,(R u57 (R u26 Z1223 26) 57),(R u36 Z2016 36),Z2691⟩,⟨⟨Z735,Z3715,Z735,Z735⟩,Z1485,Z2261,Z2802⟩,⟨⟨Z911,Z3840,Z911,Z911⟩,Z1638,Z2412,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3352,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1110,Z4113,Z1110,Z1110⟩,Z1889,(R Z2615 u59 59)⟩,⟨⟨Z609,Z3568,Z609,Z609⟩,(R (R u26 Z1292 26) u58 58),(R u57 Z2070 57),Z2729⟩,⟨⟨Z777,Z3755,Z777,Z777⟩,Z1511,(R Z2299 u61 61),(R u63 Z2823 63)⟩,⟨⟨Z965,Z3877,Z965,Z965⟩,(R u65 Z1682 65),(R Z2459 u64 64),Z3083⟩⟩,⟨⟨⟨Z460,Z3412,Z460,Z460⟩,⟨(R u71 Z1150 71),Z4130,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1924 6),Z2645⟩,⟨⟨(R u6 Z644 6),Z3614,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1418,(R Z2142 u58 58),Z2758⟩,⟨⟨(R u1 Z811 1),Z3778,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1555 u27 27),Z2337,Z2860⟩,⟨⟨Z996,Z4029,Z996,Z996⟩,Z1727,(R Z2487 u110 110),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3302,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1045,(R (R Z4069 u27 27) u91 91),Z1045,Z1045⟩,(R (R Z1794 u67 67) u100 100),(R u121 Z2532 121)⟩,⟨⟨Z529,Z3472,Z529,Z529⟩,⟨Z1193,Z4154,Z1193,Z1193⟩,(R u71 Z1991 71),Z2665⟩,⟨⟨(R u7 Z703 7),Z3670,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1460,Z2214,Z2786⟩,⟨⟨(R Z868 u2 2),Z3824,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1620,Z2389,Z2901⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3319,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1079,Z4087,Z1079,Z1079⟩,Z1857,Z2580⟩,⟨⟨Z574,Z3517,Z574,Z574⟩,(R u121 Z1260 121),(R u36 Z2023 36),(R Z2698 u100 100)⟩,⟨⟨Z749,Z3721,Z749,Z749⟩,Z1490,(R Z2270 u100 100),Z2806⟩,⟨⟨Z928,Z3859,Z928,Z928⟩,(R u1 Z1647 1),Z2421,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u26 Z424 26),Z3375,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u7 Z1120 7),Z4117,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1900 u69 69),(R Z2620 u59 59)⟩,⟨⟨Z616,Z3585,Z616,Z616⟩,Z1375,(R u57 Z2078 57),Z2742⟩,⟨⟨(R Z786 u72 72),Z3759,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1523,Z2317,Z2835⟩,⟨⟨Z974,Z4015,Z974,Z974⟩,(R u36 Z1695 36),Z2467,Z3087⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z3422,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,⟨(R u71 Z1156 71),Z4135,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1941 70),Z2649⟩,⟨⟨(R u6 Z651 6),Z3619,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1422 u90 90) u91 91),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2762⟩,⟨⟨(R u65 Z826 65),Z3784,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R Z1583 u91 91) u127 127),Z2342,(R Z2880 u64 64)⟩,⟨⟨Z1001,Z4035,Z1001,Z1001⟩,(R (R Z1743 u66 66) u100 100),(R u57 Z2496 57),(R (R Z3184 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z3208 u110 110) u125 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1022,Z4041,Z1022,Z1022⟩,(R u36 Z1749 36),(R u57 Z2505 57)⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3433,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨Z1172,Z4141,Z1172,Z1172⟩,Z1958,Z2654⟩,⟨⟨(R u70 Z670 70),Z3644,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1430,Z2181,Z2768⟩,⟨⟨(R u65 Z835 65),Z3801,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1589,Z2351,Z2886⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3307,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1057,(R (R Z4074 u27 27) u91 91),Z1057,Z1057⟩,(R u36 Z1802 36),Z2548⟩,⟨⟨(R Z552 u44 44),Z3489,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1202,Z4160,Z1202,Z1202⟩,(R u71 Z2000 71),Z2677⟩,⟨⟨(R u71 Z721 71),Z3699,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1476 u125 125),(R Z2222 u105 105),Z2792⟩,⟨⟨(R (R Z892 u66 66) u90 90),Z3829,(R (R Z892 u66 66) u90 90),(R (R Z892 u66 66) u90 90)⟩,Z1627,(R u63 Z2396 63),Z2907⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3331,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1095 70),Z4094,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1875 u5 5),(R Z2591 u122 122)⟩,⟨⟨Z579,Z3531,Z579,Z579⟩,(R u26 Z1275 26),Z2040,Z2712⟩,⟨⟨(R Z760 u8 8),Z3739,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1496,Z2276,Z2813⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3864,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R u1 Z1656 1),(R Z2434 u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨⟨Z434,Z3384,Z434,Z434⟩,⟨(R u7 Z1129 7),Z4123,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1912 6),Z2629⟩,⟨⟨(R Z627 u69 69),Z3596,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u26 Z1390 26),Z2117,(R Z2751 u125 125)⟩,⟨⟨Z792,Z3764,Z792,Z792⟩,(R Z1533 u90 90),(R (R Z2328 u105 105) u125 125),Z2845⟩,⟨⟨Z980,Z4022,Z980,Z980⟩,(R u36 Z1704 36),Z2479,Z3098⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1032,Z4045,Z1032,Z1032⟩,Z1760,(R u121 Z2519 121)⟩,⟨⟨Z513,Z3441,Z513,Z513⟩,⟨Z1181,Z4145,Z1181,Z1181⟩,(R u7 Z1971 7),Z2658⟩,⟨⟨Z686,Z3654,Z686,Z686⟩,(R Z1450 u61 61),(R (R Z2193 u44 44) u59 59),Z2777⟩,⟨⟨(R u26 Z847 26),Z3810,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1601,Z2382,Z2891⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3311 u127 127),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1067 6),Z4080,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u36 Z1818 36),(R Z2563 u58 58)⟩,⟨⟨Z559,Z3505,Z559,Z559⟩,(R Z1212 u72 72),Z2005,Z2684⟩,⟨⟨(R u71 Z729 71),Z3710,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1480 u125 125),Z2255,Z2797⟩,⟨⟨Z898,Z3835,Z898,Z898⟩,Z1635,Z2404,Z2911⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3339,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1102 70),Z4098,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1883,Z2595⟩,⟨⟨Z599,Z3563,Z599,Z599⟩,(R u26 Z1283 26),(R (R Z2060 u72 72) u100 100),(R Z2724 u61 61)⟩,⟨⟨Z771,Z3749,Z771,Z771⟩,Z1505,Z2287,Z2819⟩,⟨⟨Z958,Z3874,Z958,Z958⟩,(R u65 Z1673 65),Z2450,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z448,Z3390,Z448,Z448⟩,⟨(R u71 Z1144 71),Z4127,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1920 6),Z2642⟩,⟨⟨(R u6 Z638 6),Z3610,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1394,(R (R Z2138 u44 44) u58 58),Z2755⟩,⟨⟨(R u1 Z804 1),Z3773,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u63 Z1544 63),Z2333,(R Z2857 u127 127)⟩,⟨⟨Z988,Z4026,Z988,Z988⟩,(R Z1718 u2 2),(R Z2484 u110 110),(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z1039,(R (R Z4066 u27 27) u91 91),Z1039,Z1039⟩,Z1784,(R u121 Z2528 121)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3469,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R Z1189 u8 8),Z4150,(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R u7 Z1977 7),Z2662⟩,⟨⟨(R u7 Z695 7),Z3661,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1454 u61 61),Z2201,Z2783⟩,⟨⟨Z858,Z3817,Z858,Z858⟩,(R Z1613 u64 64),Z2386,Z2898⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3315 u127 127),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1074 6),Z4084,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R u36 Z1824 36) u44 44),Z2570⟩,⟨⟨Z566,Z3512,Z566,Z566⟩,(R u57 (R u26 Z1225 26) 57),(R u36 Z2017 36),(R Z2694 u100 100)⟩,⟨⟨Z739,Z3716,Z739,Z739⟩,(R u26 Z1486 26),Z2262,Z2803⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3841,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1639,Z2413,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3353,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1113 7),Z4114,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1890,(R Z2616 u59 59)⟩,⟨⟨Z610,Z3569,Z610,Z610⟩,(R (R u26 Z1293 26) u58 58),(R u57 Z2072 57),Z2730⟩,⟨⟨Z778,Z3756,Z778,Z778⟩,Z1516,(R Z2300 u61 61),(R u63 Z2824 63)⟩,⟨⟨Z966,Z3878,Z966,Z966⟩,(R u65 Z1685 65),(R (R Z2460 u44 44) u64 64),Z3084⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z3413,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,⟨(R u71 Z1152 71),Z4132,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1925 6),Z2646⟩,⟨⟨(R u6 Z647 6),Z3615,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1419,(R (R Z2143 u44 44) u58 58),Z2759⟩,⟨⟨Z814,Z3780,Z814,Z814⟩,Z1562,Z2339,Z2862⟩,⟨⟨Z998,Z4030,Z998,Z998⟩,Z1736,Z2488,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3303,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1048,(R (R Z4070 u27 27) u91 91),Z1048,Z1048⟩,(R (R Z1795 u67 67) u100 100),Z2537⟩,⟨⟨Z538,Z3473,Z538,Z538⟩,⟨Z1194,Z4155,Z1194,Z1194⟩,(R u71 Z1993 71),(R u36 Z2666 36)⟩,⟨⟨(R u7 Z704 7),Z3689,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1462,(R Z2217 u105 105),Z2787⟩,⟨⟨Z872,Z3825,Z872,Z872⟩,Z1621,(R u63 Z2390 63),Z2902⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3320,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1086 70),Z4088,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1858,Z2583⟩,⟨⟨Z575,Z3519,Z575,Z575⟩,(R u121 Z1261 121),Z2025,(R Z2699 u100 100)⟩,⟨⟨Z751,Z3722,Z751,Z751⟩,Z1491,(R Z2271 u100 100),Z2807⟩,⟨⟨Z931,Z3860,Z931,Z931⟩,(R u1 Z1649 1),(R Z2429 u127 127),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨Z425,Z3376,Z425,Z425⟩,⟨(R u7 Z1122 7),Z4118,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1901 u69 69),Z2623⟩,⟨⟨Z618,Z3589,Z618,Z618⟩,(R u26 Z1386 26),(R u57 Z2080 57),Z2745⟩,⟨⟨(R Z787 u72 72),Z3760,(R Z787 u72 72),(R Z787 u72 72)⟩,(R Z1528 u90 90),(R (R (R Z2323 u105 105) u110 110) u125 125),Z2836⟩,⟨⟨Z975,(R (R Z4017 u27 27) u91 91),Z975,Z975⟩,(R u36 Z1696 36),Z2468,Z3088⟩⟩,⟨⟨⟨Z474,Z3424,Z474,Z474⟩,⟨Z1158,Z4136,Z1158,Z1158⟩,(R u70 Z1944 70),(R u36 Z2650 36)⟩,⟨⟨(R u6 Z653 6),Z3620,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1423 u90 90) u91 91),(R (R Z2167 u105 105) u122 122),Z2764⟩,⟨⟨(R u65 Z828 65),Z3786,(R u65 Z828 65),(R u65 Z828 65)⟩,(R (R Z1585 u91 91) u127 127),Z2343,(R Z2881 u64 64)⟩,⟨⟨Z1002,Z4037,Z1002,Z1002⟩,(R (R Z1745 u66 66) u100 100),(R u57 Z2497 57),Z3199⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312686 ok2312686)
