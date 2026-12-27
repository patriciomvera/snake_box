import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2474028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162383) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 12080021521) (lf 15235080355) (lf 15235080355)) (lf 35738222026805) (lf 745559)) (node (node (lf 385031) (lf 3424567) (lf 385031) (lf 385031)) (node (lf 128105521160359) (lf 125356808634426) (lf 128105521160359) (lf 128105521160359)) (lf 106115557171361) (lf 128108608413863)) (node (node (lf 2080579607) (lf 3277151) (lf 2080579607) (lf 2080579607)) (lf 11745452199) (lf 12101424440460528091144) (lf 139104127639757)) (node (node (lf 4093878299) (lf 1187973) (lf 4093878299) (lf 4093878299)) (lf 846776247694688404) (lf 14698602707) (lf 25233924152))) (node (node (node (lf 1597603) (lf 3375385) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 15704342545) (lf 125905424130211) (lf 125905424130211)) (lf 95507501207548606221221916) (lf 1153042465383121056)) (node (node (lf 401425) (lf 3440961) (lf 401425) (lf 401425)) (node (lf 10994520702001000833058) (lf 14630469704) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033746499) (lf 136905372803241)) (node (node (lf 18143619768341) (lf 3457383) (lf 18143619768341) (lf 18143619768341)) (lf 132503030849709) (lf 129206509461699) (lf 925803)) (node (node (lf 12684861589) (lf 14630821978) (lf 12684861589) (lf 12684861589)) (lf 8120705081) (lf 5839151127) (lf 208915598770268))) (node (node (node (lf 1122439) (lf 3522851) (lf 1122439) (lf 1122439)) (node (lf 3154452519) (lf 126454038577176) (lf 3154452519) (lf 3154452519)) (lf 139101174472861) (lf 15772475619)) (node (node (lf 82814444134824463330082835) (lf 3457353) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053944579064422562) (lf 128657491050586) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55530505150531) (lf 130307900137643)) (node (node (lf 119307280490633) (lf 3482023) (lf 119307280490633) (lf 119307280490633)) (lf 483379) (lf 13758980293) (lf 132507057856689)) (node (node (lf 12819095703) (lf 10200743943) (lf 12819095703) (lf 12819095703)) (lf 136902151184565) (lf 136354006220952) (lf 17249050865))) (node (node (node (lf 368669) (lf 3195179) (lf 368669) (lf 368669)) (node (lf 31338833174565) (lf 138549740404776) (lf 31338833174565) (lf 31338833174565)) (lf 35738221944865) (lf 128108474425509)) (node (node (lf 1946361877) (lf 3539285) (lf 1946361877) (lf 1946361877)) (node (lf 11879686309) (lf 136355548954736) (lf 11879686309) (lf 11879686309)) (lf 56630687899719) (lf 68727060930661)) (node (node (lf 10404369013426501156891) (lf 3219847) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 33538661720085) (lf 1513254010118275088) (lf 2023651)) (node (node (lf 1335331) (lf 15301640199) (lf 1335331) (lf 1335331)) (lf 1414163272302936090) (lf 6241869901) (lf 3350935)))) (node (node (node (node (lf 286739) (lf 3293455) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 12885426193) (lf 29139809902627) (lf 29139809902627)) (lf 33539064504365) (lf 14832836817)) (node (node (lf 1433745) (lf 3359035) (lf 1433745) (lf 1433745)) (node (lf 128105521160357) (lf 136351925076026) (lf 128105521160357) (lf 128105521160357)) (lf 106115288670369) (lf 9076843046387410583718)) (node (node (lf 5838659603) (lf 3195235) (lf 5838659603) (lf 5838659603)) (lf 1450033) (lf 1663051) (lf 132507057823917)) (node (node (lf 6241394717) (lf 11275378728) (lf 6241394717) (lf 6241394717)) (lf 170428060811302) (lf 14698569875) (lf 136905775456441))) (node (node (node (lf 172037) (lf 3490073) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 16643981329) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187757) (lf 6778806339)) (node (node (lf 1450129) (lf 3359043) (lf 1450129) (lf 1450129)) (node (lf 102816082665643) (lf 16107044936) (lf 102816082665643) (lf 102816082665643)) (lf 14161584323) (lf 1117024664621465768)) (node (node (lf 18143619751945) (lf 3178861) (lf 18143619751945) (lf 18143619751945)) (lf 106114751766697) (lf 1053955576194228418) (lf 7181492271)) (node (node (lf 1302559) (lf 15436128358) (lf 1302559) (lf 1302559)) (lf 35737953542185) (lf 119311441649815) (lf 1711436585126035516))) (node (node (node (lf 1122313) (lf 3309861) (lf 1122313) (lf 1122313)) (node (lf 6912598055) (lf 138548666662936) (lf 6912598055) (lf 6912598055)) (lf 9298023808194401697964) (lf 15772442787)) (node (node (lf 14161191059) (lf 3195211) (lf 14161191059) (lf 14161191059)) (node (lf 4094009387) (lf 126459138850916) (lf 4094009387) (lf 4094009387)) (lf 6778593349) (lf 1062978719843958954)) (node (node (lf 7969714099905612644488) (lf 3473779) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840787) (lf 14832771277) (lf 141303419314353)) (node (node (lf 35736342732825) (lf 12080021511) (lf 35736342732825) (lf 35736342732825)) (lf 106115288604825) (lf 6107586587) (lf 141303956250817))) (node (node (node (lf 1286289) (lf 3178801) (lf 1286289) (lf 1286289)) (node (lf 26940786647049) (lf 117659824472116) (lf 26940786647049) (lf 26940786647049)) (lf 1441187618913386528) (lf 130307497435301)) (node (node (lf 86321931657363) (lf 3473751) (lf 86321931657363) (lf 86321931657363)) (lf 15906218149) (lf 12027736550504384708614) (lf 68727060930605)) (node (node (lf 120407060603027) (lf 3441021) (lf 120407060603027) (lf 120407060603027)) (lf 11363464594523139899412) (lf 16174948557) (lf 1859763)) (node (node (lf 6644080675) (lf 15704342535) (lf 6644080675) (lf 6644080675)) (lf 103916399648939) (lf 68725718605853) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3522835) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 14362001425) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860061) (lf 14832771233)) (node (node (lf 1695879) (lf 3522875) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 119859653066816) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595480224) (lf 136904835916005)) (node (node (lf 118207768879251) (lf 3391845) (lf 118207768879251) (lf 118207768879251)) (lf 62125695672361) (lf 1486246157188956235) (lf 139104127590573)) (node (node (lf 85837127663781805736280084) (lf 12483338298) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 170427658059798) (lf 5570600981) (lf 136904835801273))) (node (node (node (lf 1220741) (lf 3244315) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 92369177608216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103916399665309) (lf 6913024035)) (node (node (lf 1812111379) (lf 3342661) (lf 1812111379) (lf 1812111379)) (node (lf 129205167038635) (lf 125358687682646) (lf 129205167038635) (lf 129205167038635)) (lf 15235342531) (lf 7315742795)) (node (node (lf 10330428900450345598984) (lf 3342701) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 7084346957107568115856) (lf 5167996997) (lf 1974385)) (node (node (lf 2080595991) (lf 16107217008) (lf 2080595991) (lf 2080595991)) (lf 66524279119913) (lf 1108004270019068054) (lf 140754468831420))) (node (node (node (lf 79791760605864921497911300) (lf 3309863) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338443943) (lf 11274879016) (lf 127005338443943) (lf 127005338443943)) (lf 9298023808193998979228) (lf 55531981545509)) (node (node (lf 14161240211) (lf 3211601) (lf 14161240211) (lf 14161240211)) (node (lf 7315267629) (lf 138553766936676) (lf 7315267629) (lf 7315267629)) (lf 112163408068740) (lf 1941613)) (node (node (lf 7969822190145161560200) (lf 3375481) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12550824099) (lf 15906611405) (lf 1085497268139327664)) (node (node (lf 106113677910169) (lf 12885426183) (lf 106113677910169) (lf 106113677910169)) (lf 864792845361676440) (lf 121510733373595) (lf 3162371))) (node (node (node (lf 1417349) (lf 3375413) (lf 1417349) (lf 1417349)) (node (lf 10920724715757726105608) (lf 128654940913716) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691421873) (lf 1044961022799544484)) (node (node (lf 702645114753925252) (lf 3391835) (lf 702645114753925252) (lf 702645114753925252)) (lf 3288719403) (lf 127008023109831) (lf 110016824881924623630434348)) (node (node (lf 120409073901723) (lf 3383707) (lf 120409073901723) (lf 120409073901723)) (lf 103915996995749) (lf 745555) (lf 16712130775)) (node (node (lf 3422904355) (lf 16643981319) (lf 3422904355) (lf 3422904355)) (lf 105015911211163) (lf 14832853197) (lf 3211529)))) (node (node (node (node (lf 1335431) (lf 3277077) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 15301640209) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723839311917) (lf 120960776274080)) (node (node (lf 927837191354318982) (lf 3309885) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 131954281152576) (lf 1400875) (lf 1400875)) (lf 4765294659) (lf 136904835915945)) (node (node (lf 963853893275631750) (lf 3539301) (lf 963853893275631750) (lf 963853893275631750)) (lf 91882494582086001678942224) (lf 120410282221763) (lf 9298240007368015970476)) (node (node (lf 14832345243) (lf 1089608) (lf 14832345243) (lf 14832345243)) (lf 3825639449) (lf 186922480205844) (lf 1121531562716496056))) (node (node (node (lf 73735) (lf 3211553) (lf 73735) (lf 73735)) (node (lf 8412526040113757855876) (lf 10201137176) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557138605) (lf 15504023779)) (node (node (lf 3422740499) (lf 3342663) (lf 3422740499) (lf 3422740499)) (node (lf 129205167022243) (lf 136353804124246) (lf 129205167022243) (lf 129205167022243)) (lf 1613893) (lf 7181459499)) (node (node (lf 101715631349911) (lf 3342703) (lf 101715631349911) (lf 101715631349911)) (lf 434227) (lf 6241755205) (lf 62129722499121)) (node (node (lf 10805829783) (lf 16912523388) (lf 10805829783) (lf 10805829783)) (lf 66524816023577) (lf 16711885015) (lf 1153060608667254972))) (node (node (node (lf 368657) (lf 3457321) (lf 368657) (lf 368657)) (node (lf 1035923583082487942) (lf 126455112319016) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 105565935583390) (lf 1603336999258325028)) (node (node (lf 29138736029715) (lf 3391829) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686315) (lf 138553901154406) (lf 11879686315) (lf 11879686315)) (lf 125358017388676) (lf 59930565189709)) (node (node (lf 50031738740763) (lf 3473785) (lf 50031738740763) (lf 50031738740763)) (lf 33538661834789) (lf 13893198023) (lf 811091)) (node (node (lf 10805813401) (lf 14362001415) (lf 10805813401) (lf 10805813401)) (lf 1116998273120665752) (lf 120960977551514) (lf 3227907))) (node (node (node (lf 1679533) (lf 3506485) (lf 1679533) (lf 1679533)) (node (lf 101716168335525) (lf 105565599039546) (lf 101716168335525) (lf 101716168335525)) (lf 141300197744825) (lf 6913024039)) (node (node (lf 1237015) (lf 3195229) (lf 1237015) (lf 1237015)) (lf 385063) (lf 1035945575865442438) (lf 132507057873069)) (node (node (lf 981886983952621714) (lf 1106053) (lf 981886983952621714) (lf 981886983952621714)) (lf 103915996881045) (lf 5839151171) (lf 3080313)) (node (node (lf 11476967587) (lf 10200743953) (lf 11476967587) (lf 11476967587)) (lf 855787295844155546) (lf 139103053766813) (lf 3244301))))) (node (node (node (node (node (lf 286725) (lf 3211535) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 12080783412) (lf 12013887651) (lf 12013887651)) (lf 35738222026797) (lf 745503)) (node (node (lf 385055) (lf 3473719) (lf 385055) (lf 385055)) (node (lf 128104447402121) (lf 126456320278586) (lf 128104447402121) (lf 128104447402121)) (lf 141300197728441) (lf 1108013067185963206)) (node (node (lf 47830836387863) (lf 3318163) (lf 47830836387863) (lf 47830836387863)) (lf 12819226795) (lf 1477220814650114056) (lf 139104127639725)) (node (node (lf 6241361947) (lf 10200743941) (lf 6241361947) (lf 6241361947)) (lf 846777897163456660) (lf 14430134467) (lf 141303956300009))) (node (node (node (lf 873787397950718084) (lf 3408153) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 15704662122) (lf 99517413499043) (lf 99517413499043)) (lf 95509714830349899919622172) (lf 1859683)) (node (node (lf 663569) (lf 3473729) (lf 663569) (lf 663569)) (node (lf 10994736874783114616866) (lf 15301640264) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97322144410151951708749891) (lf 1117024664621465828)) (node (node (lf 13745439023113) (lf 3506535) (lf 13745439023113) (lf 13745439023113)) (lf 106114751783081) (lf 129207314800843) (lf 925799)) (node (node (lf 14832345237) (lf 15301640197) (lf 14832345237) (lf 14832345237)) (lf 3825541145) (lf 5839052823) (lf 208915598770236))) (node (node (node (lf 1237127) (lf 3178789) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 128653061865496) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971885) (lf 15504007363)) (node (node (lf 10134659219) (lf 3490121) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 131956025983066) (lf 1417261) (lf 1417261)) (lf 6778560579) (lf 129207851638955)) (node (node (lf 119309428007061) (lf 3359091) (lf 119309428007061) (lf 119309428007061)) (lf 417827) (lf 14832738507) (lf 141303419347153)) (node (node (lf 855771900802187414) (lf 10201653272) (lf 855771900802187414) (lf 855771900802187414)) (lf 101716973658265) (lf 1794139) (lf 141304224686273))) (node (node (node (lf 630813) (lf 3244331) (lf 630813) (lf 630813)) (node (lf 22542605918217) (lf 102266661453876) (lf 22542605918217) (lf 22542605918217)) (lf 11806208974138999439392) (lf 130307766132933)) (node (node (lf 3556974613) (lf 3359063) (lf 3556974613) (lf 3556974613)) (node (lf 12685025453) (lf 138554572243056) (lf 12685025453) (lf 12685025453)) (lf 56630687883331) (lf 62129722662989)) (node (node (lf 102815008792731) (lf 3375485) (lf 102815008792731) (lf 102815008792731)) (lf 11363464596172608782372) (lf 1513271052884082704) (lf 2023635)) (node (node (lf 2617548835) (lf 15301927012) (lf 2617548835) (lf 2617548835)) (lf 11584825526706189451290) (lf 8389369947) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 3326223) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 12886089792) (lf 55528088969251) (lf 55528088969251)) (lf 33539064504349) (lf 17248788697)) (node (node (lf 1695889) (lf 3391803) (lf 1695889) (lf 1695889)) (node (lf 128105521225897) (lf 138550948364346) (lf 128105521225897) (lf 128105521225897)) (lf 7121298999747529801888) (lf 1108013067185733798)) (node (node (lf 5838725143) (lf 3228003) (lf 5838725143) (lf 5838725143)) (lf 35737416622121) (lf 58829979607107) (lf 139104396091597)) (node (node (lf 4093878293) (lf 12080021509) (lf 4093878293) (lf 4093878293)) (lf 170428060811286) (lf 981902380672499858) (lf 141303956185305))) (node (node (node (lf 303109) (lf 3522841) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 16644186232) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187741) (lf 6778806307)) (node (node (lf 1712273) (lf 3391811) (lf 1712273) (lf 1712273)) (node (lf 129204361732267) (lf 16643981384) (lf 129204361732267) (lf 129204361732267)) (lf 15235326147) (lf 1117024664621449384)) (node (node (lf 31338296188949) (lf 3195245) (lf 31338296188949) (lf 31338296188949)) (lf 132503030833321) (lf 1053962173263995074) (lf 876591)) (node (node (lf 2214846491) (lf 15704342533) (lf 2214846491) (lf 2214846491)) (lf 35737953542169) (lf 118211661586583) (lf 141304224653533))) (node (node (node (lf 40134926082057) (lf 3162407) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 98967321215016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9298023808194401697948) (lf 1876069)) (node (node (lf 10403111059) (lf 3244363) (lf 10403111059) (lf 10403111059)) (node (lf 7315234859) (lf 128658162139236) (lf 7315234859) (lf 7315234859)) (lf 6778626117) (lf 129758144315562)) (node (node (lf 7969822190145161576596) (lf 3506547) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12550840499) (lf 15906513101) (lf 132506789224625)) (node (node (lf 10625473221738958618640) (lf 12080701492) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 136902151184553) (lf 12765561280206010400794) (lf 17249018049))) (node (node (node (lf 1417361) (lf 3211569) (lf 1417361) (lf 1417361)) (node (lf 31338833158153) (lf 119858847760436) (lf 31338833158153) (lf 31338833158153)) (lf 1441187618644951072) (lf 1062977070778040516)) (node (node (lf 99516071190675) (lf 3490135) (lf 99516071190675) (lf 99516071190675)) (lf 15906349229) (lf 118211393151171) (lf 68726792429645)) (node (node (lf 120409073885339) (lf 3473789) (lf 120409073885339) (lf 120409073885339)) (lf 11363464596172608667668) (lf 1080978823360118928) (lf 1728691)) (node (node (lf 2886000675) (lf 15704580202) (lf 2886000675) (lf 2886000675)) (lf 103916399648923) (lf 8389369933) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 14362484822) (lf 55528894308389) (lf 55528894308389)) (lf 35738221977645) (lf 14564335777)) (node (node (lf 1433759) (lf 3178813) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 125357211287616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933327044768) (lf 128108608659625)) (node (node (lf 118208171548823) (lf 3424613) (lf 118208171548823) (lf 118208171548823)) (lf 62126769446957) (lf 113813212455107) (lf 9298240007368016167116)) (node (node (lf 10805813403) (lf 12885426181) (lf 10805813403) (lf 10805813403)) (lf 1515577) (lf 6241689621) (lf 1153058410315186392))) (node (node (node (lf 1351813) (lf 3277083) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 98966247473176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100906021045) (lf 7181459523)) (node (node (lf 3422724115) (lf 3162439) (lf 3422724115) (lf 3422724115)) (node (lf 102816082649251) (lf 126458199326806) (lf 102816082649251) (lf 102816082649251)) (lf 14161633475) (lf 7315742763)) (node (node (lf 10330428900450345582600) (lf 3211631) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 8855234388183685070992) (lf 5436448837) (lf 7584194641)) (node (node (lf 253979) (lf 16643981317) (lf 253979) (lf 253979)) (lf 66524279119897) (lf 9076770979996205891734) (lf 140754468700348))) (node (node (node (lf 684626317392527492) (lf 3375401) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005338427555) (lf 117659019165736) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405487) (lf 59930162274341)) (node (node (lf 7748434236364146507923) (lf 3244369) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009381) (lf 128658296356966) (lf 4094009381) (lf 4094009381)) (lf 1026932878448541828) (lf 62129722712165)) (node (node (lf 1269787) (lf 3408249) (lf 1269787) (lf 1269787)) (lf 12550824083) (lf 8707854109071898132676) (lf 1153054011597390000)) (node (node (lf 10805829785) (lf 12886007872) (lf 10805829785) (lf 10805829785)) (lf 1116998273120764072) (lf 120410684874907) (lf 3187075))) (node (node (node (lf 1679493) (lf 3391797) (lf 1679493) (lf 1679493)) (node (lf 10920724719606218145800) (lf 131953475846196) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115691421857) (lf 1062975421309026468)) (node (node (lf 810731505810817156) (lf 3440987) (lf 810731505810817156) (lf 810731505810817156)) (lf 3288719399) (lf 963883583311200390) (lf 132507057873125)) (node (node (lf 120409073868947) (lf 57349) (lf 120409073868947) (lf 120409073868947)) (lf 99517816152213) (lf 680003) (lf 16577781975)) (node (node (lf 6644129827) (lf 16644104312) (lf 6644129827) (lf 6644129827)) (lf 102816351084699) (lf 16980353243) (lf 3227913)))) (node (node (node (node (lf 1597575) (lf 3162391) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 15302008932) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68723839311901) (lf 140752254075040)) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 58827831877675) (lf 136352327729216) (lf 58827831877675) (lf 58827831877675)) (lf 5033730115) (lf 136905372803301)) (node (node (lf 963857191877664902) (lf 3359079) (lf 963857191877664902) (lf 963857191877664902)) (lf 91882494649641645491191824) (lf 129206375243971) (lf 9298226494919463764140)) (node (node (lf 10805813397) (lf 14362001413) (lf 10805813397) (lf 10805813397)) (lf 8120639541) (lf 1531274456344330260) (lf 1153058409375531192))) (node (node (node (lf 188423) (lf 3244321) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 117657945423896) (lf 1368103) (lf 1368103)) (lf 106115557138589) (lf 15772459235)) (node (node (lf 5570224147) (lf 3375433) (lf 5570224147) (lf 5570224147)) (node (lf 837765199746654370) (lf 138552827412566) (lf 837765199746654370) (lf 837765199746654370)) (lf 4899512387) (lf 13355929156955920744490)) (node (node (lf 88520954912905) (lf 3408241) (lf 88520954912905) (lf 88520954912905)) (lf 3959857203) (lf 7315497029) (lf 1657386792527724592)) (node (node (lf 12819112095) (lf 1187847) (lf 12819112095) (lf 12819112095)) (lf 66524279021593) (lf 14564384921) (lf 141304224751857))) (node (node (node (lf 630801) (lf 3506473) (lf 630801) (lf 630801)) (node (lf 1035923583015338118) (lf 128654135607336) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 105565935485086) (lf 13134568224772871192612)) (node (node (lf 1677893651) (lf 3424597) (lf 1677893651) (lf 1677893651)) (node (lf 11611234469) (lf 131957099724906) (lf 11611234469) (lf 11611234469)) (lf 1630279) (lf 59930565189677)) (node (node (lf 50031738707987) (lf 3506553) (lf 50031738707987) (lf 50031738707987)) (lf 33538661834773) (lf 114363102478534) (lf 811059)) (node (node (lf 12953329821) (lf 14362402902) (lf 12953329821) (lf 12953329821)) (lf 1531963) (lf 990912328639266970) (lf 3260675))) (node (node (node (lf 918828892453732484) (lf 3522869) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447402149) (lf 12482838586) (lf 128104447402149) (lf 128104447402149)) (lf 106115691323553) (lf 6912794663)) (node (node (lf 17044108140563) (lf 3342685) (lf 17044108140563) (lf 17044108140563)) (lf 11879702699) (lf 40136939708425) (lf 139104127639781)) (node (node (lf 1286173) (lf 139269) (lf 1286173) (lf 1286173)) (lf 846777897163571364) (lf 5839151123) (lf 25233924152)) (node (node (lf 12013838499) (lf 10201735192) (lf 12013838499) (lf 12013838499)) (lf 846779546229620890) (lf 16980353229) (lf 3260685))))) (node (node (node (node (node (lf 548869) (lf 3244303) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 12482723857) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738222026781) (lf 712735)) (node (node (lf 1215997190170869766) (lf 3506487) (lf 1215997190170869766) (lf 1215997190170869766)) (node (lf 101716705222821) (lf 128655343566906) (lf 101716705222821) (lf 101716705222821)) (lf 106115557105825) (lf 1108013067185963174)) (node (node (lf 5838675991) (lf 3342687) (lf 5838675991) (lf 5838675991)) (lf 12819226791) (lf 1477224663142154248) (lf 139104396091621)) (node (node (lf 2214830101) (lf 10201636888) (lf 2214830101) (lf 2214830101)) (lf 3825524759) (lf 14430134419) (lf 141303956299961))) (node (node (node (lf 1089541) (lf 3424537) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 16107044881) (lf 125905692565667) (lf 125905692565667)) (lf 95509714816837451367415836) (lf 6913040483)) (node (node (lf 1187977) (lf 3522881) (lf 1187977) (lf 1187977)) (node (lf 10994736881380318609451) (lf 15435874376) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 13356277955) (lf 1080992019110461608)) (node (node (lf 31337759301653) (lf 3539303) (lf 31337759301653) (lf 31337759301653)) (lf 132503030849705) (lf 129207314768067) (lf 925743)) (node (node (lf 14832607389) (lf 15301910628) (lf 14832607389) (lf 14832607389)) (lf 8120639529) (lf 1540278906820018198) (lf 208915598639164))) (node (node (node (lf 1368199) (lf 3195173) (lf 1368199) (lf 1368199)) (node (lf 6912548903) (lf 131951596797976) (lf 6912548903) (lf 6912548903)) (lf 139100905971869) (lf 15504007331)) (node (node (lf 10403094675) (lf 3539273) (lf 10403094675) (lf 10403094675)) (node (lf 3288703019) (lf 136354072559706) (lf 3288703019) (lf 3288703019)) (lf 5167980613) (lf 129758144512202)) (node (node (lf 119309428072601) (lf 3391859) (lf 119309428072601) (lf 119309428072601)) (lf 417811) (lf 15906480331) (lf 132507057660081)) (node (node (lf 1318945) (lf 11274616839) (lf 1318945) (lf 1318945)) (lf 136901614280873) (lf 6241869851) (lf 17249050817))) (node (node (node (lf 630829) (lf 3260715) (lf 630829) (lf 630829)) (node (lf 26940786663433) (lf 105565196386356) (lf 26940786663433) (lf 26940786663433)) (lf 1441187618913452080) (lf 130307766132901)) (node (node (lf 3557007381) (lf 3408215) (lf 3557007381) (lf 3557007381)) (node (lf 15906250925) (lf 138555109113976) (lf 15906250925) (lf 15906250925)) (lf 12027664485213765386246) (lf 62129722662957)) (node (node (lf 120407194837147) (lf 3391869) (lf 120407194837147) (lf 120407194837147)) (lf 11363464596172608782356) (lf 14027448525) (lf 2023603)) (node (node (lf 2885984291) (lf 15435874311) (lf 2885984291) (lf 2885984291)) (lf 1414162721943142426) (lf 6241869853) (lf 3449251)))) (node (node (node (node (lf 548899) (lf 3391763) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 589841) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860085) (lf 14832836769)) (node (node (lf 1302663) (lf 3440955) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 12885491776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595545776) (lf 1108012517094375590)) (node (node (lf 84023517438318590189256710) (lf 3309923) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 62126769446959) (lf 1486237360156401730) (lf 139104396091565)) (node (node (lf 6241361941) (lf 12080685108) (lf 6241361941) (lf 6241361941)) (lf 1396146674166186006) (lf 6241804357) (lf 141303956185273))) (node (node (node (lf 565253) (lf 3162395) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 16912449553) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472891) (lf 7181492323)) (node (node (lf 1204243) (lf 3457347) (lf 1204243) (lf 1204243)) (node (lf 102815948431523) (lf 16912449608) (lf 102815948431523) (lf 102815948431523)) (lf 13624729795) (lf 1925227)) (node (node (lf 10330428900450345598996) (lf 3244397) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 132504104607917) (lf 1053962173398212802) (lf 843823)) (node (node (lf 2214846487) (lf 15704563818) (lf 2214846487) (lf 2214846487)) (lf 66524816023605) (lf 1108004270019068102) (lf 141304224653501))) (node (node (node (lf 79790579942186610048679940) (lf 3211559) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 102265856147496) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401632412) (lf 59930162520133)) (node (node (lf 12013723795) (lf 3342667) (lf 12013723795) (lf 12013723795)) (node (lf 3288703013) (lf 131956697071716) (lf 3288703013) (lf 3288703013)) (lf 97926681079912863791333380) (lf 1062978719843958954)) (node (node (lf 7969822186296669536392) (lf 3539315) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12148170915) (lf 14832738501) (lf 1153054011597586640)) (node (node (lf 10625612834976808796176) (lf 12482723847) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 136902151184537) (lf 121510733439179) (lf 17248952513))) (node (node (node (lf 1679505) (lf 3244337) (lf 1679505) (lf 1679505)) (node (lf 10920724719606218145828) (lf 125356405981236) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 11806208974138999439392) (lf 1062977070778040484)) (node (node (lf 99516339626131) (lf 3539287) (lf 99516339626131) (lf 99516339626131)) (lf 8707709976289488486564) (lf 127007486173379) (lf 68726792429613)) (node (node (lf 102815008776339) (lf 3506557) (lf 102815008776339) (lf 102815008776339)) (lf 103916265447603) (lf 1728595) (lf 135255098540210)) (node (node (lf 3422871587) (lf 16107044871) (lf 3422871587) (lf 3422871587)) (lf 103916399583387) (lf 8389369885) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 14630469649) (lf 55528894341157) (lf 55528894341157)) (lf 35738221977629) (lf 17248755873)) (node (node (lf 1695903) (lf 3195197) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 126456722931776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602263833815416992) (lf 136905372803303)) (node (node (lf 118208171532435) (lf 3457381) (lf 118208171532435) (lf 118208171532435)) (lf 62126769446953) (lf 120410416455883) (lf 9298240007368016167084)) (node (node (lf 10537361557) (lf 12885991488) (lf 10537361557) (lf 10537361557)) (lf 4362543157) (lf 186923151409220) (lf 1153058410315186360))) (node (node (node (lf 1613957) (lf 3490077) (lf 1613957) (lf 1613957)) (node (lf 8412526037914533249156) (lf 102264782405656) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100906021037) (lf 7181459491)) (node (node (lf 5570207763) (lf 3211591) (lf 5570207763) (lf 5570207763)) (node (lf 129204361715875) (lf 128657222615126) (lf 129204361715875) (lf 129204361715875)) (lf 15235375299) (lf 59930565173323)) (node (node (lf 84122774184073) (lf 3285391) (lf 84122774184073) (lf 84122774184073)) (lf 8855301943827497320592) (lf 6241787981) (lf 7584194609)) (node (node (lf 253975) (lf 16644087928) (lf 253975) (lf 253975)) (lf 35737953443865) (lf 1108004270018969750) (lf 1153060608667254972))) (node (node (node (lf 756683911430455428) (lf 3408169) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 783718705347707014) (lf 119858042454056) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115691405471) (lf 1603340847750594628)) (node (node (lf 1220629) (lf 3342673) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 131956831289446) (lf 7315234853) (lf 7315234853)) (lf 125357547602052) (lf 68727060930667)) (node (node (lf 50029725442067) (lf 3424633) (lf 50029725442067) (lf 50029725442067)) (lf 837768498751226002) (lf 14027448523) (lf 1153054011328954544)) (node (node (lf 12953329823) (lf 589831) (lf 12953329823) (lf 12953329823)) (lf 1116998273120764056) (lf 120960977617098) (lf 3195139))) (node (node (node (lf 1417373) (lf 3424565) (lf 1417373) (lf 1417373)) (node (lf 10920724719606218129416) (lf 136351522422836) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691389105) (lf 1062977070777794724)) (node (node (lf 810733704834072708) (lf 3490139) (lf 810733704834072708) (lf 810733704834072708)) (lf 401455) (lf 1035941177349128326) (lf 139104396091627)) (node (node (lf 837756402579759250) (lf 1105925) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916265447589) (lf 679955) (lf 136356019618006)) (node (node (lf 87650737709102135901454371) (lf 16912449543) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855787295844221098) (lf 14832853149) (lf 3178765)))) (node (node (node (node (lf 1335443) (lf 3227927) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 15435874321) (lf 95119098552483) (lf 95119098552483)) (lf 68723570810925) (lf 140752254009504)) (node (node (lf 139273) (lf 3375425) (lf 139273) (lf 139273)) (node (lf 58827831894059) (lf 138551351017536) (lf 58827831894059) (lf 58827831894059)) (lf 5570601027) (lf 132506789388457)) (node (node (lf 963857191810515078) (lf 3408231) (lf 963857191810515078) (lf 963857191810515078)) (lf 91882494649641645356941328) (lf 129207314784459) (lf 9298240007367613317292)) (node (node (lf 12684894365) (lf 14362386518) (lf 12684894365) (lf 12684894365)) (lf 4362543145) (lf 186923151294484) (lf 2072701))) (node (node (node (lf 319495) (lf 3277089) (lf 319495) (lf 319495)) (node (lf 2751782947) (lf 119856968712216) (lf 2751782947) (lf 2751782947)) (lf 139101174472885) (lf 15369789635)) (node (node (lf 3422773267) (lf 3408201) (lf 3422773267) (lf 3422773267)) (node (lf 1053937981860438178) (lf 125358956118106) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530236715075) (lf 130307900334283)) (node (node (lf 101715631349909) (lf 3441009) (lf 101715631349909) (lf 101715631349909)) (lf 3557187619) (lf 7315628109) (lf 141303419347177)) (node (node (lf 10671579287) (lf 1105937) (lf 10671579287) (lf 10671579287)) (lf 106115288703145) (lf 136903762043033) (lf 17249050873))) (node (node (node (lf 237573) (lf 3522857) (lf 237573) (lf 237573)) (node (lf 1384489) (lf 131952670539816) (lf 1384489) (lf 1384489)) (lf 105015844126878) (lf 1603340847750348836)) (node (node (lf 3556941843) (lf 3473749) (lf 3556941843) (lf 3556941843)) (node (lf 12684992683) (lf 136355146301546) (lf 12684992683) (lf 12684992683)) (lf 47833655337027) (lf 68726792478797)) (node (node (lf 10404224882845128286226) (lf 3539321) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 29140480991253) (lf 1712209) (lf 679987)) (node (node (lf 12953329817) (lf 14630469639) (lf 12953329817) (lf 12953329817)) (lf 1414163272303001642) (lf 120410617757850) (lf 3293443))) (node (node (node (lf 253969) (lf 3359031) (lf 253969) (lf 253969)) (node (lf 101716705222823) (lf 117660227125306) (lf 101716705222823) (lf 101716705222823)) (lf 141300197744817) (lf 1612345298024710182)) (node (node (lf 1677910035) (lf 3162463) (lf 1677910035) (lf 1677910035)) (lf 11879702695) (lf 44535120437257) (lf 130307900350669)) (node (node (lf 2214830107) (lf 1187845) (lf 2214830107) (lf 2214830107)) (lf 846777897163571348) (lf 6107586627) (lf 25233924152)) (node (node (lf 11476983971) (lf 11274616849) (lf 11476983971) (lf 11476983971)) (lf 855786745484361882) (lf 16980353181) (lf 3293453))))) (node (node (node (node (node (lf 286727) (lf 3260687) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 12483436602) (lf 1351717) (lf 1351717)) (lf 68723839311931) (lf 192420575363102)) (node (node (lf 1302673) (lf 3522871) (lf 1302673) (lf 1302673)) (node (lf 128104984289445) (lf 131953878499386) (lf 128104984289445) (lf 128104984289445)) (lf 141300197728417) (lf 1044962122311188646)) (node (node (lf 2080563219) (lf 3514795) (lf 2080563219) (lf 2080563219)) (lf 855780697969082534) (lf 1477224663142137864) (lf 132507057823949)) (node (node (lf 4093911069) (lf 11274616837) (lf 4093911069) (lf 4093911069)) (lf 3422871575) (lf 14698569923) (lf 136905775456473))) (node (node (node (lf 73733) (lf 3473689) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 16107315312) (lf 125906229436579) (lf 125906229436579)) (lf 106115557187765) (lf 7181475939)) (node (node (lf 1319057) (lf 3547567) (lf 1319057) (lf 1319057)) (node (lf 96218878664867) (lf 15704342600) (lf 96218878664867) (lf 96218878664867)) (lf 13624713411) (lf 1117020816129425576)) (node (node (lf 18143619768329) (lf 3391851) (lf 18143619768329) (lf 18143619768329)) (lf 132504104607919) (lf 981897982156300482) (lf 876647)) (node (node (lf 8117414157133615939732) (lf 15435874309) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8120639513) (lf 119311441748167) (lf 1711436585126035516))) (node (node (node (lf 1630343) (lf 3227941) (lf 1630343) (lf 1630343)) (node (lf 6912532515) (lf 136349643374616) (lf 6912532515) (lf 6912532515)) (lf 7084401006900703232156) (lf 15772442819)) (node (node (lf 12013707411) (lf 3162443) (lf 12013707411) (lf 12013707411)) (node (lf 3020251173) (lf 138553095848026) (lf 3020251173) (lf 3020251173)) (lf 55530505183301) (lf 129758144512170)) (node (node (lf 6789122479188201341064) (lf 3424627) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959840803) (lf 14027432133) (lf 141303419314385)) (node (node (lf 35736342749209) (lf 11275395112) (lf 35736342749209) (lf 35736342749209)) (lf 136901614280857) (lf 51133398278171) (lf 17249018097))) (node (node (node (lf 9887797121271134814212) (lf 3309867) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31338833174537) (lf 12080185396) (lf 31338833174537) (lf 31338833174537)) (lf 1441187618913452064) (lf 128108474179749)) (node (node (lf 83417800140907063963435012) (lf 3424599) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12684992677) (lf 12027736542807803314182) (lf 68727060930637)) (node (node (lf 102814874558611) (lf 3416479) (lf 102814874558611) (lf 102814874558611)) (lf 11363446580124630417428) (lf 16174948559) (lf 1859795)) (node (node (lf 3422855203) (lf 15436144742) (lf 3422855203) (lf 3422855203)) (lf 105016045559963) (lf 68725718605901) (lf 3482023)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490067) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 1187912) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860077) (lf 17248788689)) (node (node (lf 1433735) (lf 3506491) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123428) (lf 117660629778496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595545760) (lf 132506789404901)) (node (node (lf 87421443301523) (lf 3375461) (lf 87421443301523) (lf 87421443301523)) (lf 35737416605737) (lf 1486246156249423938) (lf 139104127590605)) (node (node (lf 6241624093) (lf 12482723845) (lf 6241624093) (lf 6241624093)) (lf 170428060712982) (lf 6241804309) (lf 141303956054201))) (node (node (node (lf 1122437) (lf 3195163) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 16912621692) (lf 125906229502117) (lf 125906229502117)) (lf 103916399665325) (lf 6913024067)) (node (node (lf 1543675923) (lf 3490115) (lf 1543675923) (lf 1543675923)) (node (lf 129204227498147) (lf 119861129461846) (lf 129204227498147) (lf 129204227498147)) (lf 14161600707) (lf 7315742819)) (node (node (lf 10330428896601853558792) (lf 3309933) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 132504104607913) (lf 1679437) (lf 1648379043383132206)) (node (node (lf 270367) (lf 16107044869) (lf 270367) (lf 270367)) (lf 31339638497305) (lf 972895731106496662) (lf 140754468831452))) (node (node (node (lf 79791760533807327459983364) (lf 3227943) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127004935774371) (lf 105564391079976) (lf 127004935774371) (lf 127004935774371)) (lf 9298010295745849426076) (lf 59930162520101)) (node (node (lf 12013756563) (lf 3178833) (lf 12013756563) (lf 12013756563)) (node (lf 4094042157) (lf 136354743648356) (lf 4094042157) (lf 4094042157)) (lf 125907840311491) (lf 129207784521898)) (node (node (lf 7969822190145161576584) (lf 3252619) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12148170899) (lf 15906480325) (lf 1153054011597586608)) (node (node (lf 10805829789) (lf 12483354682) (lf 10805829789) (lf 10805829789)) (lf 136901614182553) (lf 121510733439131) (lf 1157563659344281792))) (node (node (node (lf 1286277) (lf 3309873) (lf 1286277) (lf 1286277)) (node (lf 10920688686960707141640) (lf 126455917625396) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115691421881) (lf 8707908163813707907236)) (node (node (lf 99516339658901) (lf 3359067) (lf 99516339658901) (lf 99516339658901)) (lf 1433647) (lf 127008023044291) (lf 110016382146554406048989228)) (node (node (lf 120407194820755) (lf 3539325) (lf 120407194820755) (lf 120407194820755)) (lf 101716973740197) (lf 712787) (lf 16712130791)) (node (node (lf 6644097059) (lf 16107233392) (lf 6644097059) (lf 6644097059)) (lf 105015911276699) (lf 12839492372788972978204) (lf 3178761)))) (node (node (node (node (lf 1204359) (lf 3227925) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 14630920282) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723839311925) (lf 140752254075088)) (node (node (lf 1695919) (lf 3277117) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 128655746220096) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1597507) (lf 132506789404841)) (node (node (lf 711652314142883974) (lf 3506533) (lf 711652314142883974) (lf 711652314142883974)) (lf 91880723694654925561987088) (lf 129206509478091) (lf 8855504637150434525356)) (node (node (lf 12684861595) (lf 589829) (lf 12684861595) (lf 12684861595)) (lf 3825639465) (lf 186923151409172) (lf 1153058410315055288))) (node (node (node (lf 1105927) (lf 3178785) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 105563317338136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100906021021) (lf 106993846205060452603936802)) (node (node (lf 1812127763) (lf 3227975) (lf 1812127763) (lf 1812127763)) (node (lf 129205167055019) (lf 131955757547606) (lf 129205167055019) (lf 129205167055019)) (lf 8338874188302428700867) (lf 59930565173291)) (node (node (lf 101715094462613) (lf 3309935) (lf 101715094462613) (lf 101715094462613)) (lf 1466419) (lf 7315529805) (lf 7583965233)) (node (node (lf 10805829787) (lf 16912449541) (lf 10805829787) (lf 10805829787)) (lf 66524816023593) (lf 1108003719927611542) (lf 139104060407996))) (node (node (node (lf 237585) (lf 3424553) (lf 237585) (lf 237585)) (node (lf 1035920284480454790) (lf 125355600674856) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 105565935583406) (lf 1603340847750594596)) (node (node (lf 15944596496403) (lf 3375445) (lf 15944596496403) (lf 15944596496403)) (node (lf 7315365933) (lf 136354877866086) (lf 7315365933) (lf 7315365933)) (lf 1026932878448541828) (lf 68726792478821)) (node (node (lf 50031738724379) (lf 3449251) (lf 50031738724379) (lf 50031738724379)) (lf 1482805) (lf 14027448519) (lf 9445818463007429755056)) (node (node (lf 106113677893785) (lf 1105992) (lf 106113677893785) (lf 106113677893785)) (lf 1116994424494424216) (lf 120960977617050) (lf 3219847))) (node (node (node (lf 1679517) (lf 3473717) (lf 1679517) (lf 1679517)) (node (lf 97318121824421) (lf 138550545711156) (lf 97318121824421) (lf 97318121824421)) (lf 106115691389089) (lf 1892455)) (node (node (lf 810733705035423876) (lf 3178845) (lf 810733705035423876) (lf 810733705035423876)) (lf 385067) (lf 1035945575395639430) (lf 132507057873101)) (node (node (lf 981871590655615122) (lf 1089543) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973625493) (lf 6107619411) (lf 2039929)) (node (node (lf 11208532131) (lf 16912539772) (lf 11208532131) (lf 11208532131)) (lf 855787295844221082) (lf 139103053766861) (lf 3195149)))) (node (node (node (node (lf 1597587) (lf 3277079) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 15436226662) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810909) (lf 140751985574048)) (node (node (lf 270353) (lf 3408193) (lf 270353) (lf 270353)) (node (lf 58827831861283) (lf 14362001480) (lf 58827831861283) (lf 58827831861283)) (lf 6644342851) (lf 136904835899561)) (node (node (lf 1253401) (lf 3424615) (lf 1253401) (lf 1253401)) (lf 106114751783085) (lf 120410416439491) (lf 7584178279)) (node (node (lf 14832378013) (lf 14630469637) (lf 14832378013) (lf 14832378013)) (lf 4362543129) (lf 1761367) (lf 68726792364093))) (node (node (node (lf 581639) (lf 3326241) (lf 581639) (lf 581639)) (node (lf 56627600613411) (lf 125354526933016) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472877) (lf 15369789603)) (node (node (lf 5570256915) (lf 3424585) (lf 5570256915) (lf 5570256915)) (node (lf 1053944579064430763) (lf 126458467762266) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5167947843) (lf 130307900334251)) (node (node (lf 119307817394325) (lf 3457393) (lf 119307817394325) (lf 119307817394325)) (lf 3557187603) (lf 14027432139) (lf 132507057856721)) (node (node (lf 12819095707) (lf 1187975) (lf 12819095707) (lf 12819095707)) (lf 106115288703129) (lf 16711884953) (lf 141304224751809))) (node (node (node (lf 630789) (lf 3162411) (lf 630789) (lf 630789)) (node (lf 26940786663461) (lf 136350717116456) (lf 26940786663461) (lf 26940786663461)) (lf 1581121) (lf 128108474425541)) (node (node (lf 29139004497941) (lf 3490133) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 138554169589866) (lf 15906218155) (lf 15906218155)) (lf 56629748359235) (lf 68726792478765)) (node (node (lf 10404368998033204142098) (lf 3187075) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538930286629) (lf 62127843418185) (lf 203416228479026)) (node (node (lf 7084274890716363292816) (lf 14630838362) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1414163272303001626) (lf 1810525) (lf 3326211))) (node (node (node (lf 385041) (lf 3408183) (lf 385041) (lf 385041)) (node (lf 128104984289447) (lf 119859250413626) (lf 128104984289447) (lf 128104984289447)) (lf 106115557171377) (lf 128108608643271)) (node (node (lf 47830433718291) (lf 3244383) (lf 47830433718291) (lf 47830433718291)) (lf 12819243183) (lf 1477224663142154308) (lf 130307900350637)) (node (node (lf 1946378261) (lf 1089553) (lf 1946378261) (lf 1946378261)) (lf 828761849185206420) (lf 6107586579) (lf 25233924152)) (node (node (lf 12013854883) (lf 11275477032) (lf 12013854883) (lf 12013854883)) (lf 1548349) (lf 1135028616763637916) (lf 3326221))))))
set_option maxRecDepth 524288 in
private def p2474028 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x26cc62389b30fd20e4c5fb839d130e1a845fd89ae97ef25cc4c18bed8b7e1e623f4c9b317da1fa242bc7ed123619f23f4c85713162fdc3f4899a98d716fc3cb47e9805600a419c836710f21fa446f8bee97ef25cc4c185bd0ee21e5c3b88973130616f442b898b005600a41e683cf1326261c19c836710e61f8c42a87930056009c5fb4bed9366215c4c587cb0f7a1f1c4c989b717da26ba634c971121d313e015802718d9239e4ab88e690af215c4b98983078e00ac0138c4f132631a46318c6b18321dbc4d38bef11b223743f187e710aa245461889a30d3e261c636c24504e131ae4b985bf1305238e4b888e298d3311c627c857189e2e4e4b98983078e318c2df87970ede269c5f788dd0fce24546308b9298c716fc3cd4c4f90ae2e5401580270f8e318c4d78987062a313c13a4b9592e6260c1e385bf0f321dbc5ca4bf797ee09c242bc99b0ee225cc4c183c70b7a1e5c42b8c4698cf0c5413a485793361dc44b98983078e16f43cb88570f3131965b0890e98c31a5434d8c4198c2269a5fdc6990e46269a42bc973130616f407c897d12ea00ac013802518c6261c5fd89af062a09d442b87e5114211ac02a81c5029d2fee015802717f61a5434d8271134e31044d14c638d322e524b9c10512e5318661889a298bf1d8462ec22d0d3a19b262dc5650aa522564b0889498a711142218c5298b318ec3b64c57805600a419c8bb298ab08b434e863b0de619b25e4c3bd1791314e385807a91fb257c47e4aef95de1db2609c34b084e0dea4bdc3bd065e122a4b9cc13020226cc1d3802d00521df44a889530fda1f8c43e88d90b322dbc3ae897b12e60e2430382f9101724143f0c0850fc2202a609c1051825314620683de989f265c016802710b61fa446185a30a0531363b486c6989705cc2ee4c498b0216c2609c99b0b7203e44cd89970ee2304c0168027182323643f188bd1821311e3e58992988b0ce41b34c438a12172a609c02d0052304a620cc23186130fe383807a987b10f43d9485d8fd6217261dc6f30ea130e64ab8856986f30ac3d24c35974e2d72619c6d10f4530c6016802b171130be3838756985b1c2c6034c2b95ea21d2614caf511b5309e2708c258c4a19f25cacb95134d308e6048854984330544114c1f860a026260ec6950f25306e60a889e98330f043cb4c1792b61df260ac96710e5304e2cc856d0b6130462da84db0a05303e3b88c0d8b721e5a605c8bd1813259c4884c078e1a01ea602c1331807256c414c9071051300643e897111392ffe3f28954905b257c4164bfd92aa255c4504bfb8d2a1a844d38245130d2fe61a583f6900702140af8803105f25844174bf78056009c1228275134e0c5434a89ae97eb0cbc2494bf388660fda5f6c02b0052105c1b5887317da21d25f8c8030e4a02125f7c02d00522faa5f6c7e30fca227c4b484650e6a1e8a5f5c56f0b312fa620387a497cf21dc13888598fce21625f2c75f10e225c44a14be38e2201ea5f0c69917bf0f2c3ca4bdd8f4a2f6e4a98bd992ce25925ebc7710b721f2c3c94b6f805a00a45b74bd590fa1fb4429827097a70f043ca4bd18eba16625e7cb0910e12f365b68270970b2e1442c4bcb87122e0e5c1887c97930cbc24a4bc796d20d8a5e2c40107b92f0e29285dc9783200c396808490f71fac43d4bbf87960cbc14a4bbd8ee22eee2dc8b66977323643f18bb792a61df25dac43f00f52ece3bf895312ce21cc1b34bb18b322ebe3f488de975b1efc3cb4bab8f7a1e5a5d4c4db0b652e9e2cc8ba5922a250446e4ba391be2e864838878973f22f45cec96711b12e6e3e48b9297330f143cc4b97966621da5cac7c717271c8c4d74b918dc2268a5c7c9530fc623642cc4b8d96c225425c5c95512ae24f25c4c6250cb12e1e4608b85928225625c1c7ed16d5213e4a7884e97030f74444c7ed11112dfe19d8b7d805600a41b34b6d96da21625bdcb7710b52de6348879296ef1fa44614b758df61ec25b9c3c10f921e5245bc94f116d2dc6316875e96df15c42cc4b6d8fce25643bf4b6b92a21dfa5b4c77f167f2cfc4394b678f8e1e4a5b2c83310cb24d44324b63867610341b14b6192e2246a5afc54d00f52d76264865896b7189432b4b598ae21d7a5a3c543168d2d5e338866d0a9e1c2403d4b558ce219b42a784d096a70ae43674b51849e1a643444b4f8ee612b42ac84f2969b1dbc3b64b4b8a8a0b7c03d4b49847608125a3c5450f5d2d163b583eb0bad2d0e15483f89683244459fc96712a52cf644189219282248259dc24704922bee57d800e967303542cb4b3782e6175a59ac9590caa2cce3f38914966304141c54b2f848a0e22596c7e310e60d92595c6410ed92ca63ea800e964f1f8c46c8596964b19cc335869f04612c36007821516192c8e2fb807a964310dc5824b1f86a20d4c0114b1d8d8e1b3c175854500f52c6e18282049633200c58bc0670fef1f5c3fb4b158fa603743e8c7d1001d2c4e32385250d992c460728b0f801e2c3603387d112be1fd2585c951161325c443e4b079002257c4674b058e061c0403d4b038696109c1fb4b018dc22bfe20b87a295fb147c25b4afb810a1f544b0880295f3200c0424af78f422bd63f2896895e7250c4b8895095e312ac25386c495df160c2c2802295db093c3444aeb87421df2574c22d0ce12b9e1cd83a114c9) (ReplayFast.packedGroup 6 0x229451583ff01aa33343f18a03076624465b4836a8fc70ffc51186270cae244448987e30fca254c4b48ce7087a282c681c3b90efd33fe66a84c9174d22966978a2319fe229436886d31a05229606a8ccd1446189c66f47eb8fd62292684c727143d33fe06a8ccd1446189c51786d719bf283c2b784c9174e196a666ca23040e337c3f1882310fe31dc5158d2b1416333469389ff0426280c67f834b06fe03542dc8a130b7e343c4fd4cff8c4e081c69389ff0426280c5058a071a1203542dc8a13141e15bc264859911ae1fb44a18cfe9a1f0ed40828d0e9a13081c05380a506fe0cdc1ce838b01f2051c4fd8d091a5d333663b8a2b19be1f8c43f83931a5a280c1e389fb199a281c1a0838b020a34be2dc8a12999b31dc5158cdf0fc621fc6968a03078e27ec1e289ff0f221e3c1c98823040e0d2c6978a13020a343c06a838119ca288c666862707fe10cc517865515ea341a697cc770b7228aa696c7910726081c05480a5042627fc148823b06720e22695cc77145634ac1e583c113fe084c5014d2b9446081c63b8a2b1a4e27fc1098a0318261f2c05480a70112021c22e84929a530d041c54d278152029414b86a10d32289c38f8a1e95eb2bd44894c7798ee337a692c4c70ca9348625e84dd0a05343e097804b141d3436082812e9a130cdc5984d018da233a63e087ae99cf34245114cdf99be33a44ff82131406251446c82071446339c6728d0c99cf288c103891119d227fc1098a031a1e337c31389450ade33f46738a2f0b3e34042e04ce78c4e339a689c3ff1a0d34060a18d010701337e50985bb1222288c3138d211222343c67489ff042608441058a1319be280c46c89fb1446192c50784c91a26177c692843d07b13496036806b0f661edc1ec87c30e2d348e122867c99bf2444511862719be34865178ce78dae339a66fccdf0b7627ea68cc5730aea2c3a66fcce913fe244446c8a230426280c1058211040e189c68e8d211a32337c5134d21937e260406a8d0506fe125c68fc34d069e008a68ec6270db2346e26586549a3302ac05387c1141e13242ce8d178bbe187268ac06913020dec1c1834f01e1344e31386550b3a165436c8d129a1f2444511862719ca343a689c5731a09344643e89711041343e32a86d10dae1b4c5178d039a06289a686c6270ade33f42cc8d0b81aa0dfa666c0ab01521b443698ccc9a1328bc683c6d70f4534164dd897d0136036c0708b0e9a0702ac05487bb0ea534062198a0719ff0d043af4cfd866e1d7a679c3ff06f533a61038a230c4e02a40528cef143e33a45158699052e1e3c6798cf9815602a43aa4ce999de287c4888207144602a4052808900d633a467c82910476093c15e82971446192c4888cf919f6289c1c980ab01520224043806d00d61df44a887ed10fa33f422d8389066e0d0450387510eaa1c6c3d683f499fb244467d8a2719f2189c32a80ab01521b4436b87570f8628ba67dc6270da6195267cc6270d2e19543698a2699d333a45114b298b4a13ec09747d592c21f523ebc7d709862ca258ccb19010933de26d85a499d3194c4888ce899eb0a8435d4cf3944e1b4c4888ce699e30ce41c54cef8e4e288a676c6d10ea533ae06f836497d7038c5f54ce98c4e339e32a8ce58992283a48dc91b0fda25443bc4ce38802119a670c3ad067610041b14cdf941e33763698cd48feb1fd40334cdb882e0eb457bccc90f49255657b895499b315bc66bc0e30b2d3356264865499a70ecc3be42a185ee0a82668c0e30fa72e9c32a47d18fa61f42667caf711b5332e665895a999b1d5c5134ccb975e165a664c969198f1f944aa877c998b1e84661cc7712c9330620b87a4997f038c1b24cbd899232ee32a8cb995ee244a65bc4c90caa2e942ca4cb5810a1cbc4048903126d329627a85b6918f1db42598ca50b9a1eba26bc95f118d112e253854109ad11262258075089130be2b48c2e9967033408b4bb588822ed2658c54b0a8e19aa657c5810bfd32b61298684994f329c655c5fb0e1e1eba653cbe3194d32a60ed85fd0c35329e3d787b10bfa2ed2652cb470a4d328e27886829943154403d85fd0e35327e2a684d0993b1dcc2778682993716e45584c998b722a7a64bc0a70156284c2dc861e9923323438787111921325631c867099273234386870b19232c8c03d8c8f88821eca646c7af0f6210fc5914c8b875e32260258132990f06e40e08490964717e45914c858aaa1d52641c43d06f93046608899b18fa0e12608c973130616ec07c8c49133e265c016802718222dba603c19f0aa2301a640c3ad0ef931fe5a0877898fb31e45f74c7b8b3231e646c8c778fc631d64a98778918325044604c73874a261a638c6d10cd531be11d868c98db2ee45f74c6593561b5c4d14c6385ea11aa623cb9d12a52fee173807a97ef188c5cdc23b0d092e561e387968fd30f1c3ca438593661fa45ca838497272e742ce438597362fdc3b8876f1336269c1c28b9313160e5c4c3869f18ca268a5c9c7711726266a5fbc973130616fc1c9879697370e4c4b98c6313052e563f489b3172a2fdc3b789a7072a2e6c4c94bf797ee311c4c987c9135e0e5c5fd8986988f0ea44c3869f0d321a844d189a7135e30c448987e512d22c043de89b697ef0e4c5fb4b959366262c6238783172931964cb862509c230c4632867c988f)) (q (ReplayFast.packedGroup 6 0xfcc3b64d398cde177c34886951436289c5078d93145e34de370856f1a5f1324684cccf0b2933e633785df144633e434886951436289c50786270da615bc65b4cf999f21dbc3c987c71a6e288a67cccf90cde18e46974cf98cde34243058cf91a71244e4ab89129a7301b40358d930e321dbc341866f0b3e26fc04584f3094a19ac697c7e3143534263488d09143520964ab88248cdf1afc2f9866e918734e4461466f9a9e19bc6978a2a9aab1f2460c4d538d8617726a7ca130cde28ac3b886bf0b0216c407c85ad145e02ac05385df0c3e1f1c3e58a0b1a8a280c51385810e4636a450f84ef1b39351619c8cc1072a36b258fc41701c60eac660896912ae236c43a83650eba165a45fc6251aa521f64ab88be8cdf284c6c98a2f0cde289c2ef887d163e1dec6a1c0ab0152254c4b3896519da1e8258fc87d0156029c1d389fb0b76187a43eca2f0cde289c35f8581015602a42ef8d45163e1dcc30585b101f2283c3be895312a2259c4b888d912ca21f43d0838b0da21d743a885950d1e350a58fcb1f1a8b19bc51383a10f9a282a58fcd4f01f2287c517866f144e02240438b1f0f9a282c22d8cc90eca1d8435f85df0f4a2fa41ff8a0707ee17446a2877a963f287c51786bf0b0202240358981137e022c2ef85b70efa254c4b384f512ca12c43d086d10e4e2c7c5114d4f943e28bc35f85810bbe353c6d88a0b0742182c2d68cc9074236bc5038cc114060d2c4df808b1aa936c633787cd144d36be5f483411b5b25a46d5c8810715353e3b28761145e19bc51386bf0112021c2ef87cd1416116c1d0877d12a635144b385d112ca1e945f483ff1a9d221e4538886963f1db436286c70a4a080c58f48a5803e032c452466f8d7e17cc3374da98e461c8450f86411445369e116828c9b33021c0348d6f819e05d2439c0e30b3919be6cc86bf0bbe28bc30585bb0e46287c3b989fb0eee160405480a7010e26044df806d074e1de46b789531446259c320896510e61e843d289550da20ffc50d8da51b3a1344501833901c633041b38a0b040e1254337869307ad36963b9801f09de045c2db4da38c4a1b8466a4d9f8dc21e826cccd93145e1afc2ef8d990e46287c3bc85810ee616b4277895312a2259c4b8896510fa35ac51186411b3e0e6c6ce8a029b4313242ce4d9f9ad6288c320877301f236746788a029b3b26044df8d1f0ed9366e1e4848a9b331afc2c085b11b2f1dcc6cac723143d364e2f986be9a87132450d46bf8156029c034806d142e1afc2ff861f0f821eac51386011426022c03687231a86287c29384b31b231dcc6bb4d8f924223a26c6c3550ed930763b78c1c9b171b846624d89849e1a126c3c721144535164a9896712ca1e8439386d11a892f761ff8bdc9b0b0d2c62c4d838d221a126c0c6610ed935de27785ac9a7b02ac053861e927f250449f4ca58f7a1e4a58fcb1f0575311e3bc8c470b292e861a7876c8d7f285c034806d0bbe182c6bb8a13192e16ec51585ff141e27ec2b883a71b021afc50d48df8c7208b43498670918f237c5d083648d7f27ec2b88a2b0bbe0e9c3bf895312ce23642ca84b9128a351c50186bf0ec21dcc50f88c70e0a2bbe3918a26918f02ac05487530cd6356433946bf930226fc04588c70c461d9c3b486390c7a18fc3af8ca50046032c35f8d3c918f022c4638a2315de1c1469b4aef930226fc3d8867306e2089c57748c78df61ec4362867306e2231a6c0c4c91aff2ee42ca4d7d8da635d269dcd3b071534f61a08d3c9af72c2446b4d7986760d926bbc601142d31de51186d318ee35d631386569ae71a4c3354805900a02126b8c4e10b4935be6618d6a9adb1a3c33546bf8ed20224043806b08b6117421683fb0f621afc15e4d6b8daa1e826b4c01f02e622926b3c22d07b13596368866c9ac710343d24d6181f2034a4aac77b0dc225526afc96f10f60d8a6aec9550ef52ea607c8ba89ab70ce41b14d59845a1aa26abc21316b535563b684b109e931a6634887c9aa7084c32c4d518b7a2e526a7c3f7140d353636886549a97038c1b3488192ae220248fc957123d35261098363172e2d726a3c0e31997332c3bf4d458d8a288a6a1c7230e42287c5118d418c821b1269fc0d50b3534f65f98a069a7723ac69cc907110934b63be8c471a61344e1ff87a499fb0c541394cdf87761dfa3f6c8e312a11f9e37a87528fcb13242ca47e399be1f8c6668a230c4e02ac05385bf13f6283c071856f09922d74501890f122624543f687e50fce250c4b488dd19fa16542ef861d0f1e1ef41be8d13145d3426696878b199a288c313864b00da01ac507856f09922d7448a87e711ba34242ca87170bbe1eba696ca230f1634b469bc721144d34d62b78594979f2f3c1c54d2b8b1205d266fcccd1446283c3138d2a8fc73334511862701aa1f8c4fd8cdf0b7a284c5078d2b8ade132461a4cdf9456288c6668627141e31fe63f8b5c8fc7035466687e31a56337c5154d33878a1e52698c56f0b2d337e5118627199a337a696c06d00d6192c38d80ab01521d4a695ca230c4e349e63f86569a1f1e045a0865695e71d7c579877e9a131a546844ce78be61eca66fc5b919be284a3f1ca230dae1b4c5178a270f821f8a452c5290bb91f8e3f186d114461b5c3d88a2e8fc7288c3f186d10dae1b4c5178a27015602a43e087528fc7) (ReplayFast.packedGroup 6 0x6c04c40198032026200bc0170131008e4f7802292af276c011494f93a6008a4a6c9f70045252e4f98022929327ac011494793ae008a4a1c9cb004525064e18022926b279c011492b93c6008a486c9c70045242e4e780229213277c0114907937e008a481c9bd0045023e0478022811b02340114047808e008a022c045004501060208022806f00dc011489b92ea008a048c0910045010e021802280cf226c033400f9136003a41fc89b107d021648180848fbb240c3ee47fb926a1fea3efc9350fbd1f6e49a87da906b253c41a47d9929e1f62423c94f108d20764a7881c902f253c40b47f3929e1fca31bc9610c6d23e64b0892a91eb258447c48c992c22322430c96110c121164b08844902b258440a485f92be217a425c95f1095206e4af881a9157255c45548f192ce3722407c967101d03064b380c091df259c478488b92ce222a454c971115120264b88808914f25c447741f5914e07d2403c8a7100d224645388909057229c415480d920e20320c8c90703211ffe48387fe91d7241c47a48af920e23aa251c94109451d7e4a6875e915b252c3af48ab928e1d7a454c9430ebd21064a4875e8c6f242431b4835921618da408c90d0c6d128e45684a2901f22ac251480d915e128a404c8a9094507d642081f4832320d40c840c1901a0302403c81101811ffe40780c0810b202404247fb900e0212033c7ff00cd1fe63fc80668fbf1fec033400f8fbe003a3eec7dd001d1f6e3ed800e8fb31f640074b538c922d4a725c62716b12d3e0238b4e967700f459d4c07814e301a452c589114939261d98d469b4b006c6d24d698b1235a2649c7c319252e363128b8c9c4718ec7114c538e0a314a5efc69f17bd2fce1a58bf2995b19146564ca98f8a32a262bc39b18ad043601d810c8637028418d4e478c821b3a18cc0a106310c76050831c839b027c0e641cb813e072a18bc0a1062d086e015821a842f00ac10b421980560862125c03d0495139601f84e489d300fc27444e7807e139a266c02d09991586051856096a319145a8404f804e013a026c0270099158e051856280a3009c02840e78052039a722c3c1182537be1de8dee98771a3c61d4c9f806a327a659c043196513ce02384f289ef011c27b44f9808e13e227ac04709e9135601a84d480ab010402a456b815615aa079c03101e503c601880f081eb00c407a433381520cca198c0a90661077e05381de80a7010402941178086045a08dc04302350466021811884b3011412c4255808a095208ec0430239134601a84d081ef00c407b433581520cd211cc0330471095e022825684b7011412d44d3806a134a26cc03509b108de0198236846700cc1194235806608d2118c033046137e60188df89b6715046d9444b806a112a721c69f0f3133de1c7838b04761d7467b868a9c831d6c1a182170cad38fe31d86fd0cd938f603c84509c77148c2ea4e39885a339a71bc4f10d192dc630e861703ba17024a2c967128a2dc271ac6f50f6138ce0eb84949c6308ec5e54d418a463502717c399166138b625286889c4338843be4e2b8476136c3444ca38ee6328a714c36310eb255c43a4e278ee61db2493c967124d2f863b78be09c4b0aa41834e238dfa1b142a0866a9c4325944a94e1f8ad21872603c7b1180e1eca70ec6f70df201ea70dcb050f61386615883f49c2f06343d248019002021270ac5170d89384e16f82bc9c230b541b14e0f85f20e2206fc0df083e0d92706c18d06c91ff603389030ff9382e3ac86549c131dac1fb4e078daa1e8a702c6130ead380e3a7854b0ea938063b885bd0f2d37fe0ed84908fab1f5400747f7862e019c3fb886a989b31341fa4dfd85e60e226fdc2b707e937e6062819501e937de0ff81fd07e925964b389650f4537d662485b10b0a05da583cb07010937ce15c83f48b5f1d8c2d74df18ee21e626f7c22d182537b62c0876c9bd707540b881c29bd31a843ca4de78d3e1e526f2c3ff0f45378e37087a29bc3148425b4ddf87fa0fd40cb8b1c987f1b4439d47158e1230fa389c71300f21c52459c95f116537761a083de9bb701dc03a87169a7717541758197168e01ea22ccd3b1229115e22c809308ad37662fd85fd00f5375e03b8079088d2e363bd8b8d0cf937561bf837b034203c26e9ca85080e2a5a5aacb551ba300d43384cb78c4a32da6e7c39d1b9b0d041c44dcb8d4234ca6e4c9450ebd371e2648aa09b8b2e7c2814c0b9816140a60fc045183d370e2b887e49b831a6c33a4dbf8b02175a5acc4c916b2195459989489b7b084c6da8d569b7707042db44b38bae176425985289b7318943138ad29b6f308c138480192be20026dacb9706c536ce253852898a726946298a6c99cb286c33785df0ade33926d8ca1b0cde15bc46c8a2b0bbe33966728c469b5f0cec1b14d398b2a2e9432c48d99b26236267cc6d70f412bbe18a873a91b328bc3378cf9143e02ac05385df1a72187c2df89fb141e23645774d4f91d2245608285a491b3287c2b784e111b2286c05580a90d361d5246cc0ab015213242ca88d911ba259c4a088bd122a140c6d1804b144e27fc35087549a731f1c67c8aef143d347e4c089bf1a3d30ee05580a9187533e63378cf90d7e34e42cf808900d626fc0458d4e9a5f1b8469748db92ae236a6a7c6410ede1a0c27980210b0e149436785dd0576))) (q (q (ReplayFast.packedGroup 6 0x1bec3db4fbf881638327decbff1d213eee57c8fb990c20a8a7dbc4db0a093ed615183e49f6708241b34fb18df619ca675c33b081633aa7d7c2990d8d3dfe1d88f7e9f5b103c3d182cb07b93eae7ce8ddc9f531bb44bc4fa787ba0f841a4815e979709145e54fa5898a141a7d1c3411e993e865018017003600644a14f9f92a6222c2e283de9f3b06c405b815e9f37012c0984f99905e057a7cbc87511193e5600c890c9f2700644a54bcf870a2f3c5be4b8186762e027c8caf50f453e3e3938ad69f1b1adc1514f8b8052009c4b9812e9f1321e4414812e9f0f36bc7548f8584122c3a7c1c33b1d520d943ef80b11f0320cc0af4f7f96d23b5a7bec33b12d2258c43a88ab11120f7c1ee81f30d720a8c030820f02be3dee06e83689eeb0cec20687fb100220cc7ba8d630f4617ac2f687f517033aa41658b8110e13dd619d896912c621d44448f7507bd3de635c82a29eef03941b44f7586763bec1b280dd02bd3dce2ba80dd0b2d3dc649088409edf18946a444bf900212fc57c4f6d8ede1a327b5c62714e13da6539872314dd3d9e538872114e53d963908a709ec703840994f2d8bbe3cb27b0c4c90a053d7e3128b5c897f1fd425f87d48faf3d744548659068e1f5a7aec62b0c521f527adc3a908020cec4388879182a22245d7889f07be0f74233846503660bdc0be830f10022be43f088370fea20bc48281cb02be181c071857b1eb334c429c85989e7715bc30288a90c5618a479d4f578ae615d43ea4f55897219c27a9c63b0cd93d4631c8e9509de2d527a7c1fd05753d3643f838b1e9703e42d84f499e1a2c146464f47918e34c27a2c4c90b313d0e3f9804e9e83027405082749e7f13242ca875916b93cf617a82f904d9127e24f88f09e771f6c3ec8833100a057c17b83e49e731df44a98b9d19963cde2ce8ec909961fd279ac7b50bae0ffc0a983de9e6715d406e8cca897f15cc25f85949e632ffc4464e7b8716383c73d810c9e5f12e43394f2d87fe1eca795cf0505453ca606e85989e4f1b44786865d0cae13243138999160a2a9a792cab51c02290a791c6410d8d3c86264865c9e3f1c8c54a4b6582be2d941514f1d95263b1c34d872315313c6e4d286fb0e0a26b439089b09e332b3478bc72115953c5654b872115313c4e3138ab49e23038c6d04f0f9916251a786c5f9191d3c2e0718f09933a38044c24f078b0234ea700c3cd1c013c162b9863311553c0e60d83649e03192415786c69dff1dbc3ca4efd8ade22aa77dc33b08163be607283649def006c00b80449deb012c1394eb18ce219ac0fb8eb09de720bc43082a307c63bc6058815e9ddf218457c4ee78c721bcc7734eed8c761bfc3394eeb8096141a774c6391dcf1a3c3364ec1842618946ab872d1d813b961098b691b5d3b8e109865c9dc32b8c76fc72315b1200e17b88029a771ecc3d78d3b0bad3b762648a669db7178473c4ed98972166276bc3b11d530cec7544ed586ce3b4e3ac85910cb13b463918ac29d9f23044134ecd972e0d9a765c8db0b293b262b985750fa13b1e549869115293b160718a309d8715fc3ec4ec18cb22be429d8b169d7f1bc403389309d7b12642744ebb943a279458c4eb98c663ade2be88f08487090c11f8afa9d6b081c6704eb38ce219ac758c2e904613abe382874c9d5b297c74e8ae09d570c542324ea98812083c1b14ea78972081c64a4ea584aa3a8e01081f716a93a862708a669d3f1a6c3364e9d862a0ea42324e9b8d222a9274cc3cd0f353a5e2ae874c9d2b18e43488e938ede1a0a748ce750ef93a3e31c866a9d1b0ec43be4e8b8d2a1e52744c15b161d3a1e40b87f89d0b14f43fa4e83942e006c00b801912113a0619d88f09cff0f343cb4e7d8f5e1ecc2208b049cf7207440244e7847609ca007c03f09ce003c45c4e798996165240ac81501cd39de73b83b7075a292a73bca4f0762299273ac3a50736292a4e9c40113a539ce15586ca9ce3397425885b29cdf101c2324e6d8572377a735cbdb1a0d39a61d383a51461399e1dd804b04e93996129868c9cc70ae470e86c69cc338743624e5f8d9e270c15d4e5d808e010c2d94e5b9b721b5c32a4e59929224ac72bc6270ca937266e48adb0dae2b326e8c0331ba13956019803106fd394e3248e51869a1db2727c6430d0539361be8383069a08ca02ac0a500a939061ce839f1461372636a86e1159536960828a3c994f191c3248022993b0b643634b519ac61e843708a6c93ef1aac34249f3881a1b844ed89ef98561e8a4f5c07702e9279e01980310705278e02380450d19277e36289c30e3926fe0fc89be93b7084c5b149d786fe0df4173823293a70cec1d489cf84260d8a4e5c39d08c9271e29284b693871b1416f86ce937f0b6c11849bd86820e74122838913733004232497984222d6a4bac3391c8125c63218c9c92cf1f1465349618b063692011c9b10045255e4ce8956929f26544a7494d937225324a5c9b5129525264d68948928f26644a34943931a250a4a0c985128124d64d4893492572694495490d93122432485c991121524264d0890892bf1dbc5a8409993020262483c981120d240e4bf8902808300bc020403792ee00da44dc02511350156017805480a700bc029404f813a013a026c09d0099014604e8050809f00e4027404d80720132028c03900a102664bc80988037) (ReplayFast.packedGroup 6 0x15c457c88f10b3203747ae4f598f8a26244ff90391e871c8452d4f3b919e158279ace7d0bfa413a756c0d50b3118de31b8f5920a63d6419d8eac8f6b401481946379f6a0cec22f90450f6a2b948158aad0762254c4ac895112b630544608b09105240d4524863703ba2aec2dd861b0c3e15241c58dcd0ad603e4122855715b21dcc2da47b58f6a0e5c7a18acf0d563cd455584c91e762ae451589b51e922b14301857120d9418e8318bf0a0db084c51489f113661c8c3928ad70c821dcc342823b15f2418c43b8b3310b23b8c39a826ca0c7084c19d8ea91df60d9c58b80dd20763d7481fcb3310813d0e51589b520723cd279dca2b136a180456285f31cfa3cd63908adc8f6b3cec1d8877b12b22164831906712a640fc1d8877b12a630544ac885920ca419c3928ed706762df44458b9d18123d0c19d87b5133a26944d08581099217cc79a86d11dc5419601c803d13c2084c13847b587621ed48328abc8f6b0ec42f9906d1dca13243da506da0d23c1c558506b81c6322a81fc33b182a2df460489d51546084c81d83671da640fc4785063a0d20ec43bd872512a6305476b8b9d0e42418a834c0a7015619bc30e506386762df482a905d154e27a45108f438c063bec81e4be38e1e2f8a79dd0611e761c847a14f3b87621dec4ac885920ce18044a98c1506762df44a8888b12ee26941098ee506ce102c79d4f4387621dec830860112a630247a1906315962b0477284c90be61ed61ff87b51dc5419e7a082131431418e3008a1707621dec4a98b9d1812418c832c2131dca132479f83ff1dc6177c3dac6d10f69418e7a48abc9e870ec43bd8953182a0cec4ea8a0d1546084c1b380e31e8541863008a1720bf1c8482e4a17814e02ac50b85f30c39417682a8ac1135a324282dc1ad0399416626d855f20af131427f5055a07218ec37d8033006a19ca822cae115c62aa41d8877b12a630245ce8c15208a2adc82a8acd0762084c4d88a27144a26bc4f68f0715863cfc5ae85e1207f18a4315903ea0ab411455b83b115521dec4a98c151dae2e744d88a27144a26bc4f6903919222b6c5618603195216ec5228ceb0e5640f2654ca27136232a44b3505395c62a748158bfd20653c1e2f98f06a0a3189c454504f9cfa386c21f8dd8a09b15c419d80dd02b61ffa825cca9002226842f985812086175c0ea8174a09300fc01d85a49e871c84300860507621dec4a98c1506762df44a8895910b2222c5ce87251e85411e13a827105e60c6a822c3b11362289c51289af13da0cec300856f158617cc6488acd04263b9474683ff12a61ed46048c1511e21b44314862b1dc6132c81f50438be6186a820c06711a93dde19d840b1eed40fe19d8ea91df60d9c58a87f4a077132c3718ee2a0732dd422089669f6b0cec7da87cf1eb23ab681c903b13e228a47568a9aa0770cec3bd895312a225745ce8c1511162c243f58ea916fa40cc50489d1151a1c843928a9720763bec7e1903d8ff62be448086070ae22c5c26285e10b2940ee4e88a0906762df4302860115f22a442f9856f1df6200c58b83ff098a3f042cc8a931e77037479d50399eb20cec57089ed135e289454c84010ef6254c60a888b1d5233841b283df07ba08240d980b102fe0bdc04287fb15f21f54433883305463ae40af4fb58676117c3e289f5145a2b94571902b155a0ec44a9895912a2256c60a888b11822c244148ea9206a18dc1c58dcd047a06d417c8721010a39ec43380b71f6918de1d88c151d52222c5ce8c0915c62ab44db8a2d13ea0cec30286010e461c8439287fb15f220cc2b78efb11e22c5c2af84c5188e13fc2cc853d09ba0374771863702be07cc1f250378a3a15aa81ac3b1145a27d4675872501c6322c0d787fb107a07327acc3b107522a6a7a1c8051e863d62756cead08024016450889f10ea222c7548daf07be40141ee503388023aaa818ca91205f274c55e4f5995f221844178ed707620cec2b78efb100622a458b8f5906760d8406e827102be07bc7da502d81c61662756ca9b08023ab2815ce8d15c940a63b786950f31409e20887a4a04b0c4439d5023881e408637487a2a03f21140258e6701fa140c10d84bd0fa9407617a82f904e5406e16a87a2a0331b7c3d150178d2219b280ac2451b99404e1ff8ddca0233fc427f4f2f840e3cba807c5710b294036057810ca01718e435450099f96072a7c6c1f31f19401e43a83649ef7084c7bd8f5ca00b08240d982f720072be43908fb89efb0cec4b1888907ba0bdc1ef896910ea3fd404287fb15f2219c4198f7d0aea3d5c0af82091eed400626886729fff30ac6b14ffd875e32fa7fdcc2b06c93fe660a8f4c9fdf1ba43708fef162d3fde5ec8f4c9feb00a401583689fe70a6439282a310ce1ff45108f2314393fc647188ba9fdf268c34889a69fdb1a446f84feb8b7a37c27f3c04b1fcd3fa67ab88f09ea31a447a84fe79dd6141425d84e89fcb0ebc6758ea9162d3a762008e9c9fc71c843428641152d3f8605883e49fbf15642944fdd8de619aa7edc673137e1b327ecc9bf0cd93f5e42f82a29fab1a3c31c87050cd93f4e3688f2e9fa32b743138ace9f9f19243b64fcd8096140a7e5c7fb10793f26445889e9d7b141475e85069f8f09147e2c77b161637327dfc33b1f7d200e19d836507be0f7406e81b310053f0e0da838a9f83)) (q (ReplayFast.packedGroup 6 0x21d4440888916c63aa41ee83df0e4a08240d987210546219c042803b07153cae071812e970328944d789ed072e103419d8b8112d2258c43a888916c60d9475483dd07be082406e81b305ee201404287d910ce3caa5c0c40d0676358c3d185eb0bda2e043fe8b17125e3e2437789db10e222241ee83df1fe706cc17b8af89f130cec77988751e0a0d947c3c0dd1f0d3bce4468ef29843027c4fc8c2114190e160148027070a2df47c489829f7320ac4764fb58dc21cea772cee503e53dfe7be8f0b9ac6408c2f685eb17e130860718ffd1842322a772c3971dca3c2c51489f11366103419d8f7f0c063ed44b4896310ea22245b18ea907ba1c9410490029f6b180c6b190230bce17a45f8cb1717e13dfe7728f0b145227c44d9840d06763dd46d5c1b3036a0f7c6d5888c9eeb1c947ba4f27881a0cec44483df0e4a06cc7ba4f0b881a0cec1d8877b12a62f6460a888b1ac61e8c8118ff506c63efc36886e70daa08241ee87231fe53b96206833b15c226bc51283b11dca3a347bf895317b230544458d630f463efc29e87fd125e1bbc779c6b307b9325e1d88efb0c023a344a9888b10051ed6448896e83e70cec1ed86370f6a29844ff898914ba1ef40f985bf0b7228c45298a5101c615bc3008a550be63bcc6488e7d14ae296c2648627142f16644d0cbaf115907ce3de89c513fa0cec1ed89a1149e285c200839514aa180c3008571192e21c460a88891152227c1ee872503e6119457c872106263ee264bc401138a27f419d83651df6038c06e8f271142119c646c725201126863de898913fe3cd47a147d7875632fa3dac637067626843eb89f5145a2b8c54e840107521ed23ebc33b07b61ef464687d70b7e16e47798c97151e28ec20083a92066306c7fe4ef38be61ebc3d98dd705d6111c0cb819d0bb23bbe30e8ecf8aaa15aa3ebcc8d0f7a0cec1ed8a17192e0e5c767887710e221e460a8b33114e227c3929033132628244e88a91151e3bbc301877115262be41098d7d11922a5c2b8903b0fae22a4005904d02b6189428780f9152a172c2da84f10bbe185c3d787010ad53bbe3de8ef29d9f325c3de833b1d9e180c77785711e1610044e9903306ca3ff44f08a1911423d6e06e8f27910239ea785c33b16fa28244e8906315253bbe3018ea90f7a0cec5bc85711de610048198daf1142227c10488ab11160f7439286b90e460a8c4f28a1d1ddd3bce5bc8f1e9d9f40c45bc8ca98e462afa64bc33b0c0a180454889dd142a10041d490331142227c43a888b1b5e0d9475483df0e4a08240bf8af90e423bca646c33b13da26bc5128a99080232342df85b9148a2adc7fe86011eb5323654c83a9080228944f687bd06760f6c50b8ac30c0632344388c151112227c1ee83df08ca172417b830f11522be435c81f31f7132363de83a9080228944d789ed0676274c6d78365159a08245bc8ad50ae203744de82450616373457c887f0faa18bc4784a178be6186c3d787b3033a0bac22349a188be1f2c4d08ae3191a285c5688213192e2aec3b88ad1136e28b44fa87cb067638043cb8a490726038c1b3887710e230545998b091e9a0e2c392856d036a03f43eb8af8992f18143e5845f191a285c56889b7145a27d419d8397192e21c4584838b0e4a40e264bc9b7145a27d42b79062991b26dc51689f50b7e16e45248abb155a038c302872515f21fec41e8c8d10f22ebc4148cd9191606240e64c8d81c60ebc77d8fe5039a157c2628c8b1d9e3baa50bcb791dbd26863e5833b19523c2c2df85b91f6a268464b8c9b1476267410983af01c63cd41b38ab510ee2ccc6be49a19f6a3c2c2df87cb0676180450b89a1075e28fc4c28a3d04263cd42b78c8d14863c9c313903e93431c8481a89a110f22ebc8228a43130a3cd2822d0451e6a40ac4cc5045954e40ae2b78f4581c63d127dacf0b0b721f2c79890611e4b1c8455a4f0b872e0cec3e5877720562f3c8228d3d0e4a1c8439190350426413c3018f0b10ee21c4599885916123d04832838b15f203e47da8f3515a62ad4792876f0b6203f42b687d69f6b1f2c784857101fa1f5a785c7cb1a7a40d41098fb506ce3c2c79a504fa06a084c19d89a110ee21c442c8b091e8241941c581b51017202c30350459a7a0cec5e79044934340d44d0821307fe36ba822c6010c0a0cec3928721206a084c4d083ff1b5e21dc438885916123d04832838b20732be42d081091eba22a24d0c9a119ce2b024d0cf350f6617cc4d05035934a3cd45654b798ede2de2815cf310f9634f482f86010e422ad45eb87230d222b4a654c7cb0676289c4d88f3515b632a42df85b9148a2adc55483af0c022b0c2f98c910f662b341ff86271a9132a63e589b1144e3cd456d839719522b34109862720561dbc3938ad4a0571f2c19d8797079a29148158871182a22a42b6856f1e9a2ada815c33b1a954016256855909e53eee2fe87b29f6b1f2c5658f2504260e5c6a54d7d842635f27accba30b313cc63e590550df623643d74637867618dc53089fd138a297c52e8f59149e39dc20087250e421c8c52d8a590c823ed452b86fb0d8e0a641ee8f310ef53ed6200833b0ef6254c60a888b19c20f741ef820d042a06cc7dd4f598c6e297452f89c51312261c4ff89fd14c20cec3e28a510ef2254c6048b9d0e4a3d6452b84c919f6296c7a48a550c06) (q (ReplayFast.packedGroup 6 0x71486fc61d0f16186286ec01300220054856894321b2250407190c3129a432419b86e121ba27be4f78364a1bb004400980152186253437090ad128643644a080e321920cdc20b8723129e26a43e58be1121a084c4cc8367099221dc5998ee2a1b3004c0088015215a250c86490c3129a1d9419b8031005e01cc2df90dd079a265420b90df0f26438401190d9038a052408e861f012a15aa870c69b215e269286cd0dd0026004400a90ad1286430c4a683cd132a105c1e7890d21920cdc3b4807300660c5423688a1113e21d45ec83630426436286fc0130022005485689432186253486e83cd132a105c1e7890d21921da43e3878d004637444d286e1219543762df90d7802200c40178151029a074c08e50d1a1a207ca856d0c3006200bc86b89850b7e42b41e38f74a1af26741a589912192004400980152186253419b807100de041486b87cb0f8e26542268023080e279c1c583c51102243445090db862a272a86bc337133a041486490db07162214457887f173a00540098011078a2434861894d0eca15bc2d284db21ba1e4c86b89a50d2226648488934a1af0054009801121ae251a86ec0150026004448690c9133a1d943b487911332424434189a8a1b70044009801521862534864899d0eca0cdc3b480730066279c3ca83ff1332436c46b896321ae43664d28c332001435e2b7897f12ee005400980250022132486b89a90d321a5448680230dc24114314862b21b2197410885991a6a038406d85eb161d436e0828337210d43660829087121d435e31284e121ab22b4869c8af122943260088013002a430c4a6899d0eca0cdc038806f0726434c4c6834b13ce11343e58c190b7e25044cc83a30ade26246f38be11b96269449a90c90045434e1c98011002600543b28031005e0e644c285bf02a21e5c3cc81dd0f8e265401183a91312434634c90cf8e4624d2864c625207e368a861c99d0eca005400980110f7a430c86487970b7e25043d983ff066e1dac00a80130022041484d8995073e433c4c6834b13220e2c300887f1212222c2eb81531bb9433e00a801300220d5c1aa8b45218143362648ee2a197084c18a905511421192864c01100261ef486187b306da0d5400a90c7168a2422863c6011339431638f89aca18726740088015002617cc860c601121142fe39c8274a17b084c48650bb8992084c69c50b9848a243285bc4f30d1942d63918022a1671b8401150b197461652857c0150026004434a86a1126a24347b78998a15b01c4037834b078e11344f350ab899642a62618b0ea14f0054009801117d2242c1a58cc11285429636886e1214719cc4d250a19152258a84fd09b0f6542764c6834b1215426e0098011087a10b41aa4d75842a35d284cc6ff0dfa01ea84bc2450c5e0e3408487d8a12b01dc03a871aa1270ffc1c04d8f8b4a363c33e5091848a0414270891511db23b4443838ea11f138402589151fe21412846c4e315f5422e221844500f52d7e3d887af088611145af4bfb8f621ebc33681a517f5422646b908796120e2a842d07b071541e61739078a1070e346bd8598a10325a43d1507f8ade038c83ec8c70b3141ee478887ea0f3065c228507783320fea83ac38b165b2cb443f50738eca0fdc1fe82dd08a141c61fb82dd07f941be5fc83fb0606384a836c22d0cd9418e20b83a9042641526d6c3391b5a2bfa830c627207e35f282fc41b039211b282ac91310ea414e32b904f8eb60d8a822d03f0ca940e611686ff0dfa0dec1bf81a100f540d6315833d11552c361068b0ca06719043415031883a400e37687a29feb18ac19e88f09fdb2c24454838b071218bc07e8fd982022cea7dec40d0bc63e261b28ba30b2d304e1df8c129f0706f408b4f7f8c8619144a444dd8af213742d24f7d81b20cfc1b24f7b8cca199c2a94e5f8ed2397a7bbc0190036010a7bac1dd02a13c9e051809d0a0e2832785c60115613b962b486209d530cb42484c21865a1d4a0f9c33b03e6103400389fd130e271452e8ea918421de452f85bf0b721c945188a530c0a1c8407180851e16219c4b4896310ea22241b48bcf07b93086206833b12a62ffc5ec8d63204617ac2f68b1718413aa64e2898713fa103419d8ea914be1c94390872314b62964772896912c621d444483dd07be06cc3fd808515f220cc4338bcf16c60da47bb839301ba057c300857114a622ac7ae8fed14ad3b96320840d0f461b443708a570d8e1a447ec4ea99d523ef44b44ea9938a261c4fe840d0676358c81185eb0bda2c5c7de8c21911a0f7c39281b315f12cfe0718cd3167e0d925e7c1e5058e0a8a5c0c1e90431001e0f9833b1dca1ddc5c08bcf0b7e16e40038983075e0e12003c33b081a308400383af138228ec30286011efd001e19d840d1842001c4b4896310ea22247fe83df138228ec0d986011ef9001e206833b1ac6001c2f188711ffa270451d86051ee92f3e1cb8bce9b573dec57c4bcf9f12103419d8ea9179e001c4388daa800f358c2f690230bd61ff4433840d0f461b542f1833b11123c9c1ee8725000e0a8a6d5cd630bda408c5e785eb0fbe240420685e306760d942c78dab1f063dd430383df007e00ec44688e70b492f3e3bb833b179d3e264f9840d14321c8c50e8b790d221f2c50490331142227c31c887517b22d8c3d18d65840e3592754c96912c6) (ReplayFast.packedGroup 6 0x1e844a650e5802a004c008836d1e1f1df44a54dd184822be263ac015002600441b6894b18ea250c1cd80130022005487290ed12a630243b4802f00663744787869d065e1a5c4d2828d133224d426486250e4e19544a486d10d8e0c0412d4f0f8026004400a8c75128643b44a98c1517b20cdc3b480350066243478783ff06c6084c4d286730da21c143d1894c9e1f004c008801518ea250c87290ed12a6256442c8dd1121a43a44ad8829092a0714878894101c63c3a878d0e50026004400a8c75128643b44a9895910b2374448690ef21d330545ec8b9d181200540098011066e1da44bf8977006a009401983090e8219cc4d2821306c60d9c13a83ff01c603740728ed30f62253481888f11fea18a47ae87d10fe21fd402785eb1e7d37460098011002a31d44a190e521da254c60a83370ed200c40178dd1134a3ee4486821306c60d9c1ff80e3130a07742478151028e43a42dd811ca1df077424a4fb9805e00cc7dc50ed802a004c008836d0ef2252a872c015002600441b6894b18ea250c4ca83ad21ca0ffc20b894d0f621b4437a8705135a26943be8015002600443138953181243ae66a89469a1f084c68750e5802a004c0088c75128643944ca50e9806200bc0e990e78382051a872c015002600441b6894b075a0cdc59f8985002a004c008836d12960cdc018802f0efa25444ae8b090fd60e2c23380f9038a051a63ac34b13ce26441ff8c75132a0054009801106da252c1d0833712fe25dc012877d12a625444ae8b9d11162c243f58ddd07ba37341c5846708ca06cc17b81eb016e05f41628af9162e12fc41785e11f3931d600a801300220db44a589cf93ce0ffc1a58991087a25344e78c749f730cbc14b49cf802a004c008876b17b2222c3d28ddd0bbe054c2eb85e312110db64e7898d0022004c00a836d129e3ee43b28c0d8b722eae3e58c1886db273c4c6836d13ce0d2c7dc876500e201bc22f844d0b722eaa5d4cec91086085a1b6cfb90b720db24dec625048a373443f888318122164460865504e6141c36883090aba1d4a1b6cc0d0f1a273c4c6834b13220f044ca8015002600441e2890d078e25041b683931f721d9419b876b21ca008c87389a916f226944cc804b099226f44a687b30bbe17cc48485710b2a235c46e8b0911820e2c5d48502a1cf273c4c683c1132a00540098011078a243418a83c712820e4c19b82450712220c42c82730096251a872cfb90eca1dac00a869521c926f62038315137a39bc4d4889f16f22f646f189a4981b273c4c6834b13220f044ca83931f721d9419b876b0ed2005400980111ba21e4c4d287bd0f8e253401184070dc225947a649cf802a004c00889cf129a1ef460650dd8c5218ac3e8433585260a5c17e8334a15f2e747a64c0d9f721d946068f098b721e4a606c0150026004460689a50d36008c3488935139e25343b4803300e6400437d90c4981b3ee43b28f09072630327acd09b0f613cb62648b5d06ce1d647ac4f0993323ee42648011002600544e7894d066e3c2434c89350c4a42bc4a080e31e5a195436887af0f62177c1ff90d9918e1672796c337122e24645d7887b06ca3cb42ce50c98bbe1eca857c765214f16f4831c3cf0f2d3c264cc84c90022004c00a89cf129a0cdc48682131e12245c48c8baf10f60d8c1ff87b30bbe17cc80789089e13084c26483371dc62d7436887590f5e1ec42ef83ff21620d8a4e7c015002600444a389cf21ce26947848015002600443e587c7132a008c39186e115fe26a44b4869920c62432784cfb921ce269426490dd214e273c2cf8765066e005400980110f2e42bc20b894f1e120f2c071890d21b2084c3cf8ecd0cb942be87389a50992429c4e78337002a004c00890af00461b848648699121a084c6dacdb51dc5432600a80130022008c87389a50992273c49a86a51b460f3c48b8941175e038c86450e7939e005400980110d221a6c86150e58b6216b4659809509e943762dc8fb8a1b3005400980110992167446e88e1166621ec1b3821313121a8434c80231b4624d2853d0a70726273c3b28015002600443cb8395072e253c4c487c90d32430e8678022a14f3ee400a80130022429a4e7cfb90eca00540098011139e0e4c3cc90a78b7a0e644a049cf8ed237444d28fb90eca266426489cf10ee21e45998baf214e430c4c490c90b721e62864cfb90eca1dac00a801300220f3c2ce85df0bc624242eb85b91f0616c2861c7691ba226944cc84c90426196485ec7590b31429e4cc89cf10ea25a443b8b330ed237444d28fb909921d9419b897f12ee005400980250022038c06e80e5130a16f43cc83cd079e26544868417214e3b8c6a485eb0dda42b6314862b161d273e3b48dd1134a3ee43b28337002a004c00890ad01c626142de8799079a0f3c4ca890d082e273a856cfb9066e0054009801106ca105c5eb894e9f731d9419b8015002600444ce90c3129a43242b790ad128643644a080e31f72269486e89b10f8e43943ca8999099241fc2cc841711c2253c43d83cb217a0d9a872c0e3002a004c00886950d4224d44cc890d0426438c1b34fb98026004400a90ad128643644a080e3133a15bc8648769006a00cc33886910d3e266449a890d0096138408289151f7204ba871c4e10096038c2b7887710f223045d788290a0a165c645855d0bbe))))) (q (q (q (ReplayFast.packedGroup 6 0x43944ac893f12a22c248868e0f071643ec1c4823b12a6302472c876912fe25dc01a802f0066428c39d8309062a2be44c48291221e269433986930df6431449a510fa146273c4bb80251a373d7468d50a3802a004c008859100461da401a80330da21b8c8514ff3866e279c87289511612383c1c590fb1fe625fc4bb8025163144364f390e512a22c2419b8e0f066e0054009801113ce43944a88b09071643ec7f980f912ba1fac4ad882912a62e742c8802312fe25dc012910d12ae440c4a089990abe2be458b81c901c2119c099818f09fa1672886c33713ce43944a88b09071643ec7f9895d0fd6254c5ce897f12ee00948828b19221714cc29a8d34a20b44042338189030a34c2880c18f031634c287dc0f90eca1dac00a80130022042c0809104a13b101420a909c9fe70054009801113ce43944ae87eb0b22008c1898ff308c9416e4d28f1b0ce541462b88e4893cf396400a801300220db44a5839320a20e6c4a7898d2136279a7f9c0150026004420184132139396600880150026253472c8011002a004c7f9890b06da252c2c890fb0696250c1cd90e512a62f6457f894f0f42178c484897f0f461074012818f0bd62c5c2ef876b0bae17540b8905b03ba148c8804e59802a004c008836d129616444a68ff312160d2c4a1839b21ca254c19b876900e200d403980330e3219cc72c510192fe25dc03980990ad60bbc30c85bb133a43b63028af8a0b7004400a80131fe6242c1a5894306da252c1cd90fb21ca254c5ec87a10bc624242ef876b0bae05c41f983ef0baa25fc3d1841d004a063c2f58b1710722bfc4a7895b105225445848765066e25047c180e31662255c2db8559013243b4097905b026543b600a899909ea012c4c4825106460c1a777c1dd1ddd3fce88090fb072643b44a98bd90f460ffc2068ff2a20f1f143d949cf802a004c008836d1296441c1c983a10736253c4e7898ca213330c3d15107a20e4422881c7650ed6440a884c015002600441b6894b0ef60cdc843d08712a1441e3b2876b002a004c00880f9021203f4882c957130a440e2dd85b0a2030054009801121ca254c5ec90fb0f4217ac3d1818f12a22c24445859100460cdc4bf8977004a3eb4392838b162e06d457c50fb802a004c008859100461da4852c035006642927f9c9e7131916462c88011002600547f987c1129943d67078af89fe743d44ae87eb12a22c244a9888b182a2f642c887cd132a414400a801300220cdc4bf8977004a3fcc485834b1286105c6608aff07160e241b18467031217ac0d682f921f30b5458c4ff392fe25dc012840717d23eb41ef83dd08ce06242f58b171fe543d62c887cd132a4394828c015002600441b683a112953d6615b86c68b23005400980110ed200d40198591134a19c487d867298eb1bcc87c49338e4e26b22c8cc75072624cc4a88b0912b223044a98c09066e25fc4bb8f5907160e242c881b51c1e2be43f0893907262c2470783890e6225dc00a8013004a004487a890d048a08f43978f5720a143d61c9897f12ee0054009802500221a5c1e189351282091c7ab8fec8b23164463a8015002600441b683d305161a5c4cc89350992189432a86d10ea6157433d84fe9eb3005400880130eca1da463a8591132a24cc4a88b091eb21a1449a895d0fd6254c5ce8393066e00bc019838b0e4e0e244a4824504922624148830908d611941ff90f50786250c20b8e35129943d60d68187132a0054009801106da25fc4bb802512820f54082834b1322100c81e89989eb30e4c19b8f3984760e22499cc75072643922c8cc7507261cc400a801300220db44a583370ed225fc4bb8035004a00cc7ac894d0efa254c4a88b9d17b2305487a8673134a16444c483bd0792250c4a0903101c6037c1b390f3041a17ac79c4591934a0054009801106da252c1c9877d12a22c244a98c15173a302419b8e590d5a164445490ff220224cc71051018bda17ac315862907260cdc4bf8977004a1e7c376864f0c9a1fd41b185990fa2263406d83bf130943fe5ec90eb0f41164600a801300220db44a5877d12a22c244a98c1517b22e74604833712fe25dc01291010f421e9437686eb21fe194c2c88367131a0d2c4c884111e7208f46e650ff8eb225fc4bb80250b3a19640c590fea2031d644bf8977004a17ac2f6858d0caa196437690ff8416346272cc9a517b2302400a8013002226b436b86270f42396487ec58d11e143d600a801300221cc43b48035006643d44d2867121f71bcc34790f9935a43de3938934a1eb0054009801106da252c4a683930da238843be895317b21e840c785eb12a22c2460a8b9d18120cdc03880730c961c6c35690f312662432879c39312fe25dc00a8013004a00441de83c91286250481880e30fea0d9c1068ec9115219442cc4933831e17ac19b897f004a43a44c6834b1322103c58b8dcd1c1e24cc122872ea1d33b8c109909f8b260d9a7acd09f0bbe0054009801118ea0e4c19b897f12ee0094872895318122e745ec90e9134a3d644a687a10f4a0b5c37590eb21e6194c2ce818b06c21fd44c68ec9077a082c48650f380220054009875921e32d744a350eb973a23c432685949eb331d47ac85df07260054009801121ca254c5ec90e9134a302436886f5135a189c87550e98ed200d400a8013002200cc33986d10e0a) (ReplayFast.packedGroup 6 0xb5c13a8ee31aea252400a801300221f1471a80230e7613f42b0489984260e6c19c8977004a1dec4a98c1506ce0d8c44c8d0f0c5618a458a4899831600440098015129a117c4bf80250da20b5c21188990ffa1b8c4d890d18f861ec285cc6eb1dc63ce629c87a09767084c5d98f38a14702c40ae4f3987361dec4a98bd9067230543d0836718123b4c8754bb38736084c19c877b12a630541b18c090f3e43a205acbb3016a3ce485189a507361df44a88b0912a630542ef825d067225fc00a8013004a00442f585e30bda242485c8941167e038c20e83670ff2211c10c81e3071142e631b812300e200d4018802f0026004401983c903ba16ec0a3899d023a07042b7809302e223c41fe85d90c460af43608672a1470e6c3be89511612254c60a8bd9173a30244cc8339006200bc81885eb0bda43cc85c898503ba051c7bac0f907153ce64cc839b0672005400980111eea25043be895318122e745ec8c1501be428c4d8832f1e72269481890b992fe25dc01285eb01c63cb426487f5041a3b242cc4f3987361df44a88b09067200bc019869d1e720a42851c33907361df44a88b091fd2254c60a80df17b225fc4bb80251fe6426e2f58b1721e93fce20e90209fd304041c54f7587923dd263ac77d0fdb1fb42d240b597660054009801118ea0cbc3e680b5128d31d61cd8035002a004c0088033004625544d2877b12a62f646b587a112921b4431d8672816b00d400a8013002200cc05a89a50d3a325c64a8c74816b0e6c19c897f002a004c01280110ef6254c4ac895118122f6460a88c116121e943d09031083e1b4437587f50ea61d3c2ae8697126a189447880b506ce083432984ff12ee009426f87d101760e2a05ac62516120ce44bb8025016a0d8432c84bd0fa2091c1c44c97806a00cc34e8674976718dc00a8013002225345d989410022004c00a894d085a00440098015129a1f1464b4f9f8846225e3ef88969d0b2e742b885990ca223c264bc0150026004467387b31212177c8284bb3879218dc2168031005e00443e281dd1eea123c0a385bb08aa047231bc9911f3e3fcc31b8985002a004c008894b129a428c4a1839b170607743e2801300220054851894307360d04018802f071603e40a38149079216ec486899d0efe254c60a897f12ee005400980110c02325c48483ff19cd18de0088013002a25344a583a72146250c1a080350066038c5c183890c6e2ecc4d287051dd219d449a869d217118de00a80130022252c4a180350066008c3918fe90c6e26a44d2869319292ece5d9823b12fe25dc017801500260094008803303c608541098989065e0a4434b877f133224d44a984c90c4a30245ce8c150b32167432a8efb1d923a127f4c0e3074e0d044bf8977004a334c4a98951182a2c241b3838b0712078c0da8e0f01fa2be47ae8fe89fe7004400980151f3e25340098011002a428c4a187bf13220d0488a8ff321a216e42df909b133a2504484810501c6339c1c583ff165943460098011002a428c4a191150f7e412c4a080e31e6222b44548baf10e20d941ff85910f653cc60098011002a428c4a1904b1282038c3df90c712923cc44d2862513522f84486899904260d9c5cb8f2ca18f189c31689a516f226a284dc5b9218d412e1e68f749fe71efc00a8013002215bc2b889570b72412a7cfc9911f3e263484d8ff31369426e7cf898d21360d044bf89770efa254c4a88bff17b2222c584838b0712383c0da808510ce434288cc6eb222f17ac3d050d186823eb40918031002a004c008803306fe0e041de83ff121a1e8c1ee823d1de60a8a7cfc0150026004488a90d1129610341a0897f12ee1df44a98bd9182a222c6b18f9f1f7e200a868d115081a0d0400a8013002243442dc85bf133a250408290e181c641d2868c7cb222a0d5c1a080150026004486883cb121a001c00a801300220f2c1e68941222a0d0487080150026004448687cb222a0d5c1a0803517ae1e4c4ce8761020a3acc1c589a510fe30544ed50e1881a4382868c40d0f3643841ab80150026004486880229eeb00c40178f74a22b00c4017839307320e6c4c289b5222716fc7ba450d89361432888c8870719434e8698884a20715c4881510f8fbe225c210510d89ea16da881c0e31f793fce091803100663fca87dc8a912a143961ff8e20a147048c0188033213b10f41c0509b82460e4c1cd8e5513193fce1e0837e9cb3109c1fa49e787260a324e7c3b3167d164600a80130022177c2f9890906db15c42cb4123866e0054009801113ce43944a88b09071603e41b689570246440c4c24123866e0054009801113ce43944a88b09071603e43b2876b06da255c2db84db1cb23fcc4a7909b12b223044a98b9d0f8a1ec43d989990bbe4274091850309923c6a1b6c013002a00447f9894f1cb2426c1b685df220d0db6009801500220db44a5856f188e251c19b8015002600444f390e512a22c241c5810b071239644e7859100461da44bf8977006a009401984c90976269433886730df626b438f89a90d262434120823d15f5427600a80130022396484d85970ae224243e28ce69fe70cdc00a80130022279c872895116120e2c07c895d0fd6254c5ce90a31fe6427423381c9220a26148818956a13b0054009801121394316235818708c9428e19b8015002600442c8802313ce)) (q (ReplayFast.packedGroup 6 0x2c543d786d11e360e2412289a916f230744d290cb00453c6e3de85f30f5e2c5443f8c1506c6084c78d4f85802a004c0088591130a162c2cf85bf21ae0f3c4868339016a26541ca830b04820e2444088a11eea253430089090be62c542324f75882e119279bc339072a3cc6085838a9df3083c7c24d1b882a3be24d6c77d17fa119a2c5c59113320054009801112960ce405a8995072a25fc4bb877d12a625444ae8b9d16121fac1c591050216162c4d6846708ca072c6fe8fca935b02d44ca83950efa25440088013002a254c5ec8c1516122e744ae87eb220a0ce41c5810b135a25344bf8977004a0ffc2098d1b15f22c5c26290c91a69346e05a8995072a1df44a88b0917670ce470749ad816a265419c839512fe25dc012841715fe33041b18e0f0bd643e22c5c357016a0ce44ca8395002a004c008894b0efa2544584838b01f200c42c88985005e162c30a814707a60974085895d0fd625644608953173a2664707910512fe25dc0128af910021fbc41b804d0396119c2098b1722163e922c5c015002600444a5859f0b22261419c80b5132a0e544bf8977006200bc01289ad0b161df44a9895112ba30245ce8b090fd60e2c88280f90212042c0a481c508ce11ac1ff8417082637f44a685f30f6e1b4457c8b171a363c6a4d6c015002600444a58591130a02d44ca8395006200bc3be895312a225746048b9d16121fac5d989ad1d0a05224d6c0b5132a00540098011038a338c4d6890a99c70e5467149ad838a02d44ca8395135a0ffc23349ad8b2226140e981c5067202d44ca8395024601bc00a80130022119c1c5910508d6104c084810b1bfa3cc41fb83f502ee339c2f987c10baa1edc01186c10e4226b2798c0b5024625fc4bb806f002a0094039801108b6025c18183fb02ee17cc2ea87b70a521b447e08af9134a346c58b4bb3816a26541ca877d12ba1fac4a88b090b222614018802f002a004c008894d082e3a145d981489d0b0ce405a8995072a3dd25d9c1c508cd24ce34c87988b23004400a8013016a26541ca83390b22252c49986371299267626187d89267004400a8013016a26541ca8591129624cc2ef8339133a0ffc3db877b12a6254460a8b091c1e0e2c7f4810501c60d9c5d98caf92fe25dc4054bb39d0a3c6a4cec339167d24ce00a8013002216444a580b5132a0e540718933121215c466549338022004c00a80b5132a0e5419c8591129618dc4a685f301c6340c59f8f331996254c1ff8413082a15b43ac8573173a3054493859d06ce1754284894712fe25dc0128da1098a26943fc8fc10fb21edc4d681e50da21aea31bc417167d164619c80b5132a0e5400a8013002218dc4ce81050b222ca44a345918c6e267449980e3020a0ce405a8995072a2c5484485909653038c2b7907f06ca21c443c88e310522ca2499c01100260054499894c97631a841e848c781c6231c66c4933816a265420b8637133a041419c839521c118de2dc86370bbe038c3b88339016a26541ca8933162a3fe41b24b15802a004c00883ff082e25343de87b2926716e431b85df01c61dc408f8339016a26541ca8357002a004c008856d0b0224242f1894d0f7a1e5c3c987b307a20ffc34f8365134a266443c84c9176118de05a89950022004c00a8637163e253231bc5b90ee2047c19c80b5132a0e541ab8015002600443de87970f26038c1e8869f0d3226944cc8935099218942ce88dd11c22ccc43d865506ca1b441ff87b0816b00540098011006618dc05a89b51c8a250c19c8933129a10b43df911519ce3ee448489410ae2038c30089570ee216e43cb8f31079622a4486887106ce084c58a49338026004400a80330c6e02d44da8e4512861e7419c8bb3134a3cdc4a0839901c61f2c4cc89330d3e1a4448689350096091484d80f9020a255c2dc877100de005403985b10b6a32bc27a85570c2d426e0978d11071924ce01a8015002600440198c9516aa24d431d8932a10719c43b08792a09715642db4f37816a3ee44da4bb38026004400a80330c6e02d44da8e4512860ce45d9891910f63cdc486839704260d9c071904a9e6f005400980110796426c011872313523cdc8254bb3816a26d45d9904b930a3ee62df904a9767004c0088015006618dc05a89b51c8a250c19c839901c62ecc4d48f37121a251c796c2131e593cde3b780e307320ce44bf8977005e00540098025002200cc1e5869905263ee411d80230dc227bc20f841d21d20d9c10690830f4225a446d8f370b2d420e4bf8977004a17ac3fa87cb1d921e6c2dc899d133204142649082a1d30054009801110e221d45848969071a1e8407c81050bc6255c48485b918912ece39189b1176626241e5909b8d423ee25d9c625002a004c008821321e102d631b8123006200cc05a898d084e0e0244cc2550d1902d631b80150026004405a890d113226945d9894d07360ce44bf8977006a00540098025002200cc3bd895312a22f645848fc3201626a464a86390d1e19cc01186d11fe61e843d1841f2135402e1cd8d0f8ef625445848339165d2ece00a80130022243444c8777134a10b458a8f1b0f8600d40198675201619ca58acf1b0f6122661ed8015002600445d9894d085a226446788930022004c00a894d04260e6c19c845f0ef6254c4ac8c09182a24fc42c836706c6062c2118065059e) (q (ReplayFast.packedGroup 6 0x26340918035006200cc7e5837f070226443c083ff0682254c4ac895112ba30245ce88c116121fac1c5846508ce0c544c483c31282048409389990e4626a446f89a509923c3c39c85069fdf12ec5874f0f899242f466a4e85802a004c0088f0e80df0054008801300de3a142dc89569d0b0054008801300e22634091803100660dfc1e38941078a243403787910f1e37f44bf8977006a00940828605133215bc0259091135232544d284c919ee0e3c1c5823d04820d1440287d91a423fc426e4cf7809621fc4418885173a23044148d351dd604c42ef855d195f071430e49b59102239c67b406f8022004c00a8071131a32bc1a0890b1f962534091803100660dfc1c083ff00de008c4da8f0f0f4526d605a89951bfa01c44c6896912de2ffc3f5877d08ca26d418a83c5131101be038898d024600c4019838107fe02d44ca801100260054657834112163f2c4a68343068a1d6c6fe897f12ee009403787a512d225bc48f8bff0fd61df42338465136a0bd40d787c7183a3a1457c89350faa19f426f899880df01c44c68123006200cc1c083ff06fe00440098015195e0d044858fcb129a177c2f189091fde26d41e283c70f8e30744868935002a004400989410682242c3ae80b500de186c30b81df0aba05c44cc85d7211e16044ab4fef8022004c00a8071131a32bc1a0890b1f9625342f585ed016a26546fe897f12ee00943be895312ba2f643f587a308ce119417a81af05a22c627e5c123006200cc7dcc43307013e96082838e9f0b130c2ca4f0f8daa1b8485289490c76269272ac5df0c2d32be6578dfd80e2263409183931ca932be038898d016a26540918031002a004c0088033195e21fc440888718122e74450895d0efa26d41bf8381078a0f1c1ff890d1282119c232830b062a0c3c0e381c913621f1c60e89351bfa2694312897f12ee009457c8b1709962e2432a820b0a7a3d5c2ca4dfd806a00cc34d9082995f00540098011195e22845ff8f0f195e227c5ec8389071603e4038898d024600c400a8013002200cc1bf8381078a0f1c1ff890d1282091408289a912ae1dbc4cc8c49121237f44a68e878bc61e926fec57100e22634091803100660e041ff889f1116228446d84330f7a26445bc89a507be13242e28594995f0e246578e85136936ae74380e6995f1ddc1c58389047603e4038898d016a26540918031005e0054009801100660dfc1c083ff08ce11940e281ad061237f40a4878112820f644a98105024209741488b9d12ae32bc4a68015002600447c289090ae236aa7c2c0350066312482187610ee61f043d686730d4532be6578eaf8ae2178c2cb4e8580e2263405a8995024600c400a8013002200cc1bf8381078a0ffc4868465048a0c544d489b1130b1f1c60e48f988260d8c403c2cd08c91f9e06e88068b23211c10c458b913e2f646604071816a26540088013002a01c44a684170b2226142c589570b760ce41ca897f12ee00c401787e7071603e40a481c508ce228443a83651f8602bc73d47e7882e25fc4bb802510fe22045ec8c1511422bfc66083631eea119c16a80998a7a0624039c2f5035e2c62038c0b5132a16444c28011002a004c2c589570b760ce41ca8357006200bc03887bd0f82252c011877b12a2257458487eb071603e40a4814d038a0f4c235825d1bfa01cc2b68daa80e7005400980110b621dcc8674071816a26542c8898500220054009858b12ae16ec19c8395006200bc03887710ee6252c49a877b12a2257458487eb0e4e0e2c4a480f90292071423383ff0f621bd485a4071816a26542c8898500220054009858b12ae16ec19c839500e203e41c58883110e24844ae80730b5a136c04c89351e1e048c00a801300221e5c1e7876d121a188c691409982461df44da87930cfe1db2039c339016a26541ca807101f20e2c443895d10fe16444c28011002a004c2c589570b7601cc3b3856d0b5623c404c86250c4e26a44a486830d1a1f9c3bd89b50f2e0f3c09c82550c3e025c2b547e78dea1a5c12a83010d8d026601a803320b501c62c8898500220054009858b12ae16ec018802f0292053462485b10b6a07140e987670ada23e404c84f10aae24d430b85df133202d42c8898500e2005400980111d0a0cc4391872713621f9c4a44e85802a004c00883cf1296311c39184c91362269434e8eae91f3004400a8013016a26542c889850b16255c2dd8339072a0d5c039809705de149c47c894b07a609743bd8dab92fe25dc4a9895111e22c241c48fc30cf2201458ac1ef126f213c12548f9812e0d5c00a801300220f3c48688f900460c54003846b1216228445590c712920adc36748f9983a13d22c5cf85002a004c0088591130a162c2cf85bf21ae0f3c486856f067202d44ca8395162a253430288f9126e0e2247cc97f12ee2be447c8417004a21fc4408bd9182a23c44508aff0f4a0d8c3578dab1eea1cd416a85eb0ddd24de00a8013002216444c2859f21ae0f3c486824513521dbc11e823b12fe25dc05a89950c0a021449b8af9082e15bc19c8395006200bc012838b1d0a04240a487d5038a119c450889f10ea22ac7828bd91a36188c3978aff0d0a1b9c7f74f1b90ea22043f583630712097c7ba4b15802a004c00890c10b161ef405a8995002a004c0088591130a167c2df90d7079e243419c83950be6) (ReplayFast.packedGroup 6 0x61409581caa2a71e843d286e708221fd28a8c76507ee0ff40d282dd00f5453e16a835d00ce1fd447889310c9e07a437786330fa1453625d859306d60d9416a81e7067e2c3a8a5c63f0ce545262a881a500f53b0e2be8ec2a28f064c0bb5145a28617f46ec8c2d086a1ec28a1c7b30f5e10dc61651418ae22bca89fcb05088a1eca89ec91310ea44ee8278658a2731a5c89bc2510d0934963758d24981b1dc46065135835e0bd457c5133869e19043b2834d13c60d2c72f8545094e12b4341868d04aa237c898c6970e3944be016802b0cb944b643683430fb144ae03389310ddd44a6327904ea24f1dec5a08cfa98df31bc1c4512593f6006400d80171281448e19c83950711032606480f2a243447c1c4838b048a0414520511f9566405453e511d86fe03246ea4b5f86262c62008c01116bd422e008908a9eef00447bb4be380222f8a84cc0112131386e0088e1a9e0f00447835039802240e25fdc01117f534ee0088d3a9e9300447a44ef780223bda73ec0111cf9398e0088e629cdb0044736408f8022023a730c0111cc10236008808c80870044021409180220242022c011008939760088e5c808f004402349e38022278a738c0111ce1301e0088c068e2b004438a4dd9802237626efc0111bbd38760088e1c9bab00446ea4ca180223282616c011185932460088c9092cf00444b34bb580222ed2649c01119252c8e0088b22969700445a54b5780222d5a592c011164901ee008807a963b004458e4b0580222c12590c0111641446e0d2819907f143ee87d8778a22b150429350f9832e05d287ac3a1198d43ce16d82baa1cb004487240318f8a00c2878c4c9188d00c621e8c3d00621ec2874c70d0f61435e0cd8490a19f06640bb4da787360ce45e34bf3877a369a018c01117e6252448385fd185a00c25f9c011120e1c0c6ec90cf129e004486b894b0dea008c22f8045008e1c8c49a86410d1a1dcc5f98956a1cb1c8c4f18934a1c30df41c083c50465435e0088703120e2c143de8011088a37643d950cf920e3cd2865c7730d193cd60088f3497e7008c5f9892b0df64326390894897e70044011877912a22c244a9888b129e1ddc0228047006e240c3258bf312161c9430087230e421814484893512920214320868d0d0e21443b186ab0bae09740a98341074237341f290c783d6092a5f9c011011a023c483872112922c1422d8bf30c0205ac48447a9882e1ea2586c4cb09862c32860c1df0c3942963208686848742f44bc8f3d048525e65ad89792149090e1218af904da0b4458b4caf995e04b279ac7c51e6942f610890a584162c3a849c20d067a0d9a847c10502592e3e5c7877ea10715bc82dc0e31361410e350879a9fff3ffc5b14fb18c823d624d2c23b13493cb64688e858ac63baa6fec6ed192f10643d14c53837a05da4d8c4c9174e26224d4c413042a0daa4d2c30f042209b24ccc13104ca11aa4cac4e1132313247e642f380960bca4c6c5e90f4926261098f2d0eb62d724c0c4bd0c5219624bfc30908c925de2b3874c8e731fbc02642f389be140a091c7bf0f2902d62b785a480e3038c757406f88ca00d63d1803397b2227a018c721004500be0ea8618804b07b40f18362802b0bcc23240138c763ec2008c123130200c400a8013002200cc038898d1bfa01bc4a58739136200bc4d2838107fe00944c48c970da2314c710894c804b00540088013006a24d4038898d024600c4019838107fe01bc4a58dfd016a26544bf8977004a1e044a8895d16121fac2328467061e0c2c122838f035a416c82181890a7a2c6201ac02f134a1ce44d8803500661a3c64a402f802a004c008802f128d21b61a2857511e100be6fe80b5132a0054009801100de252c3be895d0fd62664232895318121ce44c8904305e600bc74284c70cba19540f1825f0c4a092c18c884f10d900be00a8013002201bc4a589991322410c11d8dfd016a26543be895d0fd61194184895318121ce44d8802f00660b341878b5b131226a434b82909d0b37f405a8995002a004c008806f12961df44ae87eb133211944c8904305e6119c4a98c090e7225fc0128e8503122c5c435831904be3c82821c01500260044037894b1bfa1df44a88b0900e226346e6890b1c42410a4c8c01500260044037894b016a26546fe877d12ba1fac4cc846708ca25445848953181201c44bf8977004a0b444c881890a7a1fe43fa884721060e3c1c481ad0eb60d141a187d9097a196410b830b1001420e4bf89910a7a00946fe80b5132a0054009801100de252c3be895d0fd6266423282d108ce062458b88d110d62564460873905e60c6413284c91f97158c28349919bfa02d44ca801500260044037894b0efa25743f5899908ca0b442338951161225644608071131a048c018803320b63a1426385370dd6141c4a682651f9626241bf899107860d044a081270715416e00a8013002201bc4a58dfd0efa2544584895317b201c44c68dcd12161e94821cfcb12993a1600a8013002201bc4a580b5132a37f43be895d0fd6266423389511612254c5ce8c0912fe25dc01284c90b3a16540c2875d0aea15cc76987f90712078c3ec499980e2263409180310066424a39cc01500260044037894b0e7225346fe8071131a048c018803307023a148724739802a004c008806f129602d44ca8dfd00e2)))) (q (q (ReplayFast.packedGroup 6 0x3cbc0538d9301561ef451587c10c32021c044808b0c023a0c59f8a1b144e18143e28a0b0da21eb4515877912a6302463b895d0fd62e742cf8a0f0b821324787811f0cba035410390a9072633bc50183810ed6347c88cc5250ba942a63bc89531812197410380d5023e25743f58b9d0112021c04583831f420eb4677c36119dd3cbe6c980ab014e187270bc2bb0d9d014602881329b630ebc83f4dab8d1a1a0c14086aa9b53364c3db412b9b261edc39280a71b2602ac30c8a1b0ef225743f589591182254c5ce87c5141626ec04d83ff1b56047c2dd8a13141e18146d484c90ade20041db85990fde20dc026812b0e6e141a6d5cd9314361de44a98c0912ba1fac5ce89bb013625f44fd83b917e611942338313062a44d40e48845162e132c32a86610cba18ac10b4b3f8f8a289c6c385c31b26282c05289bb01360224043808b0df63f041ff83a10ef6254c4ae8b9d182a1fac2328467061a0c540d789ff0e461f8450f89050d26181c8368da9167e3e826d4c60519df26ec04d872508ce44148044bd1906e072a59fc0e30cc23cbc1b547e383c2241a330c3b3167e038c5e840a58cc2286c3f18a2b0c461de44a98c09141e335436880a499cb12c427a40a5814a28bc3308db10f5e1f046d48a26999b0b442324bf38da21cd43db83ff08c91afe3bc8b410cb1198631c8a1f0c7633ba054c1c708cd02963f18a2b19862fcc31f863d120e029435f876700da022c31d85290bba03146b48a071446177c3b480ab015235ac3d287a11ac62fa451383ff0da2280c50583810f9a19843ab4bf38fc628ac67280a4854b05cc1fd40a5814e02ac052861883eb1b5c32b40a58ece0224043808b00da07d431d863d0a52175474182a5142633342bb863d0c7e241c056863b14461f8c5158639143e026c4be85e3014a1df46658953173a2f644a28d351d0e1e8429d910106b61b7c6d540a581520294044825b074a0e841cd89ff14162fcc5014ccd854a1f8c08f85c0854b021c044808b0ece01b40fa863b0c7a14a42ea8e830c7218fc48390a913f60a943f183a714550a962b885e30c76288c3f18a2b0ed202ac054877d1996254c06a80e317b2280c74387a11ad60ffc3688a27070219843a841f58fc628ac04480870116286c66686410c92191c4838779015a254c5ce8bd9182a07d41c982a51f42446470b8a13215227ec0718eaf1d06462c503833b081a0d92854c7670ec204448864e178fc628ac3bc8953173a30545ec9031215203942b789bb013625f48a78b0d1c2d453e0728c090c4626ec04d897d0caa1964370914ea15315bc4dd809b12fa424c69885990bda17ac85446bd8bce1e82152cccd0c8e19244838a1b0fc628ac3bc8953173a0a940fa8bd90f3a1da43b380ab01520224043806b00d2022c8c6823307020ffc7438e830baa462c35e844d09061e8c3a986e1144d46363f18a2b0ef2254c5ce82a517b21e743b48089010e01ac034808b077a385c103838107fe11348c58e871d05462e3b38b369c2f1f8c515877912a630243118e1683eb286c3f18a2b0ef2254c5ce8c090c8e192448387690c4607d4152837f040e385e5ae8a0e854b1d9c04480870116035406285d71d5e3a0a0faca1b0fc628ac3208a1f0ef22564490885912a63054604895d0c8e192448380ad0d5a188c044808700d6022c7d0823723161bac376918d13fe0ec44ed82130cb23cf415281f50932348a0fac97d01361fe44dd81f5047e1f62152cc1517b2107c70b836a83eb26ec04d897d0ff21fd43ec885f067a0a940fa518d81520294044825b0519462e3f18a2b0c82287c3bc89591242254c5ec8c090c8e192448380ad0c4626ec05480a5013625f43d08d270caa355c10a820d0a7227fc146823b0cfa12643e885ed0fe9333650d87e31456188c5118ccd0dae349a8c4cbe9140d32ee3708cbaa30f05cc5034d098daa34223f1c7e3143618e450f863b1446461c38f8a26a30f1f8c50d80ab01521a6c8c3518397b236562f187a08fc7283c6ca8a2723121a844ff91830f1613243f18a1f0c4602ac05487530da2195448b8b770b7216fc509899513f546266ca8a27015602a48c3c7c70ea936566ca87e3a30e284c3f19182a30f16e48c147e38c821f8a8c2c03308cd460e46c9178a30305cc2ed517f968233528bec8f122f721fc5984fb3867a3eca8bbc343047a0e228b8c4b90cd531c68bd91710b3e029c052808718e245dc3be4c718ade287c04480870116254c5ce8bd90c0245e474185df1b6217cc2ca8639145e12e463887a08d171d84345517ba2e2287c8bd868f144e283c4dd809b0112021c4be808b0ade1de44a98b9d17b2180430291791d06177c2f98c47145e13145f8c7a50f420b5c8808bf0a2f736c48bcc0ab014e18628bbc393074e27ec8bac14f02a2030c08e5173874e27ea8b8c0870112022c3008e83014e02ac30c856f0be628bc2ef86051376026c4be8779188e254c5ce8bd90b2e1e843d2818b0a760b5c8b7cb17178145b632c875b06cd45ae37e86c4a2d30cbc3a751318d2644c28b3c727150945963f58464a2c7068c64f9161803e03c27e4c34113963f241ee515f85721b328abc37f06f606848ab515d86960dec8adc42f086201ea8acc34d0c7e0dfc1bd866d0ce206842a7915785d601ea58dc64905d22c6c6ef51558d322e62095c46508d2) (ReplayFast.packedGroup 6 0x4ac51789bb013625f43bc895317b22fc25afc12b145e17ac5af87a112d2236c03480ab014e30ec337ca130cde16ec30c4c3b825628bc2b78b3f141d2d7e0958a2f0bd6236450580690dce14ec51387cd1a7a16fc2dd8a2b1426288e2b78c4691b304ac517806913f616ec5098a0f0ade288c4a98bd9143e2e7459f88d8943f106c4ccc5ed0f492366511895d0fd601a40958a2f11b228ac4cc811f1376026c4be8b5f143e1f7c400883d03960bd41d0846a944723645758a2a943f10644dd809b12a62f643d188010dda1b7c3748a1b1446289c61d872d143d2d7e03488d9145626640958a2f023e026c4be88370fea072c1d084190efa38844ae82d10fd611b259fc5eb098a16524fdc8d9145602ac0538c710cde186246cc0a700d216fc46c80ab0c3126660348605142619bc2dd9178920f0e841c74785861a2d7a052c1af039501ae348879480d301ac0348d3d0b3e170403480ab014e236430e406d9b2e3e82034c06b13f604ac51780a50112021c034808b00da17b42f185eb1d062cfc51587cb0f8e282c513845b1b2e280c4cc83ff080e281c1a583f707ea05cc078838106fa07e43c289070b0e1db24ccc39f020a02944dd809b12fa26645ec87a30da21b843748a1b162e345483689ff062a11944508881071e18146e84999873e0414411887f113e0e3c232801506261c8c4cc4d97873e038c20b8339165b2cb45984999813626ec4be838b06861ff44288b1715f20e3c0e389990495341620c86e91c41317e071836a967f1ddc035859f18bd2cde2c48b36824b089c1c0406d80d6167c0368a270f8e3412036ca0f024a021c044808b167e3a0c035856f13f604ac51780a50ef234bc5158a1b11b21f2c5058d1500da1e844b488db1872165466c84b9140619c4116820713fe319e02583b518cd01b6052806d0da21b54511866b09a2361e2c391189a2b23643c59178824b01ac2b789fb0b3e04ac51780a512a625644a88b9d17b2216446088e30b2e165466c87a10972280c36886e1143619cc3358207045a27fc507812509c2287c3488d059456317e2e08c70824b012c2d28505024a42fa59fc60100d702ac0538a130cde01ac51585b90c311f8e6148eae80d727ec0358a1b074e41a40958a2f0112021c0458a0f09921e044a9895918122e745ec88c10fc61b8437586ed144e1f345058f2f167e31fc62f8e8319df178c8074c5f825628bc509866f141e13245ce86eb0dda2cfc36b8a230dc2222c4dd809b12fa16042eb85d502a6149462f8da10b3217b43cf875d0ae615d43fc87d903c2079448383e3230d317e5ec812b145e026c4be80e100ce1ff446a88490ac63bac10b81e103ce241c47881730b1e462259fc7590c5218ac68285988fc7132466a8f0f0f461e8432e86290c5617ac1698d0480d727ec0358d1520d233bc5078c5f0f9a289c50780870112022c6ce812b145e1df44a98c1517b22e746cb8fa10fc638843d286e70bda42a23f1c95317b204ac5178ff301c62e7450980870112022c74185810cde26ec04d897d083e103450385d70baa05cc59f879f0daa1b9c2cb8a230fea3b2429287e2967f2cfc6c34d979426021c044808b1d0616043378d991b2e284a62fc9fb00d634540438089011633bc8348a131b3a3a0c2c087770cde04ac517806914161f3c7978a030bae36643b28c5f07b20df406280f09b3302942eb876d06963662797c77d12a630545ec8b9d1376026c4be84170cc2330457f84c50bda45326cec12b145e15c42f180a50efa332c4a9895912a2038c5ce8bd910b2280c2ca8e870f4212e426284bb05ae19cc6828207045a27fc025827103de07b4454406b8cde02ac053806b0c3935666618e8680d70ffc67789fb0eee19bc509812b145e0294044808700d601a404591731e5e1df44a98959173a2f6460a88591d0e1e9474185ed0bd6160450790a91406356451387cd089a0d2c3b685d70ee6317c0b98a1f13fe0f646ea804b048a081c1384d599426160433780a500da1cc436a8a230baa14942688d9d0cd619cc3b98d58a15326ec04d897d229a1982797c3ff1e5d33be67783ff22e61b44797c12b1c4228ba677c66f0156029c677861c9acf178c6ae4cef9a2a1b443bb812b145e02240438069011601b46778a270de61f345058e210efa101c20b8953140e280c5ec834b0f42178c7418d6901e20df46b383809b53460c4a94cef93f61b44035806d02561cc467787189b27101c3d14d1f81e20e0268ac9fb07260ecc1dd8a0313fe08b468a4cef967e1de263bc41908c92cfe509866f12a62f640958a2f0112021c04587a10bc63a0c59f85812232256c41480a50112021c04581b5035e1c8c50f87731b3a3e8407183b302592cfe4dd809b0c0e241439287e0825702ac0538089010e022c6c98f2f0f7a1f043e28a2b144e282c30c812b142616ec4fd8a0f1a06254c4ae8b9d0fd631dc50d8b3f1d06180c67786fb1b0d33be3db83b91376026c4be83ff0e4a119c677846498ef3cbc3e08a270f7a28ac3e28a0b014e364c05586190256284c2dd89fb1a0625743f58953173a302450783b91376026c4be8c771b520ffc392846708ca06bc677c1c9062640f263bc4c913f6021c36887ad19aa3c3c32e862501aa038c1038a1f14060e044b08d1e82573cbc3de8a2b0f82021c044808b0c023a0c59f8a270256)) (q (ReplayFast.packedGroup 6 0xce44a25239886e10d403d52378ece2d4c3638b2105d6151438e51458f82451291aca53076e2a3a919c4e1246318045504ccd85ae3332403c2d3100d45de1ce9176a45f222c6ee4b1b87e247e2034c069163545260349148a2a301a48a8515780d2455a8aec06922b945160349144a28701a48a1515980d2456279ac0691e6900460348010a11701a48454be380d22f8a82ec06920b9426603490989c3701a470d4f0780d23c1a81cc06920712fee0348bfa9a7701a469d4e7d80d239f2731c0691cc539b60348e6c9cc301a4730401980d2006200bc069002d006e034801a8e2b01a438a4dd980d237626efc0691bbd38760348e1c994301a46504c2d80d230b2648c0691921259e0348966976b01a45da4c9380d2324a591c06916452d2e0348b4a96af01a45ab405380d2014a03dc06900f52c760348b1c960b01a45824b2180d22c82916c2d7221d433e1fd83f5037e433a915c56f15e548a62b985751675489e3008ac6a44b01a477b80170036006402386868d9327a44f689e10de61b220fac62703e9488e1738236a44301a4029828ca43f065c0bb521d8c7a18fc4a5521b80d2422c3d8921985d20e027c9c06900363e4a90bc6d719794856034822d20da19c42a79156a4272d845848d2324231d6c1c64fd787423f5a907c61b0c3e15242b54fd79fae1dea8adc06922b548360d2844ca4170bac1748382a41300cc6c9520781de0efc726520580d22c143634f9580d2006c7ca5203833246726dbcdb7171148061cb82450c4a084c32c890f23ff2c241c45011a02216928fec0690032005c00d890aa3f71b14365864923f30c0c15d513f80d244fc3d74f4980d21efc7a449338ede24ca821c3cb0f92410a8fbc559095a149a8fac0210a420af28f9c0690a3a01ec2fa81650bad47c63b786990d0947be1a98351128546760de919c8e87186c3a18618a3db13c48f5c5670ab547a63128cd4a3cf1b5453851e58d1e1a128f1c4c909fd47860b583faa3bf0ac436351dd8f9a45a28edc84b1085476620c831308c9475e3fa87f91002211c4ba8e0ea3ab077430f4fd792ba1fac4a88b0912a6222c5ec840706822fa46c990231b9a0f7c1ee853d03061b543fa801503d63f5a851c5cb0366428a8e9c62715e547461968494a39f01a43a7874d065a15a46ec8bb50f71045608a808ca39b236c69a51cb8382034a8e4c6d11d2d471e4788f4ca38b0d041c8410f821e02328e1c56b0c2d47063918a72a37f1d3c8dec2d9066102f605e815c9b8b012c6e251bb849e0a4a8dcc5b90b5946de3938a70a36b07c415151b38d2a1a128d8c0690a4a14740b5817300f62c6c04751af820a363a8d6c5230a4a13ca8d5c34114c546a62a18528a34f0e541c551a5a1421e828d1ca81042629328d0c5dd0baa06640ba519f950e1b84540519d819605d26d1ca7314de368c5334f7780d2005c7bb519b8c4a1952588c573041a2c42657c3390ade04140718399166221fc4428b9d1052165c2ef8caea2d701a400c801b002e253277bc0691ded407e4b9901e98df0d04637400784ba001a7dec5711f79144e3238512a25b0e7c5984e5b8d5a396a6bac6db1ae939c63b08e708d1701a40ca807a8d0f1a2c343501f8076407a881c75b225932f63128cbca17b00ac85e4b0d80562c32848c39d2121423601f908c9f7b0cec7de41f386ae07ca289c51322d53aee19d91028c6f0ee431b4dad872a36b2250c9a71d75003e250800e9ce31d9c7384cdd8c4e3372732c6451cc9457e324915e9f1b0b2c7c64f4f86023d3a055c559015543ce0fc90f29f07032c7c14f7f8c823dfa8ccc0690032005c00d8934a32f01a400c80170036253a8cac069002e006c00c89e2983f01a460f4ef780323bda8c9c82b11c1464621687b2a31f081c25c8674a31b00741138dd49ab70e546ad518b86a21db28c4c2071b4d461e02583b504e9460e3ad838897cf012c5f38d4aa2f3007c0ba51738d362dca8a7c40d13dd4536071839906c9446620390daa2230e646a550bf87860dfa854c40d0f4541a61169003877a0dea797c2d3059e09b2717c4f300420952705d11112493746348876f0f31367679082690a0d36661cb82131dc62e5c6d74d4383fe096a69ec1f90465225e21987b6884b225c2124c71840e2fc62ce8bdd81aa0e0a5eac2b90d8d2d7e5ce8c091c161652517c339071928ae0808130944f18ac0f186569437103c8014a1385a62c62507cbdd0ef1282e5ea838c940f0ce47174a039c02045a4ffc4cb188d27ee1678318937708cc1bd497d83ee08ca46cc3b70ef519be37287f482570a5c14a81f7046d02ae25684f4814f16143b6409b8dea1eba045c18908cd022620b833906c9021e2f485e7162d01a604380690156029c2b7866e810f01a44fd85bf14561de44a98b9d00d227ec2df8a2b0b76284c0958a2f11b2282c507877912a62f645af8bf10bbe17b46388a27010e1de44ac8859127e254c5ec8c091376026c4be86050e4a2be458b8ff30dd2408c50187a3140e0ffc16782d306961cec7908a1b1bde0df44ff80d50b3213f41d28274810f26ec04d8089010e25f404583bf1f42345630287251fe62c62638c8d9141601a44fd85bf0b7602ac61dc7cd16e12fc603489fb0b7e28ac2dd8a1311b2282c0958a2f0c0a2fc451387cd1a861de25f8c0690b7e28ac2dd8a1316be) (q (ReplayFast.packedGroup 6 0x4e262c48e3b002d4df60df808d26df16242eb52e3a70a1b12269d2e309a64d528fdc3a7147d134e225932923f6134c4f585d489a7112c26985db0ece1b128fdce7323f543de87b8948a6ab4b8c9aa866727124df49b78b37271a1d8c2c389eb1292011c39392ad23314e3659b93650ba94df604b830305fe4d246d991810bb6023c1f3816b099e4df28c0c589230100560128014a6ef4c5c2b79376a5cb4b940f98a8515061c7c543538b8b6e16b42de8f82a7134dbc22e80971b664b8c9a485d4a2cf459c541529f8d1e1a4c9c285d902a64dec94f877912a6222c7b3931d270f2a143908a86a70b150425384d0a53f2a2456e8ae114ea0cec36a929ea70746742ec511fa23e294a9c0d1db07014dfe5448a7506760f7a9bec2ed00f54dee54581f314ed4de653e81f314d14dde36a8ab4a6eb3e2c4c15373950a1b545435371a61e29e453e8a7b150629348488a34a6df02546d99328a6db3e3c3bd895317fe222c9b3936326d6263c4e68a0501322a2a9b5c33b08020f7a9b4cf8f0ef239dc4a9895917fe30544608f2726c61b249b3809916ff2dfc4c75367952e1c9c54a46c98d921c9c4f240cf8eda175c2ea80cf26cb36cc2538090a347468c5315363a36e29ba9b0ca87229e29ca9afc4a509e54d761e1837c91331a643b78898a6b7005c011535588964d542ea535995ce0e5454d53578f061db29aac58709a927ae2c385890121134e00d801713d6134a9a9c7c30ea54c86062932098a331449a8c8910ebd4d3e19c929ea69b19548228b33261e25ac6c9534b81963e0c9908150a693161c2c4808ea68f37243d1534595ae4d0e3918ae0a683151c26c533f80ee01e4226533d9526105c536533784460bb2993c31515254bb66e4933715a14b8e9718021264e4bb431f8667267600640b885d91b661474268533b86a20c1499cc2b304094cde56f86d315c54cd692d877aa667294c46c8a8ea64f4b8c993533186061b1a997ce91265b297c544800714e94cae3e68752a64f008426a84d10c7e199c03b8541264e4ca60df85d8a64f007400c8c1f02ea0c0c2ed876b04094c9654193238e462a1a990c19502e94b8e04a92e3263f025c22e531b95a24c6c571531d8676314298dccfb15bd4c660a6814f033603d298bc56f156d4c565718adf0e3e2b62989ca7317d62912988cbb50f6d4c3e2b78a7ca61b1c8c571530b82ea01dc268530992264bcc72dd2f50cb2396c538821314b54c1e56f872715b13e3e7c78adca5df39dc3c052e3a5da4bbc97153058ef22b5a981c097012a0e040788c1308b54c061e29252a5ff2b5497ec72715b54bee5688ad914c229dc900c33924014be63228b4ca5ef2b542708aa8a5eb36e4565862d15914bce565872715914bc619486a8a5df00842c085d50a2a1342976c02109a94bae1bd8381078603c2974c6270d7d4b9e5588ab719f62ad2972ca6f14e61c7c53852e38cce18fc1a8802109a215042a385d90ab60fc427b868104094b8621b807aa5bf151c26852dd8e4e2522872d0e50e461c847bf8934a5b71dcc2d952d982d606841fd52d796760e2296ac5510d894b4e03d851d1cc14b461a586c70dee38748f0d15b23c14b3e0e081bd07f94b36182845aa59706f4065811ca5932b642f18abea58f13842b784ff16ee22b2962c07700f2113a961c1511c860152960c213075209c28eac7cd23a94afe1a983fc9f7708b41de838292cf1f147dd8966a57b1d9c2d84ee58f9a3b9295dc32f0d2e0a52588cb5d1ee616745888594a1d3110c8744fb986963ee25b4cb6906c94ae669a85950ae22aba2dac07b23b616d295bc21f23754ad634e9214a5670d2445452b18eda0d341a78046a55f1da41bf52978c72093c94b52ad8c721a0c346869304a94aae2f18d08a55318e434992a784422d52952c34f069a4a6a951c22907053a2631c86930d09055e0ab8e889d570edc75552a1860a095294fc40d21524a763da83de9f7b038c53c8fbd15394a6e2778046a533105c23352978d261a2294ac4ef0d194a4e17f8752a523201c1878274a51f07247b1528d8eaa1d341728330a517211c3fc52898a4a1b128b2d16512dd4a1e27784f1002e011a942c01b002e00644ab5283a44a465433f87670b6d4a060d180f0a4ff01dc0cd927d8ad6186293dc6450c86010a93ccdd501e201d41194c038776012c3c08c03025d2f361dd804b179949de1708332a4eb155c2795273844e0dfa938cbdb17d149be1bf837d13ae3dec8ed526d845e455c339461580aa053430a8146a4d71cac4005057a216415a3f6c56f0fda1de22dac0ef06f916be2d785b4a4d3178c2e552678e921cf417651db887610e403d42d18bae17540b5851d00f5005620b801508ca0d8c47c825f0496476c10c4099882e22844b48f7508ce2bfc66082d10131499621a876b0f620b7c86780d107f5498e3b386cf13863d3a930c5870b1224d292fc4651837306c1b1525d886a386292dc3a7074228da92cc3e507c20d1c1a48411081e2c3a92bc15b1eb949567d783dca4a7087c1bd52518f661ebc385908aa49f274c3128be4a49b1f2c3cb4073880e2fa46c9846708ca179c2f48ccd00e5021e392895317b2408c301880115f2021c8a9524b8bd22c62924c2b50031491e1cd8a68a48b1f1461e524397c61eda920c7470c3548fe3938ab2a47b10ac214807aa477) (ReplayFast.packedGroup 6 0x17624d6d2e507e2112c32f89ad0d361a44a20c6c525e126b633392e507e2112c8c08897135a134403b85471a3e5102a10c5810cbe4d7ca1054418cce3ba4a205339a6720062a10c76327e926b697283f10896510c33384d100ee151c03c865f09724b4c8c08d1f0baa18642b681c528420d2c1bf838107260ffc7c794450e4e26b454a544595ba26b454b4d1f8696109c6098d1ea8874b9444b86a909a237bc2a394418f9e185a225c34b0a82112c8ad866707ea2fe49ca81730d160ac41569364a87f2a045269201150550f63908a84a8772b8ca1cc72115bd50de0f98a6ca5cb1354017d2e5005e327ca1ac7bd0f5d50c646d8598a85f07cc7b452e5805e199c32f83f120024b8c9725383a70616c2972c07900ee4e1464f869f0d221a6c333943125ca4e14a11869f00aa1a6c333865f078250bc1bf85d50ec616042c480f1286a1e2c09f849306660bec17e8205269150d61e08b95090e45d4a0f814ea86716fc5d5543180ee1a7c348869b267e4b94a17d423285216242ea542d9592296454a89d314dd50ae57a8654a8530e041bd83c701e100be64f802ea80b330c3d2538f89ea16ba938d2710ef14db65118a8e9b9f09146e7532f8f4a4ebc5318cc114f14c2e9d7940714c548be3d287a11ba61b545438be9153136ce0469404805f13546d9938f005e1edc34783ff270a50749c385d902a61de491789529b674e3c01787af0f824bc2241c1051a5100be6d9802e819f2a14a068a5a805f4e3c26a84830d1e1a742688547270a00bc61d8f8f1cea17640a9936c805f4e3c26a848309a2151c0178c3b09a24e14333865f267e033c2ec858926154a7e3a58492a4df06242364483805e4e3c24184d4970f1de45c38eea8907120c6d9d3851adf16042ea40cf8bb24f343b2834d019d120e99786670d5213442a38077270a36cc2ec9321261635bc00e929f090649bc1df85c0a84f03541c04db38cce36cc997c69325e136ce9c284d100ee151ca0e87cf284e4cbc9bd91e7284a254c6d986d517b229e457f8a62a84f185c30e85d90b8204fc0a28d6f06fd509654381f314e5479e54281f314e139de06580429b6739dc9d781f31c420afe8f38a72805f1354017869d0d1e4e3c32f8667012a36cc04984d100f20afc12c9425011a05bc2ec5425840a508e3b585d4a83316042db54158ec61752017d38f09aa02546d980930cce197c25c94190d26134403c8547057e50540ea802f0bb205bc0de808d0baa15b43b58581040a17041408283028e508606a8c7b1f1d507e0de85d8a83302546d984b909a2151ca0a802f282617640de85d50ada16042e09419283b2b743908ae0a8335064a0dcf6703e64e1aa0cc3bf0c2a505e06a8c7aa82b1f3ca09c5d9036e1872a08c1931add503e155831f863e0bb2a06c34127913c7e78f8a98a71f4e3c26a540b832e35baa04c3151f91501e20b8a78a80b3e4c00c91fd22d6465c011889b12063f5aa01cb7d131550064908d22a7ff0f4c0a353fd89c2348a86bc1a121ad4fee0718c7aa7f34a2c10b53f798f606346235327a64e295a9fad1951cca278a9f9c0c300854fc61de837ea16b005c8cc801921694fbe1268204a7db29cc9f5c39b06c94fa655d8a7717d629229f3c16f01194f9637090a8a7c715bc822448386fe0e0499f8483090218829f0c40d07c54f7632493d7a4921b1a9e6d321070146ae19c91aaa7830c9c99553b1842629da9d5c01702e94e8e5728a61074a4eaa9d0c21325d14c0e9d487a519f2374a1f8c3f127622bc49d0869b0d224bc697f87230e422b4a933c3c106f9134e1a593cc87e3134c2f993b12742199c9e0858715e24e8c25584a5094e134c2a685df0972499c2fa807b25e234241f887750eda0fbc2ee43f1803e04742fa807b0b0e1a4c02a93dd27be006c22d855b0bba157430483f107de0bb4981847526324f5a9efc30305fe0bb29eec3e70bb9342656e8ae11572342457253d79d22254c4ac8b9d11824f5c3909313a6262ada978c5dd07e20f9c1f782ed0eda0bfc3b992f108b54e6654b93978daa2a62933d3a10cce4f049d8858715e24e8c25284a709a615342fa807b0b0e17741f883e705da1d2c9334cfba72e4b9c9cc8a2315ba33ec57053db8ee616b29ecc39b14d94f5e52d8aa71dd6290a9eac2b10d99499e933929327a7156c00d4e5d8ee61db41a983511cb93c4e7898ab0a7a32b4c6878a5aa79f1c9c36e872b09414f361a88234a75b1da432493aca72b0d2c9ca53cb87ae12529aac58726a94f261d28bcaa78f1db4729834f01194d5600f852526a94f162fa807aa77b4ef49b987a0a78715bc55d53c189a64ec400f8587094e4d52684c56f1a114efe91f8ab4a77b358c9ddca731ad629c29dcd32d14464de29dbc1a3034a0e0298fc095263d4ed653e810514694ece8ed8fbaa763327c2694479a61e311a23bc47708f2187a5dccbb91a694ebe206840714c94eb6069808ca7572a2c56c8ae51f8e29829d4ca8117d22a4a9d3d1db06f94e963e48c20a6ab4d542ee53a3812a06fc6d985dca743134c9cfc54d09b14e763df8e00a7370cb49a9539994462b3a9cbc91716662ebc4ac87791a6a2ae29c9cabb14462b929aac199037e05d2269d35509a64e149c95395a2b60e029c9c5d50bb21d9c1f886cca723200437387f489a74d54269938f8cbe4b8a9c6cbfd1d55)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ec3b087650ce6089411789bf28fa0fec22981730ba2197c6b584b68cbf250c49a894b201624321f8d3070d3a17c42fa807b0bbe197c1f8915b069608bc8ae8381072603547c7877b12a62e7469893be8cbf04fc2f885f500f6197c2c092ef22b60d2c117876d070218f431f93f30b6e02ac6258046a5df1a741f8c5df25de25a41f853938b0217740b982ad0552011c6b5c4eb08f1199e31e863f0085197e2ef87610ce608bc9838f8f19860fc63d2944727a504fe09f854d005e51cc1f844798b0e006c0b885dc87e304fc2f9939f005e1a3c34986670cbe04fc2a685df07e212e49c284d1003e00842c384a50bba06646b5919d02ea024c9c98af108f134263bd8951161231ba23cd3b91a1211e4956876527994e4e3b994189ad701ec2c385dd003e4f540b89441272634249cb8d1f1d22254c5ec947f1ad652029cbc77912a62e745ec939728f603542ce5441a7b616ec4b0402f827e153401784d8a7ff2a6c20b8a749c4b1dc42db4d8d812a06e4907402f827e1534712802f094e3634a38865f28814db63c38783241d363609f85f31b194da602a93fea4e317d4306860b1d5201ea8b1c7a5272511e623c93929b1b389401784a70cbe5104712802f094e161c00f813f094a0084333865f0c961a7457885dd033205d4049854d00f6177c25c82c122c649c419682ed23b63632938d3931f1e11e623c927126d9458e398854d033201ec8ce84b90b5e16dc30586090b761d94610875322c64e8c171838126d1520e3b585cf20e152065709317188d51fea3f8ab4a6cb456c1a59428a3731dc48dc4e25827e15341f88e2500f605ac0d283f70ed60d441a985dd26ca149464f4e25a70a389432f93d525e14eee3088490a72f1e943d093bb27a6105c9cb4e25827e15349c284d10b0e17740cc807b094a008434e83f104ae38929e9ca7119822a5a712c5870bba05c49e991eb1c4a006aa3fca2315b94bbe5ff92ef1f1d4f4e3a5832127a551f63e6832d247a124424681dd07ad51ee9ca834b05b6513aa3cd12114b151de02380430b5d51d6196923d05d951ce34884d8a8e31a6c26c546f85ba1b32a36ca5d15c62b345438a73148a084c1d78ffea8d748f41fc539fa73e04faa34ca7b14a22a946e78a8ca8cf04ec2454d8d8eea3632a32c7c72825518e07889d6a8c30d2c3b6545da8ba395c538545f85fa3db2a2ece571dc6296a841caa714b62ad453890831485516e193849089a70fac26982eca8b31d941fa53cda3b643e41c0837b02ca0efc07850f9a1f24f3209fc13f094e161c2ea5241a4821862a2bc56f1571515620b8d48a8a70414517544fa2b60fd2a25c4d307e90c7e21482a9063d511e9b1872715b2105c54a542187420e945274df386a237ca225c35108954ec61988752a7432964989c72714b54b960b883fca35f0d4c3b64e6d86a239b268ac3510c8a4ce41298018935b0ab4102413f827e4e142ea43d38eca0d444f1413f89aa1d9c9c286c507a650d43b383d30cce40042a3807900ee160493984f7270a1a7c34d92e5027e0fc425c89ad0b021dac2b687672886156c99c823b1bee0ffc22887cb0c3a077468a8a6714de29c45348a3309c218b48d74d15a6262ad452d8a43072e3452989c339274222b44558baf12d24c4c70393e8a7430ce43168a59156636c452049ad8b1226b2939c69109a90f4e1e984d4a303252c4a1892b121a4e844a44d15867241fa364d3b114c10f4e2c487630ece1b244f186c907a61a3c97293852886134429792df0b1204fc25c915f284250742c0856d0ef2254c4ac8bd911823c9c8c08adf14e227a44d58ab515b64fdc68a51818ef216042b6855b09b643244a888e3209216940da895911823c9c390926b1552233c2b184fea1931c8455b46158e422b8a1e9c13f0b12134403b80f50d2615b497284b90f5e1edc21690c91296250c0218c7b07a6038c30a8940a1934b943db84d10a8e4e1433385890ed61d9ca2194210bb20fb410286810ab51b2633385890ada1d9c09f938521921b244a5894324c20e6c3bf833912a6251436289488d934b949c284d10a8e01e403b858109ee04fc1f886c9230230ec2285181a8861dac3b38df70ab64ce2364d38525ca510c26885470b0213dc354855b0d91432626885470b0213dc9c286670b121d9c972914528861aa4362855b0d9226b6a2592608d931dac3b3944688970ae41fe414595261b5c54b413f993e0fc4972844b0696225c8c089ad25be1354268865f0cce01dc68f8d6f0d921a4434785c128a2513c3e7813f2192008a09fc34b0c3a04fc0a29272a89f1b341f685d88d9326b426a866725ca0fc4225918106961b24a24c7910b7e3752364c3f125ca112c8c089ad09aa134403b86671a3e14bc32f864b25be12e4a24869d289e43dc1a58d6f0b82514444b93070e621b22a28c38102860dea364c3ff1ade510c1a585d50bb215b41f682050d92025c12c46c9840a08ec00c82ef1f1e1de4623895312b225445ec88c112422c243d18f270d92514463d87270dbe00a40c68ab321db2c5c8765451952e2a9c5698a5b156a0edc1c484e10eb6348aa27cd6f23020d2c8af86cd1296255c2b78c7b0bb203541f68380a89335bc27b918106961aa43629449289b24d4a25c0230e3e2522a24d4430ab6511e00c824d267126b64d684d4a88b1c9c55a544382e2) (ReplayFast.packedGroup 6 0x147403d819707fe2c8c9b79304a92f33a435441b186824dac8d381b1016e2cea9d9cce925e132463e28c90a68702542594ce981861c142f98ce8a07317b42f587f4819f18ec29292891b0e17740cc90988187030c56b80cf2685360650889d91015358633286fd22ad1a2e07783828187358406180cf005e1aa497893251dc208b4776863b0ce61de437e86d112a62f643d08d930bbe1a2c3b59039077a3c7a345cf1f0d164eca6b0c0cf1ac2030c6c091ab0c761de47b48ee12923254c5ec8bff081a42a4a06c6d1291d360606180cf2649358606792f0921b0e6c53340cf819e1bcc31d869d018600bc6c08673040e08bc11386c50a3a149403d890d14be2aac544894b0b120d3c0b480ed0eda034c07c8ad70eea0d041228111148e012c1d18a0a921b00bc6c080cf0de618ec339822f0186089c34e86c50a3a01ec2928207292235843ba9261281a24342c48ba0a4c349845d089349ac3081c36285250a3a01eca4885811ac224341a0834f02d203b43bc80d312a203e40888b091cd20e2a6b0c3a50d8a147403d85810a4a081ca48877b12a22c24a4b89351a520d3c0b480ed1ac1525e362851d00f614941038fc7292152560b485d6a92703e4694549194f62a0c526890b0cc616241a7816901da09143bd876d01a625643ba8859022209c40258a34a90b1f8446a9484a91f223492a4d81819e1bcc34e802f1b015236206833b07b9425e3189096945706bc515548b87620eec5195489823e0432a42c5030a0a14cc2b1547b83922c62067d30701861a74067468b8d16175a067cf8f019e1de2331c3a51499033e4a98bff17b2459c0678ad30682198c77987a28cc72b4c4a889e5143a0d049d083a516123f0c935895311162f647d689a7082252143fa85eb28f5033e39380ce805f198c0175485943a27944d38ad30dba0d047e1947da4d61fd232fc3ff2211030e061947d21321bfc37e865f02d6521491e9397290f0b442ec876b0d820feaa42d3970f9e05ac2ec86c10a4615ac0b582d10ed60feca40c19d0c3951fe21482df07e951f6978865f81861994379869d0e121c1c38a873d0e7e197c0b593970bae16045b8547b92a62f643d093068cbf1cfc39e865f06964e549db819b0c3951de19c8a6727fa292aa2dc327060d50662b79090a7a32ab42708aba8187030c9e8863b28322c8c7e0843700f6511e28e86c4a83318ec8ef5401886a2c8a9e8d2f1228a030a152c35305494f3e7e18e7a81874f3c31d80c327a22f542c3858921854f469e7863b0d8e0ac49cf53cf81864bc29e6d3970bad4f2e2c393698bae17540b5851900f54c166d38942a5b34e5c2ea4be782e62cdc8389396935b04fc33945b5885237dc4d644878c2e121c30c4225877e16d2061c0c30c763d64977869d027e4c147c98171044a0d2c339822f044e4f3c2c091f30bb9089631d92ef1eb23e4c33981710c76081c4df8b130d9a089428e823100f60d4422592d9259e11540dd936917cd0896173822507f60d4c4a54f93802e3e4a982c0c30c761a7409f93050ce608bc113834b27964f349e7d3cf0b0e162404653cf8eea31629e6c63b1eb24bbc39891990036005c9428903121a251c01b84e10ef2254c4ac8b9d11824e7c302872d20ae1b1496987e1272e174c21888d50ac61414025912503b203bc0d353cb8b024e7a9e2c56f1ae14c1698280c2a7731dac1fe539fa72e0b426fdd3311bf54e5e2f893c4a3ab16ec8ea53058c761a7409f8d6aa5df148c3624d818c7635ae3398d1f937e1b1a5e5c45328b5199e20e901886372004434831a87df2fe41fd83030579030e0618b370d3a199c5e58c3b0ad2159c259816b00f60fbc1178d1e9797199c0618b370d3a04fc2c08d6f0bae05ac0b8904b17960d2c6b58d811a3d2f2e6b780ab0b02175c5e5921d9f0616da5e5c7610eca19cc1038bcb17cf2b5c52f8aab14ea291c1cb8339048a2f9a825c5bb03ba49025e5c5810bae05c40b58d6f0f9a39d45e5845326c64f4439391990ace1454610807a979726fc2c085d702e235bc1fa82e7247a08c429f851503ee187400c8485060d199e0618b370d3a04fc333904b0cbe0d2c09f8bcb243a1db43398587044e252a5e5c69d19862f2c56c8a59154a2b4c54a8ab3260a0edc2b78a1f12a625745ce87eb0c0a2cfc39584a121ef10646668e2097971c9c5538ab514b62a5c27083b70efe2f2c4ac875b2801412e59b87610ec619cc2ea85d702d6197c117822700f6146487b4d0f944227a44d5809915bd199e0618b370d3a04fc2c08d6f0bae02ac0b581711a1e0d2c6b585b70cce1db26b5c7610ce6081c117822700f6145428c808f129651dc49a8947121a16ec1228bcd2249343e34e865f9896197c7c78ae70ef6254c4ae8bd90fd64d9c9b18ccd15fd312e56c8a6115ca2a7453b83b71a1d197e7c78ae70ef6254c4ae8bd90fd64d9c9b18a1f25324f4457f81af279d0fc61738450818717c42fa807b0d3a0fc406183ef069608bc8ae8c131a3e17040b98d6920e2159c23b43ef8f9a51f422984551f1e39d49b18c2127a2159c3939198818717c42fa807b0d3a04fc2c0865f07de0d2c11793811a3e05cc6b480c3209617721f7c5810be217d403d869d189616b462480ab0bba05cc333876d07de51f2625c5f10bea01ec19687cd247a18342dd93ca8cbf16042f8923d0bea)) (q (ReplayFast.packedGroup 6 0x226c4ab894f8992189479c872d0d7e466c16a94a283e305ec9cb8d8712a6222c5ec86ad0b0235bc71d85d723e6054c0cb81932026253c6c984071bfa1bac1f083df05ee07c415193dd10ce240c44d87fc929f4f744a750138f9a2f224f3c17b12a62f645ce8c0914f6263c4e68a05150613243128f390e5a1afc8cd82d50ffa2124a51821714fa07842c09495121505be3a380c3299205bc5688a811432268c16186ad0e621de44a98bd913ce29b46b190a9133217ac89549e78656279c6c3938905023c0449549e78bbe344c9d482898f9a536c5e4416f8e8e532414489e7198605ba4f3c2c30d5a097439889b713ea2b645568a8b0c4a31fc3bc895312a2302458989e7125a29dc29e833b041a1bc44548ec91251279e6c3938905023c044a6416f85121d1ca64877913ce0cac03a895312a2302444594a729a616242eb85d51c76054c8ce816f275602ac15586c70c461d842db91e9235622a49879013281e081c2c68658a3d31124176827b23d1534e6c380751e02250c046890b126a0cec0ba8625115215b42eb54a79b0e0cac03a932f0f4a0ffc10e94a70b12175c2ea8e3b233a05bc05580170556503c36391ab040e188c3b088a90b6e4c3c6b18c7f14cd087610e82af05d9279e4f3938984520cac03a8079077a1f348ed94d521de503c1c1938901e1279e1148d8706561cc41408f0113cd0a06114832b0b12175c71d80c502de005c15586c7255e0a048f4c457060d279e12e8041129e24d401b8903113601144f394ba85130b0c3a386ad2992097439885df23d224b46618288925b26dc4fa8ad9155a29dc31284c918fe1de4623820d12a625642ba85730fb23b245ce8b5f118224b43f7859d0de2038ca6954df809a141a144c5c30ef2254c14494dd8c8e4a22144c5df265e0caca6d8b9d0656177c99787cd0f4a0ffc8778491092a0a24a0791ab08ba4c7c0d48c8709ea4cac30485af29ba2acc5378cd914815376312872d11e215bc6c054db8c224caa877c3c921dd529e4858d63128547a666185c3299209743a382c306ae530c114832b1a2647a4176864705564bbca53801aa98726dc4fa8a2d15b22ab45458625099231fc3bc8a23188e254c3ae888b1752079439683e50366202a8f4c22906560b0c2e18d1305da0abc15591e90b12530c2ee8523002e529e0d494d529b2529c3bc54d995062fa454a54d58f9a07545e454a7a9aa2564490862529521cb44a98c09186223045ce87a10dd6132479394a6a9ab29ec5f48a8ca9870d3ca6151e9921602340488041008a2fa414683bd232d1d1e06187470da21be470e816b0ef2254c6048bd923d22c4c56851e98da21e843d185df07fe521a589cad923d22ab23a4c16b272e5204a43474781861d1ca64813f0ef20a2c536895317b22b44a5e94af0e924e5c59b82d1162624aa3a4d4bd0562472c3a485df166e175c71d892b02e2536a3a4ccc10f4a2a4c1ff9475054a0874495428b827e52bc14587490f9a53528e5c7670d8d2f9e1a98be72396005aa5ec6470a4a4bbc7ac8478a3c305ac2ee4a0f8696478403d4747a9921d1c50793971b0e2cdc168893516271d9c5ea4a0f954a2b6426482b106562c4c5078b371e0224d2507c2b116261de44a98b9d0bbe16543ac8a0e8e8f04fca6486250e8e0a2ca5e93971b0e2cdc16887670b021de44a9895918122e745ec8921186252a45ea8943120625344ab90311e721cb4a5154bd8c4a52bc12e873105620cac58994bd29b22cdc78094d6a9b719247ac8018a9b30ac458985df29b152f691e94bca9b3283c161825d136e27d45168aad153a29dc63f84c9297a0eb43bc820d188e0ffc4a989590eba3b2460a8b5f1182346c4e787ef0fea534e02685370a0d283e50794bd85da0a94103821d18fe251a145c13f295e458c8ad807b0516076c5e454af8ad252ba145d4d5050e0a2c8ae5163885e0caca694747a992097439887470e921f34a5e94d522c64e5c6c38b3705a21d9c36382b929ad458e1588f0116261b1c36587610ece1da48b18b3729af250c01b889b120625344a783ad2975458e05585df0c1617442d683fb07fe1de44a98bd90f4a458c2648aaca9ab0d2ca63915b29a601ec9cb816b1b0e0fec15c830326fa116aa69c2b104520bb2a68c0e1025939b63248e6ca99f457c6f9851d247953361a98be6a99721d404c4fa99f522bd46fe51b59812222c7d487fd162e219c57c81b307c246d41ef54c981861a9a99bc2af266d531e1a5915b297d4b8604f80a108d53e5600b8f94a4bb52fc92e92e0a98b422c3db54c3818a0e02813c5ed204d530617d86caa97f0fdc1fa816b296552f637b813f295d52ee3bd872d12ba1fac4a98f3917b2287c6fe87fd162e21bc57c94b9863252de0d7846a938f191c4e354b58a7a1952a59c2b100f552c63688656a95f1bdc28e94ad8be2154aa55c95d0fd6254c5ec841b01161e9279ccbd918121bac79c919aa95300fc01e867ca94f528c4054c778be61f0404d430f861e31daa52c53b0f41266620f89989a7b0b6c69e54a38c0a2be458b94a18bda44043d2549f89961bac32a549d8be61f04928549b885a1ee2a4cc1b7292f064c0ef53b3867223c29b7c21303e949b603c926ca60b15a403d4ce9876e0ee451840c399d24d1401780c327661bec31d8673040e4a24a4b822d044208ac3628b231f82) (ReplayFast.packedGroup 6 0x5cc6a982a4a9cb1b1c3b483fca9c71d941be535d8eca03bc9ae49c78b0e271aa70c1110085537e06e8b0ca9bb06b40e554d78eba346a5a4c29916913c1e3e28f06a9ab0ac415254d3860207f412d54c98bee1ebaa61cb050f6d523e200833b291d52ee3db935d01de2c1247dc06711f617baa57c39b19e105be15c8204818705bc06186a2a947066c0ce837ca9231c8c55b54818f861ee424a81d718594ace76492b30fa14eae3d9873d0f6d4e261a883faa6d31cfca408c2ca60719645cb8d5aa5d70c0c1fb51e9867622a28b1c2dd0ec22c72794c5150ab534ae2ea8d2b0bb13b5615483f49a3348f422984909a03302460a8ed511e131de00e80f09727334c0718b139726254a4a7c3bd04520a320b7c94f1f1e253c06192f31626253c061816f0be64bd43bc89531812340466a4b13929e2c4c061816f0be64bd453d87c1293a299c19d877912a623c42b68d3a962705bc2f98b12975313247934b138f82450a3f8c7f129bd2c461ae8c7a929f31dc0b7494b88020eb4232494394fa0cec534480f85a61e8a3a3c0a3013a284427085048cc348f4a5f428b899218946048bd916ba527c8188999041a1fd43fc84d71d921444478833f0fb2137c40742899a4a1d6459f428186ba166210ec32f077a1f348ed848c83e31bdc09f94ae82df05bc7c7816f15ca030c5678ad70c4a2aac264821d03e229d414090310dda50aa140c9b313e228a4544833b0c4a0a044b4891311b622ac6928b5d0aea15cc10687d90ff217b40728da085032a2419d840d099218943d285eb050219644878919115221ec2c78368850328a44cc89b30fea20b419d840d09921ab431289f10b86198410688d71d9222ac44683df03663ca40af41f183e205bca64828129ba04fc9cb8746850305bc10e8ae505860d5c54494c91556030c56784c915ae189451489f1136609742e1828112d2258c48988db111234945ae82890b2a22ac2f6834727f10a265d4857303ca49640d9894e85030cac54482891b0e4e241408942843b05bc572828b03e20874a5e939705a22cdc3b38bd512950876a5e8a7529922aac0618acf09922b5c3128a2913e226cc161832b043a10a454d8b13198225a448988db1a4a2c425f8c59d0b2a039468c4b13a97a177c59b89439e02252a145d4c9125a0a2c39e873f0e923872145c28b299124b637c9162843b0ac4152821d12951d1ea57807b125a529c4a54661899218944cc820d0fea3b2426b88a9067e1f4426f851110110a262ef8d1317d20a2454d435994e21034542416f82de030c97980c302de53241ac87470ef24c1c97a825d0e62254c4ac8c09173a2f64460866106ae254c5ec8c0925ea09744a181f51a0e33e41698bf09287254c60492f5154e31fc66a820705aa250a3a3c16f01864bd4a64825d0e621de4983895312b230245ce8bd911821d1c330cb1325d62a9c5388cd5206219823a3c35712a630241ed87470bda47a4975c6d719aa1c9c55251e992a63024a4f9397166e2f645ce8a2113d226ac5698aa70e5a31fc66a82d50ff2211c10b94a303c22ad44a4858126d11d1e5ec8cf90f4a2a9c1ff8c7f040e1d1a1acc73106b24c1c16192f504ba1cc48f4877912a625649b18b9d17b22c4c46086612152459a8f4c2c304521de44a1c35725ea09744a9894317e3254c6048bf1209733547c0caa51b7f1c9c5534bf18bda254c604949f11161b5c3cf8a2113562b4c5538a850fea1fe43968b5d10be211c5e78217068e0f724a1cbd9173a33e46899303154e0ef42648bf086b34c1c16192f504ba250c3bc895312b230245ce8bd9162623049b186610f46195c32a835921f9198636b86eb0f3e28844d58aa7099217b43308b1717bb1fc4468804d1f952c4e6048b9d17b233e43d28aa714e22d7426483610b39250e1ed807504ba0d2c21782291286254c3a385df166e4baa4a1c0790ef60e4c8ae474786ae2e745ec8cf90f421e9451089e913562b4c55386eb0992167406a818b070648b41c994ba82df05bc0f8ce1d0df21cfc39e93970c2e18740ec81931b7e17020b7c747018607c45408ad102de04fc3bc895312a22f644a18a6d067610346b189cf0bbe28fca57807b03b249042dd8ab10ade22a43119490928707c40b794dd2992030c09f94af272e01ec49694a7125524b610f834d17ba073c0b292410bae16049d541f182de04fc3a386ad2992097439881f1136e27d456c8aad1516189463f877912a625446048b1305aa250c1ab833b041a24b44548ec90a7a24a437849438ef2254c60489431625253e3ae85751752079439683e507ba1fec0c08f8092872ab456c862518fe0b5451689b70d5a1cc42e194af298601ec29e817b1d7d07c60f887789283076403d41f18e8e05bca64825d03e2537409f94af272e01eca53817b12a6534c4a0864917ba05942eb858112860ceca48494397b22e746048a6f14ce28044c589c9129e29a24a0c953173a1cc44a18935128e47a4a6b84c9081a412c3308940a9a7254c5ec8a63131e27345028a83121640c479c872d17ba1fd40d4880083e305bc3a381f129912f7632492ef27b9279e1038bdc83e30d5c09f825d295e4e5c03d8d8713ce07c4a53c589292907c69cb8d87027e52bc03d81f123d21924977834d043e4f740e792412757170407790bea3d3254c5ec8b9d181224d401b89471206))) (q (q (ReplayFast.packedGroup 6 0x1e1c8908e3b23852c1e1e29261286600741a6821f1ba926e64dc91228f131e240618b070d3e0a2c3919424aac350bc531555b8f9616fc0ee83cd241e02548ba55558d3e07caaa1c105165154362648aa8aa0b132482254fb860a096aa77c625269b1c8c9a64da39b4629b29add505149139462a8871c9ac318fc7284ba1805e42646b08ba0a4db13842b792c29c4b00649ad47899c4a0a2c97847838ec21d8c3b287890f061e1c93693970baa4f1e30b92f78aaa3dc629f856a9c4b030c58392f7196718ec3b885811ee2033c9e3876d0b7a4ac46598e24a5ef0a2c58380c30d3e35840178ba121324a2439192f6a31b0d348c652f7956e4c5c52e92f7148a4b0e12288eca5130f1c2df80ef03b24b0a6b0c0c30c761a7c02a802f0ec61d943c48787019e49b46b08673044e1b1428e94fb00f6024c04794a301da05a48ba811b8236034a5d0c63b0ce64a2411394fb26922e840474b078186480c58354eb85c20b8c1c04b07960e0a2c9864b07960e0a2ca65c72315994d365438ab7262e4bdc52289152a1a2392583c62505164c8c3918ab713da289498b8aa909920d0482292c70c0a1bac2b1872d160d448603b80790a3a17c44528d2a9b631c8c6d84f87802e53ba6d8ca5d2a1a2a6443f8dce85170a2c56c80c31f0e480c5418a6f081a0cec061869b15922a9426486a114b22acc6d88a41236a438e5378a1d13ca269c52c8a83152a50b41d494ca9f0f030c34d828b15922a942648ad90d42296402a87c724062acc4ca83c70b7e46d45ca87631d5a177c2eb861b2596074c990814c9d5b34d461494d89cab4114455940c932b2a0c1a08ab314820e8c0828cf722410a2e14580c30d362b443128aad1516550c35081f124062aec2b789952aba55024caca770d920cecaaf428b8186550c901869b0d420a2c4d189e1154628645408a57156215bc4ca8a6d0676103472a8a3f236a2a4c1d4809911b621d44558b3f06ca3bec3178f869cab438c7fe49958d362ac42b78aa309c21a8452b87c7068209144768a3f0b7e46d45ca8a930ec2373ca7b887e91db245408283a311d90a2e061954324061a6c350828b1d5a26544c78a05149a273453d8a7914c6468c26483a9082e44f404c49958c4a1a844ca8a51151a53b4533887113a5265635093af0c4a1f1c35684c921aa15bc8d5899511564b1c2df89690aba395499750d594a62a3c53483a906763522756d54301860a2c31292030d42015486a8a7d149a4c3c53d8a79048a424427084c91b1e19f451a80f9123a0f1c2df814d173a3ab286ac0c30d42550c901828b0c4a435454f94690ade53d443f50d58c4a43545298a1113b22a3c2648341167a373c9a684df10fe1bac6048bd910da2d7450f90bca1ab18943e384e10ade53acaaa8a3106824352aaac4c909c218944de8b3d146d53ae1e385bf2aaa2e543b0951b0bea4a7e0ec861a85171894061920303e21ab435085c3253e263c5028a7d149a4c3c4e68a7b09c253ac531828b123a348aa75c3c123b6554294fc6250186480c0f886ad0d42557494f8a5129da299c487896310e20cec20682131ac653ac1b4529f8f8e1a848d591b52ab6265631286a1099215bcab088a9132a235c5f58a4aa36b1f1c3508055079a07742df814f0c3e45d40e0929e932b15bc2648625132a22f46048b9d1d02318469286551a6a2724500872d0bda1e7c8da5561946628c419d82132abf22a44878b5caabb18943e380550782476caab955d1472294454f81050ade0d04122907b23895576aaa955b94a628ecaacc4c91379555e0ee85bf029e45d40e0848eaaab15bcaa9c6252aa3132461a83371152243c46b8b5d13ce166261ac4c906fa0dec06a82071869553e0fb8044aa9b15bc529554b95ea395a4dec04b074626f2aa4c4011a9136fe6df9444aa8f132472d5545803e045aaa1c0c30d421a6c90193bf1b7e5322901c7710b723dc62c08c490b5a02ac9014dbfa5ea36fc8b387270ade13847b88a5aaa832a2c5568a612a022a72a64d2f515062b4caa08ad88e1f1c3ca64554195922acc55286d709920d049f1553f8ad2476aa9ec39714e93dc61a08f711a45480e2ea92030bb9537e07294dea0eb042406e9074aa7722341ef45cd8ece1734a9cd2d513bd4a761a08407253a364aa9bcefd157154d656a95339532373c52e553195a62a5c6e78a5aaa5f2ad45988a42aa5b0e8454b552ba61e165aa94c2e716cb065c03d42f188ca119c17881ab16c9549e26d89c6a96b14e4a5a552594da1894537552385ba0aeaa90ca99080229ca452d39723e61752065c0cb114a17742a185d6845708ac77654fb8c7653ec363551f8a46270aa8ec52313bd546e58e82dd089954664d18a19159a2a047eb8a92aa2f06ec0e0814eaa2b4ea4a89c7a10f4a467c3708407153142ce00b8019216624aaa88c3bd043e0e0a9d3c3bd274d543e1de837caa1b4c5ca7a52d58a3a4b52a85c329091554265438d931531541e03b85511a55541655d8cd914ed540e6e78ad6aa03138459ecdcf167a348a977c63b25dd53fe54a8a83080e3772a7ec5430bb953ee8798672a9f3387497754f7880e2f644458d9307ba1b447d754f5868223c2a79c3b113b553c650e8747141953be00c801b12550e1e33e8387115153b654f8a670ade47a2a75c5930cb153a60ed861ca9cf4ebc3d14d538ece) (ReplayFast.packedGroup 6 0x5154aa18df9259655748718a79146e2a3453293af020a0e64594555d8f8e16fc3cd83cf00aa05240ec81d30e2a05d4335801f270a327c2ea55438ec61d842eb85dd272e4e14384866aa1c7438ca83d4ed073e28caa7fd1ab0f8e1e543c983930b7e51548718a79146e2a3453293af2a85438e8d590e329df298ca64cd971469438e9d7856f21c6381443f8c15128a1f5c53850e39466260c4e089f91486438c04c40cf8c76033aa2ac63b0de65036971866aa69b4e1433552c3844e2d52067c22d242a2d543b580cea34f0f3c3ca50e38c5a22aa7aac2071ea90bc617890e30ee216e456c802f16ce4c32871c2f115b22a2c017930d15762b4456c87c7155a0d048e442f1a4060bc24cac3c70f310e161a08395234d0bc61788e5505e24c9487182f1070a2a942648ad5156615bc0178e99299226542ef8d2e9d331f2c2df8e98932b2acc3e5802f1482265452c907f14de2f4c3b187652242175cab493a6a0ff0d04206839920fd438e31283850f960bc401790e30f360f349a650e38c4a16fc9a6438585e20e1472ad4cb15910e16178932505e20e1456a8a9515662a943708407099234dc6c985ed0bd625a44b1891311123c8432a875b0e4a0f7430282c709410e1631282f1005e1c8ca77838521c62a6455485bf079e101c1a084c90f324bfc3b08e54a1c718946d850d5880e0cecab74e05868244b21c2c723262d0bc601787c705e20e4c1c283c107960f345eb91ab1c0a2a045588a6d147e2a8c082840d165138168d58db91c0a189464d8a9f14d2541c5294c9b993655e21c2c7c7005e0e143b88f089c0b4c3c5318a4d146a116453d4db9956629bc52c8a410ade1164552438585e20e4c1c28a8315024c3c53c86251b720f1c1e78a6323562934a2a8a7a9b7329e453e8a83146a29ec26484e12122245452688e5078a2e745f58a62870b0bc41c9838515922a5455983410ade36e45988a41078e0f3c8714db9880e21fc4408bd911e2188c6dc940d0f450e161788393070a268c4f08a1915260d0470283c7079e29b452b8dcf21a7220404c4e0587262ac42b78e049d5b16fc702caa3147e13848698b30870b0bc43128385151e101c70283c7079e435454f4e0586822a3c20389d91422266c3e38a3b153e1324ab789bd14d20f1452943858c4a1f1c017856f070a0f1c1e791ab11e221fc8e49468870b0e4c3e3802f070a0d0464dc56f0c4a45f2178c7c7005e1e6c2dc85bf00a60bc45418a81146a29f49878a7b0c4a138464d8a79150626745268105048a363a64dc7c70f3629ec2dc8a7d0b7e28d402984e10c4a041448a90911b1e2394526823b181255dc1494459875e416a178c45905e108de1978295052e07dc9118237092a0ba47024459805e1f1c3cd85b90b7e014c4ce845914b22b2455284c91329116601787c70f3616fc029899d08b2326c51f8aa324da295a6dfc4e12585116601787c70f3616fc029899d0b7236fc1c28ead08b246ac5b9955d0ec64482756cc992ab2294a4cec32f052a0a5c0fb825b060a1d54309849288b318942b7875f115a221c4578105072219ec2d24385868255e2178c02f0f8e1e6c2df82f115922a4c64d8a3f15460e7c2b781050682138422c42f18b8600bc3e3879b0b7216fc1c28a9514822acc5528407073e0d042b78b31099221fc4408ead173a2f6444588f1114217b42cc8d0729fe3eb41ee862b01b60bc21c2c7c70f3616fc2dc8625070a1e543b187652a52175c2ef8609133a0d04abf839f2ac555fe1a0957f2ac72a3c546856f2ac555fe5f4896f0fd61d541848e6e933b28dc4c189c113f2267451d43858c4a1f1c3cd85bf0b721ddc8d5838514ca28ccabeca692af715bcab64385870a53b61ca8399146d0e169d78625070a55e4071836510e221d4a7691c91422276404c8a8eaaf328e48e48a3aaaef081c5ae5575868241ec6e755739a52298aab8c8ab0131469e04c8881234d55be1d580e3200f401c04c556d868223c443f912c933b15bc3128be912d21cb430288db115620142ca834706922672ab5c3951e9954a6ab4837d06fe4cfca9451c98ade18944208b3309924b1c8e48654aad303140ca80f0aacf0f3c3cc4b39866e1d7459c837c9e232a347888a36aacb1894ab1c4c91741541e2068d48a82710ec0d194e2a4c323042834b0785d21ec2017c0c3005e2c1c387c7bd0be6339c38787af0df62f8c786c197033a12cc2ec85550c392c1e061802f160e1ef42f98ce70f5e4da41758cb31bae111c38b8e9b832e06742ec861d0a4615aa659cce70be63c345da8b470a96504c6954ba193421652591c4c91a712c1e01780c30f131ef42f98ce70f5e422c2a2854b2826541a145c7bb21d22c8c928402f8f1200bc537828b0f122a0c0618b072aaa2b22583c78915b22a0c1458ad5143a27944d380c30dc242a44b4891311b62a9490184c91e422acc32a82150ade34dc59f85990bda1e0e06e90ac805f0a2c978828b0f122b645418ad501860d04583802f0d3e3a6c3c18cb314b22acc5d0856f02f64a2452083a3166221fc5ce8bd9167e408c302872509412c1e3c480c3160e480c5594b078f122b241458a8315b21a9455284c915aa1b841a08a1d13ca269c2b78d37208a177c31186290c562c1c54a929d1b261c940d98969100a236c3ec80b10b312c1e6c380c30f120a2c3e58b070ec6)) (q (ReplayFast.packedGroup 6 0x56f6071909aab773e0c2ee55b985ce08e2adbc5810b5a02ac2ea445185d61142853c771214d56d62a784d8ab671d8c3ca55b19ff61e92ad7c9a119ad56b63128c34ab5705ac84c55a9868a1f62968c64905724b42ad1c1730ece354cad185dcab4f0adc96855a59a7a08cc17382a4ab4714748ad544d8c7e18f4a26559f80ee567aad0c66d0ce2153c9b2959f80ea1c62acec63b0696089c0b7559b80ea08bc5ab55998c761bf4a2355978d3e0f1490a55958696456c8ae837d045e03bc03d55938c760ae45ea86ff0dfa283a186c30d08d556460848a2eab1f1a6c7ee556786720e54ab39570ab1b0ce41ca92d6ab1700fc01d803d1b1d50063d794010f6156262928478aae30ce41ca9570a9f3148c8f094f8ab0f149415c808cab0b476c24a55839c3a4caaac0c5bf22e955fe34f906caaf308b47508293852e0a4c17e825a9fbb18ec7ee4d13973a2f6468988f0aaef204c073556f8f9a0c9c379874eaacf19e41c455418d4253faa99c3d10f35541e74c81dd079a16fc350805522e908de1e582372085540654987d7147d510619294409187230c2835479802e006c00c894697e72fcc32a5477879e379aa3ac40106761f5c4e98a30a34f1eec35091a686ab007c0108354a8831a843a754118fea1fe43e8884701ba0d941b483a904314eb60728596a6d3105cab75153a046454a596c33916591cf639e9368a697160c9a543d386a60f4a941c7732505481e21d920680d30d4403452698c8e4eb2874c57124d11f9e19f87e699571f048748dd924a1259e3e2896719562ed296bc38b0216042496b51d7a25e475a4bcd12f12f108de3e6823697cf05cc5f35135814244d24dcc3951371502e3ad94768e9301d43a453838b024e0a72dc64b1cb525d68978974a36b46d474c53699ea64da218dc0a106354d2e277944087a71da41e943ef86960fba2dac3510b6949c62f89270837b06f49a550b5803642d2941cf77250548de15c9236a4ff068c93f51b18d8246c290dc0792435484e1229212a40f01d49034069857201a2837c34b20dd001e1ab8006a167006c85953e180f251d29c5c77127154eb63b393aca6730d4499c52a980424aa28e7c7cd239d453e19d914e8fcf15d43f3494f8652253a9cdc70d27354d6619d93e0a6ab4d546c35301869a4c027d9c3b11f6541763e2905c9cc7192473152ef88be541a8fac35726b114c604b91f48a1b14c428651ef87d6502a0dbc1b7282145261a591eea28f06dc8a35115894e44527a9c2eb229132ce04f80a108d91e2637d8f5285171bcc977402f805e0a2c6598f490f7a17cc3c48ce70f5e3a6e6eb8e9b1609503631d93718df65032901d2f511e13c363b3858716a932ce01787bd005e111e2f9878919ce1ebc1758cb31bae3c34223428b805e1eec14585f301350a2e0178c9305161eec2f98ce70f5e375c616819d032e18742b384b2a2b30cac3a74d0f899229ea178cacb154e352452d402fa40600ba067cea1045a0a5c149832304b500be178802f019e343c1e087cb1d322f4c3b087630eca45648ed85f10baa4e148e0c5450cd545661bd837d045e55a49e64d139a262ce2750c22722b1343e06782f1005e170c8d58e991a1e2a2c4db8a2d157629dc5248399020a34a4596887f0812102c5ce8cd927d214e447d4d0f9a1e3a848bdd49115653a8668793251ed200bc74c91ab081a3a842068b2d0e462902750cb2d1489343e0178e990f9646aca2a8d0f14fa29a451d840d01c60e641b288711612222488f931d17be054caa14d0f805e3a648d58d0f15064c3c5318a85146a25141cc917a9a1f00bc74c91ab1a1e29bc520840d1659343e0178e990ade46ac6878a711466251408288e51d421692687c40d0ade00bc74c87cb165a290c31689450ebe2474448931d02a628e4aa184e117be348c5184b2d81c60e6459640cf85e200bc0678ad9157615bc687930d153a2aec56c87c721c62ab40298a492aba36c68488a609a1f033c77087c7019e29dc55d8ad905e200bca2a8a9d072a2a2c200856f15be343c3168a492a820e162df94fe819f0bc41c291c1264a0bc41c291c11e3e00bc178838523824bc431d80cf1b622b5452c8341223253dc44f4db18c764dc43ad8db0a6e31c8ca7b887f2a65033e1e280cea38300bc3e3945521c6014caae937100a655748e0926d952a2a3c51b8a8d24da293a8e0c0532aba3904a808881223e47041a09478aabb08b41e29159052e0a4c192825aa38339048e0950111023812a80c407114225a42328d9306124ebe368874ea383290c51c8a310c5a5402871c5bf078e1e6a7aac0e311b621d45f58f5506d50e1687182f1235655741c2898f140a2a0c4e6930f14f2559c53143859e3e00bc1c291c129210e169d7863b2356269c4f28a1d14de43540f9839514820e1404c85bf079e03e443a8d5b06ca081c06a866d0296076484c51c1a38215bc8d58723135e27b45129567872a026444088ab0cf2448aab1c5bf2acd557687192f0a92f1874a4b85d8a1c7438c1784d0f86761f5c4388875115218b468750e3805e1f1c8d5956321c62a0c4d389e5143a2a5453793af2ade15bc1ca8099070a2904455887501f216fc31183650f2603543b1955d2a85558e8d58a7d133628444ec8a8f14d24ebcab78395013228ec44085bf223e53fe1e7879aa1c746aca7f87610ec6) (q (ReplayFast.packedGroup 6 0x8ac8e081bb02e21f1c350838507e2451414286f91c3a4e5c45287490c36521c2b687630aba0ffc3ca839319350a1611591c10f8e1a84142876322b22292142d44d04561f1c3508795246e0cac142827d272e229459b944326fa1d9c3b59587040948de3e3874e9937326c91b50118c4a55c264dcc9b133628444ec8a8f14d2573451d4c9b99360ce45198a6714de29b408284e11d5b13248084c9b9936269c4f28a1d152a29bc9b48a4099371f1c64d8eaca46f2aec53b8b2d149147060b887c70d420e148a294cd2b1204640e181cf20e61e4c306861328ca4d0c2a2874c9c131bcc31d8f5887e308ac34d87c723820fc404b856708b6533470494cf096617c42fa93970e2a48dc3a783d105b20b8ca2c87949c13159c34d87c7070a12cc2fa93970e2a4562259c61d2932077c2eb819d1c110fc611591c1292e451425994cf07e254e49c585f10bea4e5c6b49236a7171f1c59b90c12716089c1179542aaaf2cdc15982a92a874f2c04750c1a2b610c42b490c0aa73465c942947923324494a0c8f9487e3533c34d91450f8e0f4403695330f2a1d843b187652a8605ac38a8b570cd60fc44df938507ea17543049292a99f015434d91450f8e16fc87187930ec21d8c3b2954302d64b2c6fc871516ae052433583f1137e4e141fa85d508b60bfc30887548967525c34d87c7070a014cae1806d064a30bca6785f502d612caa67c715288101b68cb916b250a01b489254978f8e563c3799385297a327c26885690c2e16fca4b51c18d361f1c0b895430f26533c8e085f50c121c543a654cfab1e5134ac49385193e4ca2255c4ab09a108ae115802ea2eb3a641e681dd0b7e45d434f8054a97f0f340ee9580a663066c24a50b58f960f34aab50378c760ac484c86cc9b6316fc83186a50f25368e81b866b0a8a01ea115c22b25e12c9630284a0845708aca008b251b4617c49cb923d29aa4cc422a8453216a54743248db0a6634e5ca6a8df31b61368ea008b2504562cdc6c390c31b46115422990b52363148c5a94da3966e361c86183511dc21984a678df30a961b441ff8427090e16fc6a99081122621d46d1914d867245326a9ca410e462912592c22b0f9618ecacc8b251b0e13446a985230ad6187430b91b103b61e1c81b807aa3632c946a985232b321f2c5ef80552ab657bc2b6876b0cc21154229928528f246647ca8dbf2249354e31d86c52b561762592c63b2bcd08aea00822b164a354c97887650ec61d8499885f1272e0ac4a5f845b23be57b48d889dea97f1d943b094bf22a23d4c2e886cca6632cdc71d82d11b6200640348bd49aa75004592822b0ec21d8c3b28d5325e148de11793649aa7354c22d93310dfe4e7a6a9d599299a52fca638d532186112c0b5909907e240026a9c5251b0e4e5c7a993d4964b08aca008b2525e2354c3b3876b0b0e162486182b91cda116c36792370ba64baa6a9cee11f9e36c41a98173166e1db42ef8d532b460ffcac980d501a603e4a9c55f38dc232f2a9cc7a512d2244c4408da319e23c7a6d8d0c30c8e1494a9c8d86964b4bc431d95e70c7657bc592816b0ba642643624b25abde1dacacc8d8709a218ec11594010bb2148c2b58b25259a116c15b933126924bac10290990442067430c85bf1b6157c60d78466964b18ec22594c720e20ff43608b24abdf18ec2eb82d118b20fcc37f86c6845705c411587610ec61d942eb939725e257b68ef82b11ea60fea81bc67105d219aa115c22b25e117360b895ef288508ae115809501265004a269589206e57b42e685f10bea4e5c7e782b121860a945f3915b01ed57b6a268171166e4ca42eb937d2b0e1dacaf4d23707f540dea009589289a08ac7708095012616fc81b85df0b9a4e5c7e782b121860a945f380eb07fe0354ac950378376025499490370c31564eac98a8f151a2a6469b8a92ab271e944b489131b46507e19c83952b6108ae9789401283e024c0b89599289a134411582591b6202342c4835318b136c6936863b06a20ae47e795930d8e0fec102856d0da20ffc1038db10f4625a443a8d5b1ed136c655d8ad9155a36c45245589a89a05c4a66844b011908aea26863b0d3e2d541158221272e2cdc046544d81260254ac451c182e2510c2eb9343270a1d9c8e0541f812a16fc0e995e92bd60154a0f951703820f1c0a4927f01ea2cdc2f88d68a83f16fc04a81d3241e05c4a6681c3289a57b43b59071272e507caf7c6190a7e4d0aaf6c5bf2bd601542eb85dd0eda462c2fa9385069603d4759878d02a157ae1e78e42abd3025431d95990ad61864af3c5f5272e42648ef54018f7a17cc6739401232210dc91c854b168e187430b94430b7e077aaf2d1fd28f23e5489291992ab23e1aaf1c9ab13d2288458c55e19346278450c8b18abbf011c02185b6abbb29dc19c8a77222229226f4c3cb0f9237a2aedcad91ebe2b42aecc6a12b894e2e1a5942902d64baa8c5c63f23154bae97583fa896312d4258938aabaf1d7422c55d595a22ab426492faaba71b5c538538b8b024e2c2ee4f119e222a4a7e7c3511f9d57463d08cc127a61b5c53655cf81c604caaddc5810b5a16c405595baab9b0ce49b455cb8e4e4f4c9835535aa6a2a1aae4ca931b9e295aae3c3c71fd557161e78feaab871a7c1e29578a35317748d485d6ab830e541ce8a4a99e30e5467855bf8096) (ReplayFast.packedGroup 6 0xa942b4873f22b6283c16193df040e4c1c97a92f31f022d7448789171666238c5d78b7712d64efc9b3856f0c0a287c8248bef29e22cfc58c42a58456451414280f507e201b43e384b306060bfc5a58c9b25264254181834b1a8a0a94975942905d24e5c30b861d0b7e52626a2d15b07ce3d4c2a285d89937569c96881f10c8e456c152808e9697380c3a7915b141e0a9403a92168967255c8ad85690965255e1a58bf907ea05ac0b98d3d2851247e15b81f1123e51c4a7281731695247e37b8e1d09b205ac95f8b4a81eb0a14036822b228a0fc43e380f512ae0c0caea8c9b26821cfc48f8f8125e624d48ac936711421b5cae092e1135627a404c8a70923f157404b84f901264f744e386c72692023c31187610ed205cc59b82a50bbe18241ff879707264b348f591cd0992035406980f9123e2a5454791c114c9247e3d28d4512d229bc534891f28164b1a64dd2930da241cc8df495781ea0a1404b84f900da08ac8a283f1299a12cc3a5856926822d2caea8f8125e624d4aa38969121e4d9c9df89570bbe57424abcb6125ea025caab830704ae00846fb852907fe17542b688a91a0e502c56949359226551c97944b381261f1c259939705520c843a983071ea6326a07ac285012e13e40368055045645141f887c72baa24d42b484d901ea0bfc182874f0da2255c8dfd1591f01255e70e86f912ae17d42c482d0a2b34bd48f584c926124d9c4b48aff26c5255e0498097138e1be404782390c924ce207ac9350ad2024c8a287c7299a04744ab85f50c22182407a81492a65255eaab895702d601ec190874f060e114464dcdf704ad2d2e73689c7011d24d604987c70eaa0bfc190939709650a1611583f100da326c14289350ad2159c39f8b4b08b6005c00d80192332531c96e4b4ba2b60d2c0b891bf07f617d49cb8d3d056235a4a14493586961f1c8ac8b4b08b6533449a84b30ea617c42fa9397242f0ba49b24b4b86961f1c04a8b4b0376437c30f85f10bea4e5c2df87911ad24d941119462969705c41a5893517f241c41fe875308624e5c5a59442a2b34b440f8907322b6531c3a994bd08b60cc4a6a808c9937326c115914507e201b414287c72baa116c0b881bb24d2437c30f91590bbe4e5c2df82e505c60b6493683fb1c821da43638f8125e6420c90b8db8a4d301b41f8822b228a0a14aea8c9b08b606ec0e08171012a01543e385690e7e46fc2ef85f5272e18249348d691f024bcc07a84c902924c246dc89692b9549a6aea82b10d8e188c3b0876924d21e5c1fd80d507260ffc8e6d2cd23d613248e68a8f149e29942b789b0a39b1e94a0f8969239a29a28f5cab11526268c4f08a1923d629b2966ca9f13aa28344cb8a8d14ce47ae2b79570a37f05c459b94432686175cac391caa2b31f1c86f861f0ea6177c2df86d120e63e049798cbd1b71326e115914507e201b4a6682850f8e575464d915906620b943a582e3126a0b6419b8351189a0fe47c084b30bbe46fc97984c90dae4c244b493d2993701b40b88c9b06620b8c16c83f8a2b345642ae85671f0e4a14a3c91991f42189426491c186724b1a8acd5d5299a1f1c3a986d120e63e0484a845122b20fd41fc833706a246fc259c4b30b7e185a8dfd2f50ba246fc8f584db25e6551c264890f208a2d84aa6856f1a462aca8dfc01b25ba46628acce131696008400c915189ee47aa839c7491c39326e03683f104564514a6682850f8e05c4ac48f8119360f4408c81c3039e41cc3cb86130c1a51943a985452685326e8a2958902e257543e385bf03a649040e185f1272e454407c90710f2e0cdc1c9838b25e621fc6049546850b01b41f8822b228a1f1c1428c9b08b605c41a5928d0ad2456c1fd91bf05be4e5ca43871a993708ac3e38285069601b41f89145299a24d41a58e030e9e456ca63871b212a0ba4a14428580da08ac3e38c9b2a660f443ca8763050a116c0b885d70c124a326eacabb15a22ab453b8a611baa2922860d1251f2a3e1c94294791f4237562b78458993701b402a822b0f8e16fc3c98763050a116c04a817103a607042eb81490be217d49cb80f51ad2535470e8b4385c61d3a142c765050a24d619882d905c60fd2142d4cd251a380c3a78567050a05c40b5801b0032466470e92dc80db08ac3e386a1070a014c0368093064a24d41e28295052e4b341268229299a023c4a3d397279524d6115806d064a024c3e386a1070a014c1f89145126a4b34a2087551c060a4414a855d05d20e4c9cb807b0e3605ac16894870ada1d8c1ff8c9b0f2524d6115806d064a1f1c35083f1228a24d43c9879507262d0c0b589471c3a11443aa86092aae0fd4183833704764bd49df856f1a8723c461ac87f07112d0e4a38957272e3d4c5a14957aaae4ee42eb49478f8e510249ac3250d421d94a208e03050a05ac03d84511da90a163b191510bad01b611587c70d420e141f8806d0696372c1e287630f360a1422d94cd1baa08a410f9397279624ac4ab8947126a4304312856f18690a160b885d7272e1824195875480db08ac3e386a1070a014c8a2828508b601b42b384b30bea4e5c195874f05be0ba422882911a860fd2142c22b0d421f1c0b891c103760a148ac92370c3a1d343aa82e5272d48de2b48609268545660b886a1228a1f1c2e687930bea4e5c3b2832b0e9e0b7c22883fa850b))))) (q (q (q (ReplayFast.packedGroup 6 0x316c03d499d847626746fb4afda72e116ca4145cd93c60f4c1a88021003a00bc1158479012e0254a00876f0d0a134c11d824f03ee07f422d83fd1bee173c57e85cd01ea19b257ec71309aa267462d915a933b0ffc976943b0f4625a4440899c93c745d41e94947a62e247e5668a4514ba1164554489989e246e21e9c02f045627ac23c94010ede22643488713027e2bf41e9876c913300bc11589eb0ede134c2ee8173012213b474946619226196c1ae88aa896724d4a804479a362148ca8f89eb25b108ae017876f04561a543e3866108f200740108351195a00640b891a90b021e543c985bf246e12cc279868903fa0fec1fe846f03760f4430e85f122b511e6017876f04561a5433090b51ad237ac4a38dc1113211e4256891e91331f1c34a876f064222643aa491f805e1dbc11586950d05226630487928cc31a543b79033063e4e7c4a3858109e50c7e15886f90d8d08ae017831f004222642c0822b09e619845a28d148cc30d44010801d08aa1982115c8990b020c7c1a88021005e13cc1158b451a2a05c41fd81fd1ed908ae44c8581063e008401789e309e6247ca00869125da1a641a8801d07fe326c68a86611eda08eca1d87a312d222044ce915b289217c4115499d933a3d9a64dc8990b020c7c010802f09e62d160fb8f6c93c72264017876f0b0246fc18f499d99361c848918a98913345d418f43f383ea267218fc02f0ede430ca00891f005e47ac34887130d321dbc6dc8d69046a278c1f98947063e10a48ca817111310fcea00802f0ede247c6b489e323d61a643488db9046a1c4c9768b45242e50ec44c817107e646548e685df272e1e84176896f06121fac8d78a73153229741ce8f74a35f1e844b489131e32517426491aea39b4f2c2ea82ed095a517a44cc76f1ad2278c34c86911b7208d4a0087130bba175c256939711320aa49ef83f8968b50040178db9123e1a44976869907fe485c5a285df28761e944b489132399485e5a6802ea3d7247ca00802f0ede42d43418d69008e370425284ad272e11e42ee91eb005e1dbc34251ef99ba299a8f5c2a9012636e43b782fd04a23acc389823505da47bc3b651cd9e32517426491c1955246be3908aa6923f00bc3b7891f003a00846a2858109e64fd4017891f235e351434882b906a205c4af451af805e247c8d7876f0b0246fe0108f28a35f45d448fc02f0ede430c017891f0d2250043b782d1273e15ac8d791bf166e535400b8f531f6146fe8df89e2a35f4e7c03a802f1b72024ca269589011a2f9c0dd835301ee4d5c2df861e923f5004017876f216a0b449cf91af2106533448f8deb0dfe46fe29289dea35f00bc3b790b5289a46bc0464d6982e635a459b4e3d80ee38f28bac35125f200ba8acc2ad07f5454604b90d7812a116a6b4d4fd1ad1430e2c3858913c542d62c385891bd5420e60f8684a0e74bac5f34f2989e61a0a6f5c045008e1a226e0c5d50d0612b40234afd89da2bf26dcc34b169935ee3428df7247a154c2ab86829a8b0d4497c4caf80360064aef4c9b94e22a5c56d8a5b16970c544dc499d9e422a9a49ac33914d9247ea6695891f62006c00c804727e91c6e3ac8cba8cc31dbc7b693f503fa4b92259c6990ede13cc4af84b28b9b1a4431c876f2b42089c4f144d38ab21a0a259c4f3008a1a22258ca5b072e0fc2255c7c70d420e12168c0790be20b42017c06d005e12ac3b885810b7216c48dc87c70f261e5cadb80ab0d361a849cb85dd272656ec09c861f0ace1cfc3a58ce509a61db2255d2f100da00bc2c091b9015617740b987710b7256dc9cb93931f9e430c25886ce88a355a41fd422b8376173208ccd7b225903d6acf845080db00bc115806d02320d2c722842707820df425584b300a655a41fd8d3d0d4203d2259ce99216a1a8402a44ab8f8e0f042558455084e39148b99175044e08bc3b19569272e0fbc2ed93852b1d12ae2138b03091e0774ab4411980da08ac3e3811908aa114c2598237236a43042b3866120e612aa330d363133a2ad46578a4289671f1c34d917500a603d425984f98ace1d54196847b272e1872259d125250a51e48cc8fa11f2a0a1608280e30732012c19c824521350466115806d02320a1411b80970126541c8a28dd509f20c9c3e38935123e1c6c33084b2933b4bcc3938db88cc31b441ff866121011c6e193932b0ad248f468c81db0c2201ecaab871a926b0c9c3e38e030eaa48f468c86130c221e4caab94588e37512c9f04661926a3e0227bcab115462b249fe8a5687e3420c56542a59bfe1c520f8c7c7065a4e5c30e85d5091256ca08cc22b00da1f1c1428237054a07c48da94cd023237ac86084ab0e820fc491e84b3891a0e4c9798db90e4e420a1f8c0790be20fc2255c5670f8e4e949cb93cb0c3a13dc0ed8f2900f507c611b805503e248f433090b50ed21daca7c958921810a961428237228a1f1c74c94cd054a04646f590c10ace1d543a6832d272e1c6c1f8d3cb0a2a4542152d5892182159c839874c846f1f1c3508237070a014a142c7c70d363a6402980f5050a15a491e83f10e9e0a9419689bf04620d441fa43f18ad248f438487150e8a4e5c0ed816b21ae069a152c69b1b8212ac33642858eaa1d341968715272e53a207ac7c707962674821406d84561f1c1f8806d01ea0a14177914509660bfc1818b4b1936) (ReplayFast.packedGroup 6 0x58466d28aaeac1f3abc2cc960d955a1324568560b8ad21d328a9c6390d2a454c113802116a95816b038968a2a71f1c31c96050ede1a548a984af0f2a129464a836f169958262f18a9cab6756cc55d48ed946a29f4526930f11d9581e44088e71b9a28d453e930f1229581631c86950ede37ac1a795972bfe1f1c8a992752c060954342560384561d52b00c76f22a557fe34a95fd8ede2eeaafdc5b90b6157e68c98132abef1a845cc540794ce453c53d4ce38672338a781d14f280e27ba671c4011e06338aafaca9919e229ca8acc35122b119be371866eabdf1ecc3818dd8abdb084c3709054abd3137c57d55e78ed6160caa7837aabab0e6c19c9140aba31ef421ac7b10f5e10d46ec55cba1ba18cc37755c39fea0cf437795bb8c6a23c2803c417200d56de3b786990f2956ce53e929d151d56ae25695a789a614a2a3dc46508ce0c2ca3d55a58ed21dac25b55a381d600c2ad0c6251a4d567e4a7807aab334d143f6917aab2715c42b78aaeab13476ca85807aab03476c951807aaab7007c08e4b0f8166062c5875557887a1efc3d855478f7a1ec43d795438bf6422a93dc11124f64a6c86555398b62044c657551f961a1662958c6fb281a18ec36286c7095a02ac9c287730d2619cc0fc89bf25361614958458b882e0c542c584649e37105c66080991e3625ba0ffc1ff0eca1da434255079512453c53a55058c764264339822f0d8a150c03d4e278c72389aa7ec23b0d0d53e60d6838aa9cb042ca575453952628dc1a09452a9ab1a44976923715a2541455654cf873e291a64ec6f9193a1d3aa66c761063e4e7aa64c22f0cd9389600d8e2483571a4c836417d835605f480454bd946a453453154978dba1b7c3fc49498036005c00c8948a90f293c1dd8a36a22f1b9c88b5483839611aaa39c31504824024235547191e22fdc1c454658da23882a31c6392561517e43a8d5aa8b31a646995429a76e50a28d0c4ad09e505d600b91a92342005c0ba8528a8a72a3c54b8b310c4e41eaa26c8af0b49512e0b891a8a4f31c243a851538c721a3c3414caf802e32ba15dc5230ec21d8ca8f86cf24f2007415d5039a04640e48a9544983fa0952a21c24504e5510631390faa85b0e6c539540b8c4e4f4e1cd93d2a8031fe43ec810907150a6e3e887d90fea20c414d840902be0f8a9fec2db05794f8611683c306f54f4e19c922a816b00fc01d80b513b14f2e01f803b0fda27628fed285002e006c00c91fd1f0e3e842b7930912914d5e9ab8a84a6d34da454b53b9840e4e9606a8fb8a72719146c4538b899231ea9becaab09922b3a8f2c63923c94da65468cdd15254d5e53d8cdd15014d265028b18a687211410b5341a20a4cf69708785162e100c232533988062c5a4d6c639216d1e2637d89ad0f114c2631391e8a5f30ffc6ad52e59552335456652dd953e337455852d19402419c4fe52cd8756453a963d5c915014afe53086e114b9173e2e78a6ca4333d4c90c52939576292453b83b328a549e604a852323412b9e8fa8ae714e949ce1cd83a7146505d603b8519011a05d28a5c227229549b65718a73081a2a1a934d4c52116486291bcadf0c4e2b4290bc6430c8a023a8f5ca7114e6381c53b4c27955a2aec6138ad0a39b08bc77651bf80a60a428d8c055028d46be85a8a769acb539c6b28b62a2eb1de45a0919aa187190c322808ca1832a3486d8a50a16b2a2c9b58a9c9b3707446cd509195ba2b3c36b8ae49ff709447444f0d895a393a749ca9d14c22b445458a77062a084c200833b24bd382e1d48a309b83105ca0f47a9882e1ea419c83951ff52596203896510fd30061c58c01253135ee64d875d212135a6a168a829937138412283a3020a382c6914c5b96aa3acc118807909a12d1653194c914f12bf63908ab51a6e2a9a223c7bd088d283e2568682896300bc258813e93c749e44eb499d9b9a2a1a259c4b314d9255e66e83f314a2084c5334947910233c22e6ccad003113563688ee88963153ca3944798f421e94370933c87a716fcaf5422b85fa1a120f8c3010d09046e017876f03e21d9c32186450c8218e408d86950f8e1e4c2dc85bf045637a45b983d31ad2023c04690c087a7024427c94cc84571f1c3b786950f2616e432086450c861d9c1158d6909e60114343411b805e07c432086390c8a190c3b487670ede0f4c3e58be108f200bc04a8899012205cc59b95a50bea391402a955b01ee046a1e9c02f03e2190432286430ece1dbc1e984799ad211be872802287a700bc0f886450c8608ae04a80970122116ca6641f1805e1dbc11583d30d2a1f1c2b384d30eaa1d3417293970c3a185c2ec85bf03e252621e9c02f045611e404a940107a600844f185810b9a1f2c5f0846f0d2249cc3898055297e13545a284b11c8a07e41118a0e896316d439084b11ecd173e5588a07147d16d64a38a7289ab0d442f893970b9e48f48ac446f8f960d44010802f0ede1a143ca81f703fa3c3426a87130b6a11bc23a82ed07f64e5c0b58b4500f516d634281f709a616d49cb8d7a8b9b278c1e98021005e08ac23c8097012a50042e686990d2249cc3898afd133a2d148ad845b12ad2d1628a8c5a933b00bc1158095012e0f4c4f18afd280211e42e686910e260084939869906a2116c4ce8b452b7208141f685d90ab23db25a2c35107ea0fdc156816b0ba6)) (q (ReplayFast.packedGroup 6 0x1eec60e85df228655d44854c1d8ae2006c00c80172aca0d04b0342438ae2465c1ce86250992006c00c80171206226c01b85e3196e1654ab286eb11ae237446d834516c22ccc42c89691a46287c30184df04852ef63e38c1d1af63a0c5de8fa11b961dc4b164bbd983a35ec741801b0032005c5b9892b09923dbc8cc833923922ef27b7c5710032006c00b80471dee1dbc3448dcb0c463e843ca8339079e22a489288d7205935ee00c801b002e011c77b8687005d307600d8019002e2dcc49589e3232e011c7ca839d183a2424017811b06ee1dbc341890b1f4246ac3119548983b006400d80170ae22dcc7ca8d7b129a45144858c1d1f420ddc87195e4983b0d044f19197073a006c00c801716e624ac22c8401224a3dbc2df8c1d233135ee00c801b002e15c45b9892b1f2a278c8cb839d0992178c2ca88dd11c22ccc43d8d7b1f42084c20b913a9af72374460801b0032005c5b9892b1f2a13244f190e3224a3bac2ae928c96e7006400d801713c6465c02380412c021a6c8cc8b731f4255747ca90b12b1e252431687c721c644946bd8bbd977a4a12858c01b0d3613442a3854f0f8e1d325b9c0190036005c0239601005e3a0c5b985df0bc625343dd8e718e0a1eba5b9c0190036005c0239601005e3a0c2b891990d36278c8cb8b73129a1eec3828e7106721d7c5d0887b097219d410392f90f6139c6382801b0c4618b43358949193e026a5b9c0190036005c0239601005e3a0c2b891990d36278c8cb841716e6188c3168b551292081cac78d5b097242c25b9c9e3232e006c00c80171206226c01b957093c73bdc00d8019002e01045df87c91ce23e841e0837716e61a6c98c92851aa257948a489e296e73bdc00d8019002e01045df8e711f420ddcb138b72a63300bcb0f4bbf8d422efa738ce7102363a0c98c962d8c024a1298cd4790032006c00b8e7102363a0c2b88f9506ae01047bb962d1256116489283cd0b7a4c62b16c69b17ad58ae39389489ce339c4b14c76f2c4f1dc4017961f250939c600c801b002e242c7ca839706720d5c3e480472c4e580434a903312561e5410983cd224a39c46a591fd10e1589e00c801b1f2a0e5c19c8357233200bc1228e83071215c443f8e810c4618947c3869b18b558962b888a89ce3006400d8017008e3ddc77b86950b7239c2b11c3950672401ab10c21321012d2e20b8b4a9ce339c43b98688ac3b01d415892049c6b1f0c71a56198036005c00c839b250a1ddc3ba80471dee1a1c3bd895312a22c24a72961912163e1c34780230e422524b0d89490036005c00c890b2c3a587e3008e82ac3b1d8c9cf561b8ec2477e37f91deac330ce47078017003600640238ef70d0e19dc481889b006e34a42d08dcd02122be404288f110a207bc7ae824b1f0e1a3c0035607a28a242ab02c5790c6623c2ae1c1a50bfd51be2a3854d0c39513e1c483411515010e08981110b9a010a9b6c3ff1d0d35463b88d508e371c6c6975209a41239ba9b2c75d07660d92874c7650ec20ef490a50d1887a1c148684fd98ee23a640ee91b5297e02549b641df8c2e187c0cf81de8afb0ce458488a9295e0e242bf857d1fb1129e7a981a50c8e19cc2a684a728de01ea498cbd9173a15c474387a10b2a0b5c0c5853b0fea1f7c0338819116224c4874944f01ce0d6c9b295cb11e1513e00580b321fe1332874cb9d0ae2165429d88ef099212ec377936501ce02cc05888f10d6a43a29b2cb9d0b2a14ec7b995c30fa14ce600580b10a1e43a257ac7a115ea3b8a840d0552101489e74a84ef0c721a447a881f704f2316a912c1fd0696116c6fb83fd086205da7d1cbd91f45485e14e83dca353101499c50c39e1a3fc42698f289fe31914861921701224892756d227157537ae3b385870b1236266c48dea99ff09941c74c338c861294341497d861611aa476c0b71cf50dde655876f0d2a1f1c699897d0042190c34184ad06ee1a1412a81f10d9d0dde8a986950ede1f1c4be864300421e541c98d331776438c5b98377023630cc47693c298671a543b787c716e634cc4be80210c861a0c26d83770236438c5dd91531fe21e541c988ed8d06136c342823b04aa581c476822b12d233fc619874e86ef1dbc34a8bbb0f8e454c1bb8d3312fa0084321868309b6007c3ca839321c62dccac98ff10d0a08ec12a822b2c06380c3a7855d0da242549b28ead2c0a1e8a7f8caad1492298455d960d009624547f8850286ef25f43b786950f8e34cc010879522a60dbc1bb823329d6513a756ccff150229ec53e930f276a3ab267fc4072c2d25f63b7869522a61f1c6998b73177646a467f86830d0e191412a897d05fa513e174874ea35313cc93a8097251933fe34a876f0f8e34ccb0d86830ed233fc343825505fa0c141808e03289d33fe655876f0d2a1f1cb0d86830ed2188c819879507262eec871915316e646a41ff838101aa33fcb0b8407157615bcb0e5617951e15bca294cff950229ec5458a85261e1b5c67f51a9a2a61a543b7903323522a0453d8a8b150a585c36b84c92a9546a68a9876f0d2a2eec3e38d332066438c3ca83932c32054c34187670c4658743438255012e46a4ac9561d86821d7c44394fd2c295866a7e9618ac371a543b786450d055866b0a887f17b2222c6ee961795022a2c6838a84ac2b37349da838eac272af456386d71581) (q (ReplayFast.packedGroup 6 0x5c0238903113600dc018916b0ef22ffc485845f076e02640ba8fa125064a143008909125625247bf93f508b61d8c168492b84863e4c018916b0ef2005c77b8019003625348cc890b25064a1430280470d0e008c7ca83b7295625743f5830f12a63024481889b006e1c849358e250fea1a3c49594790c4e3492485cb211292242c1218f93006245ac3bc8953181225348cc80231f2a006400d8017008e3bdc39086871c4a1a3c9b7892a9c7317ac36e87a0995f445c58b4b21929a4664320890b0032006c00b80471dee4fd486582431f261de44a88b0900463e541d883391c1e4a14a7289530036006400b8903113600dca578af9021216844788f5d2c31242e0ba8243129a466401180190036005c0238ef70d0e4a0c94286011212242c4a48b211efe4652590c7610ec64e7c18f961b0d55242e1218f93006245ac3bc894d23324a0c94286050032006c00b80471dee1a1c0ba83db12a62f6460480231f2a240c01b872124d63894449868f1256341c67c81f5031e084421041758036005c00c890b04863e4c018916b0ef22544584895317b225348cc80231f2a011c481889b006e4a0c94286010c0a242459093f50ec605d435683a50682383c400903919692c864a69199003600643b3864102e91e261b3836303160b5c7cf4031802e006c00c8789232e00c44a691990046090c0238ef70d0e2c844a487211c4a1a3ca3c8caf12552c863c48f35232d1e264a691990032006c00b80471dee117c71c86411d063e1c37d90cb27ea1b1c22d92850eca18044848789164249748794e83a8f213241218f9300463e543258e39129a466432080171dee006400d83b708be011c34390cb27ea116c35592850eca1bd43008bb90d8e1b1448485df0a3a4eac92e95229c73005c77b8019003625348cc82430046011c4a487210d0e3894347892b28f24a0c942860112125274657c4c923012dce0259484929b090c7c980231f2a25348cb83b70f02254458489591242006400d80171206226c01b824522ee0e3c1c4875b068a19f40da872d15f22dcc3ea494dac56006400d8017195e3cd44a64db3874a4052657ccaf0032006c00b82431f26008c7ca877912a22c244ac892112a62e74481889b006e1cb41d2824527920e3c4bf875b068a0d0c8818387036a126484687e10b2a24142f18606995f090c01186770032006c00b8047120600dc7bb8727195e1c8c39689491c4a20143028603250a24243e685af018616eca2a95e4995f006c00c8017120600dc39387230e5a252471288050c0a180c94289090b0253346574d7b82020e3a5b9c4df28f125fe3ae93c88d131bec31d8fda88df1a4c31c868880e711bc21a40418a7a1fd416a8c5e804735ec4a4897f22d62dcc5ff82431f2601048cb80190036005c0238903113600dc77b8a131f4201cc01190e50e461d843b1919921964a1422d86011b662424168c2d1298d01ce020845b00e5284e1d6809880e7090c7c98041232e25fc8b58a1323321cb45b9895112ba1fac584895311162f6400d8019002e240c44d8037074238e44858341080e01cc7e1846707be202c741817c9c73090c7c98041232e2dcc5ff801b0032005c481889b006e25fc8b583a101323e84a558a1323321cb46bd8949125a3dbc71c860112124e7ca63876700ee4b4a741c8e316122cc4082875d068a0d0c84685a49c7325fc8b58b7312a62f645ce80190036005c481889b006e4a14aef94790b0238e47414f6f8082465c5b9897f22d6090c7c983a1295646643968d7b1292254c5ec8b9d0032006c00b8903113600dc3b18775273e167c74194791c73180c6ca8e8705ae40f26bdc7210e4e3894509919892ff2dcc4ae87eb12a22c244ac892104863e4c02091970036006400b8903113600dc1d08d7b23321c9c4a487231c4a1bd46558fa10672448ca5786790cf625fc741857d0c023f0c1c3857f1cf525fe3e085f301861ee43a783ff12fd35ee0208b7312ba1fac4a889591182254c5ce801b0032005c509802328f235ec39089489af7090c7c9801b0032005c22d919707422c240238903113600dc77b864127ea432c3b292850c0224243928b2124ba18144858af91a52168c82b934096431c04a234a138032006c00b80471dee1a5c34340418032006c00b947904863e4c020919914263894197825d1206226c3bc895318122e7460a8b2101861a74741892b0ae2189466a84c911e22d74aea82d50b2a4fdc1a185e127f12ef657b85df1dc9010602092832509284e02092850036006400b872323321dcc87240418b3e006400d8017008e3bdca3c80410c0224245b9895312a22ef48b5860514261a4c3434a13982a2f645ce8c0914261a5c1978b209427090c7c990b30f46006c00c80171256008c6c5818f0ade2cfc5094c918d2e4292509c01b0032005c4958903113600dc01190b30e4a1e8c5098f20983b0b4c7904bbd8036006400b80310f8a3cd471c8c9123f92dce12187791f250106b0f919904863e4c00d8019002e010477b80c30ef2254458487231c4a0cbc14a83bd07923e8450391249643006c00c801700823bdc14a829107260ef41e482071f42449419c8d4a88df2c84af74243802e006400d82432c5211ba4f1c33b249d090ea3c80190036005c5de8695005e3a0c2b88b731256466431286a11f2a278c8cb8243129a) (ReplayFast.packedGroup 6 0x1f8e3f18d949d6f18e464a866d0a9e455a728c5711d5e165459f80e101b63fba704c95317b23ce43d187a50e5a1bb49254bc38b0e2f0a5f3c2b927110a2e31d828b0de6382418f86c50d8e005c96995870b122cdc0d18be69c2f1f34a74462f8c5e3ada6e3c01704a649241834c838e42290a59acdd90c2e44fc3d7854b0e2d2cae174823281231a4c0484b1b8ed644724e3c641012e385a290d29b09e2005c213845502da2fe21b9c6410a8a47dc341428d8ede09fe3e58bd284ef09dc34c8e9884ef01148ed85451ea60ffc0bc87ab21321b4413b942304fd0a0e89789a284ff1b4413f82830f4617544b4856d11b62ffc2cc877926f90a0e5728ad12c1a45243bc8759166909fe36880d505062b945568ad10ef2254c604827e85071b443d1896912262ffc3bc8acf155609fe790820727e109de21391db0a5e0ffc1ab825d04ee00a413f877912a630245ec888b0f4628b45568ad1158e58345458cd51e4215c49fb875b0c564fe416383dc84ff2b945628571205909de1ff85210ae22b148848ac6808b0ef413b80eb008a02341a69252808b011413b80d502f21eac84c86d109de12bc256828305d20dcc7288b2b0ede1754103959304fe320a141c3bd2266011413b864105061a14146837a8a4309fc8a4428d895a13b4010864102f20ef41a586cf1386397c871828d0646519a141c045095a008412890030696397a13fd02d0ef231ec4a98b9d1d5e371a022c27701d605e43d590992b6a19041de827f163644cc346824f008a1484ad2837a84ff09dc07580d502f21eac84c95b50c820ef43688b1b22661a0c346869904a2093c141804504fe005ca8b89c70b76564c8a4902d0ef231ec87285e31b8f371c55e514995ca583463d51338eca0dea58dc2e9043e09ec38e808d0ec6151425b428788aa0fd213bc1dd077a05e43d595810a8a0e0c90594e30c822c6c143827684f71a0c13d868ca05b2b84567902d1a5e2aaa58dc3bd0916544458d837ca1c747e41818d9b88aa005a641cae5155a2b443bc8b411e412c6e320834b23f21b3a507c60115751eae03b8075087603bc7dd871c82f30ef421e9133190645246cd8701160a1c0c0eb90e301de08941c1951106960d3c046916b0f56069c507848b163606fc0bc85250d9d45ae24a8a0f86460a1c5075149887a0ef419787c3185a2f240cf94809b371f148a4427f84a209fc6cd8016a29344cc21e83bd22921a4c6ed916b069630f42a8958100f60ca424a848d0276074498f8c1f129d45ae8a483bd226610f41bd828721dd320e3b486430c8a568c6415149a26645ac174822d22921c5a8b5c43d077a0e0c0778c3d0aa201ec194829702761252899c43d077a1f14899834f19060dec07682e900f645262a88c3ca27744ec8a48277091945260dd931f210544ee24a827784ee1a12899c7c5077a44cc9058dd9187944ce3e29281187944962c485870119440e1d38a44941f19045078e5e812318e490a408f8d2e0cbc147408d811a02440478016851b1a4c34b8713077a1a041468323226543964a98bd90f423ab2871c07721164d72870c6410dee1d44867c53f0d8925964b28dcca1671bdcb0550b1a47a11542484b9781c6084c1cb83391a962e5c4c450a5879a16f43cd502f8b7e2612816c5e3158940562e0861a9fc7292c73a824517193f6e500860513920a2c53987251002148c4c58d41213240e45318b5313d6148c8f04fa197b22be43f08b1712721bac79c872f0f423e7e29a8aee9f2b19043424f939476294c54f845915613e1e1a08a7c9eff2cd43bd4f77961216846944f6f83ee095277bc0ef089935961a08b09238a19e41238ec3115130ae3ea8f5709321662018c7650d3e390c1e28a65072657ac19b876b0ed2329477b8a9d1ede2a3c0188a791aca3d32018c765194a2a745328a37066e1da41a98351023600c454884a50cd619c436882071b2a30ac6a54f6f8eca390c1e2869f194a2a7477b95eb146e0e4c54c81051ede0d4c1a880311e3e3f8c252827919293dbe53283370ed229e41c5887f1acb2f6460a8d649def3c7c3b287690d321a0a741c03b007a28ba715c6950d3207ca5fac3c917e938963ea815b07bd353621a8be30bfa10dc3d94c9990b2230467e8e2b0a052c8631d86fb0f5e19ac4a4c54d17f524ae39a846c92173cd43de890907fe01cc19c914d10f22ebc4388b0910ee2ccc071835712161dbc4958a7b151a25247028c99194924ae3de892a929b16e4652490b867200bc48584c901c636842ef85990f5e15c43688abf229a2e5c8cd49499612047c4958e05153e32643b8879707a21a64017890a925713246d085df0b321ebc3ac8d4c92172a8455286252c4924263d985fd1c35240e20094752a01226e548902f14a912d63008a6888a31ef404d86f50bf617f46ec85f30f620b8c16e86cb163a1d4c25a85670a4d0b7e44088ab0c4a4b1a168c4c91471090e1be8d3d08a1008e3de802282eb180456140478ee2160c2d840238046046c023402388661ec43d9855100460d2c00e81751c3601ec83780c5243505d603a81a321c1011e21987b10f661544011834b219e0b7c03d9429034607e487040379266374469e40318122023c046824280470d2c21987b10f662dd45f1871103324edc11383ee80372a8c3698aa6802f25348cc80231f2a090c7c980190036)))) (q (q (ReplayFast.packedGroup 6 0x29445258d699e8a28c24f1c60116691eee0d8939d2369142e25981b10d420b8c3dd931885bf2b2416f8aa488a3183421f42f18bf62ed20d8c4b303621a54a2986a105c6451465591a6836332ac0d842df94de296422c8a408363514c82d84b30d2a1a8417194670362451430089e283630b8c25986a10d2a416ca3394530f7606c44d38a6f1592279454a8a59067213248a282130c0650fc16f8d6908022234438930307be2c24314815b24a106c625986a105c606c45498a4f14ca132490041b185c612cc350869520b6519ca2987bb036229b449a8a57072e09148a2872705be2a04565888d080239cc04d83dd0c4617f414c92048363189425994530d4257040d88a4b048a39cc90d41b189661a84ae0862509921a54a2982e3067251a44c389fd0ebe22b44438891228a0e24a1f84010362114417884df0a162032a34c3392b820914a345467957a295455f8a9114d60ce41229474a8a7416c25986950d420b8c3dd875d2b264b04a26945328c615c41229467273a35445488b4328eb0e74a34c4fb0711519e2b884b320b61a5435082e30f7632840118f92a6330f0421e93190f61518e2b88abea8a715c4550544d8ae22af2960c57114a9326e2b88a3c8aef1d743ac85771542295451e8c9b157d49463b8859f22ee33c42dc87970fb60f4440f9488a437451453144fb9106248442c887f181218941228d2304264b0427d8b8893c72ac453e8a69151e294c4f18ab2a34f2a8c5338a7b14a22a344f18aa4a0b712cc34a802e9f272af45508a55147a29fcaac8abe99432af45508a5514d62e5c51e4b438ae229aa59acf9314d113de5318a81149a416c53d44b38f7613dc3c985bf0f7613dc3ca8ca10f6649442598b43185a11041e844f789662d0c61687bb19421ecc220925122861bd417191ab0ede4bd43b8806d277e564c3af88f110f6221c48e8d6928d2472427b44b3870a2d0c37a87bb1942450c59a925123560b8c3d9876f25ea1dc403695930ebe21ec616844107fe05ecac984b31aae4bbc8a68a3681a7034c0464b35966a1eec3c98ca122862d0c37a85b9088e564a59acb43185a1eec65087b30882450c37a87930f2a0e4c8d3925107fe05ec17185b90966486c43844b3a89a46ac3689403096652f4a3188ab115a210444688af16660f7405a9453040e079416388ab111a0f7c3af888711421b44739838b047602dc59a830908c6027c8559044a43746ac58488a92436173aa31cf6b0966189c54b87d71485514e32d8daf1db95136a298a789ed73dac53652ab89b653f2100c6870d06080412a4ca196861c3417186f51941446e0cc911b07ee080c15e521b8c4e54ba5a1c7bb0f5e17ec3dd87af0f6206945a1807aa05b40b455951bf9e162af216fd1ab10ea0b7c6b44b35895646fa171c7bb0d361c1459a87af0f620694171807b0a921d324a4c9490f5d32c6118874d00424b7a59ac7050d361eec3ab8b350e0a1a6c3dd87570ec21e4c30487ae966b32c45fd42fd85fa1d3a078c5af0d561a949558ad10f7a1e5c27885b10ed616140cf80f107a2486c59a52ab947e2a4c1da8acd062a312455e8f190bc64aac2f18a3f076a0c542c58a6d165645961ff91651d0d4aae5498a812752101c8b251c394ba294452b8a5514c2296c26492aa833f483c03b819f2385511e0ee87cd0929434686892071859474652d86d714ad438e2a88f5321c510fe6ec843f23a150a67258a5a83db18c447881ed0cf93d0e7a18a5ca84719b433a863d193e1eda345c3c30d15223e1f2888f0b954fd621e87c50f714fc6aa38f53227d4eae89f89091ea6551a1c2c7bd070923ae47584a6866b1dbca2c80530f960b9631c83c5045a06ac14b82e5066937c62dc8df0a73f39b48b54335845a0cd29c6c4ef28c54b0e010863f25854e263359341899e01ea998c69f1a654c6621e8c2d0e1a1d049988e4c9adb18e46b652f986621d42969c34d258f0d3c046528da71a1e02942c7c11bb21d343dc85692115004637d913f16ea00440d29504a5071ec43d987111bb103b6076808ca50318e47598e9518b613b49af525d878e16fc6e85253894a3a52927c77122d6518274fc63b0de63a7a925c69f00a655e28fec19b23f3123c24a82ff0665129e31d86fb16ea1ebc0d2807b05ce129c80051e18d325712475c7010f5e2d1c344c54d0d11223e475888e86a70d4c0465199a4ea1d528cad44d115926a64d4836721260dac19f8415215546068b58e26a1af1894315824a995f22844b491d9143e32ba83dc601156d3a2e3b78e8a9aaf12d45354c69872e31a2260c7d509822c5a634c3391aae31a45974fcf86960fea739c34120f63732595d18106962cac86b8641169a45ac15c845a96571dc41a58097056e46541c091971f9e1db41198b2b0c8e01e4739811b0a4d465e3b385830b021b1c36785450a4d46561a5956925d5435e8c087710696116c69e82b9070245ac3b68647011a03141fb90d7002e33946dd51818696391421383c1048545ae2c285830119317e20b8c5ea2931a64350878b25e2447689f954312113b7e49987bd1dbd029e1a980a6a2232aa43918aa4a1cb244c46d88ab16ba0d742cd445b87f60fd40df845aa1c70fdca3f819900f540b63008abea0070ce48884e258e4a0f7c0d98e2515f12cde6c38b3701193fbe20b8f1e98a701dc71e8c5307ed) (ReplayFast.packedGroup 6 0x1dc45dd87c70d361e5c27d8987138a292c4fe8a61149e404452b44fb8ada13ec5468a6515260ce42648625042622a44878b8889f709142c086770726160c8b5856d09f65494739936314c6398c7368b5300ee454429344fb8ada0e4c33b83390aa2160c27d8b0789ea480408985ae89f715b41c98677067215448b5915109f639b48d34551848a19dc97a8d4289f719dc2c0858309f616bc27a8557012e187c30b81d90bfe01e42a893b089f709141c980f9027228bc92084fb0bbe2b444d189e114323a4a475c79311d61a924dcc72312af0a9c2de811f0b02160c8b587710b3e255caec906320b647841e78ac914de2afc56a89a7143a27943e58edf152a2c04b118339072a180c7ad896892af0a9c2de858122d61dac3b38771160e26e40d8894d0f7a1e5c1c98d8d14e629745618aa915aa0ce43488acd12ae13245a48a872ba201cc3688e4b15b52d26539821306722a64a9089d3227a21c44468b0907ba2d248914d8d8ee225343de81b10b0241e419c8d8d14a2295452c869103e6295c52695d100e61b44a144d8da0f20ce415385bd0ee21ef43cb8393129a45ac0f085810ada36344c989d114122a345488ec70992084c8308a9700e6242453c83ff1b3244f46a486e50dc6223431481571bb9363683c82a70b7a1dc43de8797072625342c087bd0362446c6a686911b19446e19c81f322360ffc48487b31bb24994a1e511b862a497c10991a300e63c5a83cc2a70b7a1dc43de8797072625348b5876b0ece29945378a4b0d220c544ab872114e201cc4848a6307fe436c7e488a1053222041028fef847637324dcc2a7160e047c2c085850b061d9c3b889b914ca29ac5378a4b14ee0e748178a73062a178c53289c9140232343d086e1238629b2646c96f0fd611ac8628603191926e6153811f0b02167c4dc89c5149e27f452a8a6106720e542f184171d0e56c44b480dd11024f3a4dcc2a722363fbc2c090790b0216142c187670ee226e45468a91153a178c50191c31525280e2648a0293730e5c153811f0b0645ac3b3831513724dec8a38e0b07fe50ec6f991ef8572321a8e1c69116aa553c6c15147840e084c568869116a926e618a83970672167c20b8f751c1626e44508207007a30e443a88811ea2419c1b28fc301ba39ea88dc581205e41e654a8ad9134e28744f292c91d253fbe2c08ac3153226bc4f68a2515c63ef62f18e93867238f61d48f1a9c170ce492f4c87a2a2465a629c3a91602105caf68968960f0a9c57ac7cb1c01280e3708af492bf45ac4af85a71265120651a8a7b149a116454042a78b061dc42dc80f117ae1f2c3cb82a703621a5424084f513e706c43e58bd70b7216042c285af140606e4920861f0ad21d2cae18c86890316042b3861f0c2e12240ed85ff08ef15443a942a781e216e43b887cb0f2e0f2c5eb858508ee259c352895723de38f48b5876b0ece005c1298205054e37649078481220d255e11c95b9160d11de2dc80f10f9638f43b8879707960e4c5eb84770d2215b42c2858122d61dac8f780172402314c97689f312ae470a4f9ca4924a22ab24abcca11b2a382c4b4891326ae3c644ab89f314e138f604a81d5241d11de3528581072616142c1876b0ece045c2d780ab09ea155c23b861f0c2e12040ed91470bbe327c2ff83f70aa246ac33986c5040e4dec9de92a712d221d46a58f689c172b0c5228a731d762a1a6c6c1f31505314e159845307fa487c1fa40f58f8e2ec2078c5b90b0216142c1916b0ed615b43b3877101e23a4c6c683d10f2e1f1c3de86a52562314c2d780ab09ea155c04a809722a209645a980f5040a41e422d40f5937e0ab407a83f7228e05dc88d861881eb38f407a4c53822e3e0c0e092cf07ee112c62989bf01eb03d48004d8d9d2603c42dc85850b061a8470587bd240616bc6c681169c17278c2c08e0a9d2703c42dc85810ee22eec4a687990726382e7058ddfa2d61dac3b392f10572465c8a88dde9c17354c7b480e31f7a3b847f79205283d03c62dc916b0ece1dc4078879907a2093c8f840f18b0a16e48f7916b03c216043b886950d221a6465083d11c161e5c3de93190b5650fc8cb82b923563ef474985e3265e51b44b4896f11b630e443a87eb25a2500c8ec80f1138a28c47288a5081e316046508e0b0bc603c42c583150dc24824531543f8b721dc41e887970f7a15b42c08e0b25da470c078943b28373c547b384172c414c6634c86950b0a47bc8b5876b0ece16bc08b8f830382432c0fe83fd232e506a749ce9315c547be04a91ee964f4a3c2f28b2710454ac6705937b1f7a4a9c902932f12d2236c66b8f689c174ac451b8e0b14654ac695883af0756293a958ca65076a292a83cd07907f94a9e51981f31469494653b8a6108b22b42902c5e3133e277450a8a6b21aa29fa901c4f50aae02540ef4bb18f262ec43cb4fbd946e29947de8a90a40345ac9249196a3df13c408b85ae8f1b29cc8f78a6c8f171ef46ec87b3033a186a008c7bb00221ef44754011a36a1dc4008878d0f164ac48c6916b0b5946d63b8894ca0b71a7c7a2c63f254d278e97794ed14c91eee3b8869f1299142e1a7929b0d0512ce34a87c70b720ddca9942e38c0229520d8d45320b612cc34a86a105c606c428591451e6a46ac97a9203115a21fc5d787bb05be32844f187710b722eb41c992f3165e)) (q (ReplayFast.packedGroup 6 0x69484c817b0da218ec6b782b50d9e43cc7a782030b1202542ec82bb21f21a3474484db26f64cb4a12877926f24f2c4a987ed17b230443d19117036a1c947ed81f3083a4d222c4c021282a26b215ac2b50d9d144e37f93970a261bfc9cb8589292a42620ffc6ff272e4264a5386ff272e07fc289cd87011907fe28981a50c7600bc3b7869103fe1db42e992630d09144e37f93970a261d8c2c0802f0d22430c2ec45138dfe4f320d2d09902d6144c5f381a50bb2148c37d86f302361bf491e87cf0ad61d22289d09902d62f0c1a986ff166e144c0468f53034616248394513966e27ac29185dd033205cc03d851301190d4e1a883529acb1d643d0858d0ca9329e94b92ac960f10f40bc87b091d70bfc93b4551874a25644a889211612484c691810b0eb6425c7078804822316fc08887bd014e00bc56185510ee241ea2a8c111014e2b548318b950aa10446053802f158641ec08895c714e63fac1e68d888b0b015488941118222029c0178ac30c022bd455b4111814e00bc5618ae30bc62a649788ad50c022adc3b88d8914e628944f689af0c0607f42d880f90222329ca308a870b0a1cb4402458597d235944b141fd8b062c1c8b583c703fa1dac2c282af03f20ae41bf8ef706f516163b5876711d6081410f86a483fb025c04a858522d6160c3b5802f2a9e07f491295e7267e455c8e592f09b132a64053802f15862b8c2f1857115aa28944f689af198225a4440956692af091442a887f04da3f0c396831a869f434c8914175873a0ce46c440a782ea236c6c680a7156e047c3e585bf0f7a2b8c1a7925d1f7a29746ed88db12d22a645668dfd143e23843f58a2513da26bc5439513080e17ac30287f5162e200441c830b039611a21a7ca9912d229cc57f84170da23a1c561811b1d462a1c6e48641291d05d60ba8a73078e16fc499805524ba2b3455480a7262e13242cc80d502a205340e9811d003a0d3c4eb417586ae029c55b8957159a05d4751c76f02360f4ca124e658b7e390a4abd50d014e2adc2b78d8d0b2a255c1ab85e3158616fc08d80cb284936360538d8d079e0f1c55b94251bb7046c0ba4d8d8ede31aa6c4c21319a135165d28ee2986f1dbca3b86910c721fa42d5d2811d461a12035c76f00d5029e2de876f014e2e543de80a72b8e1a4457185bd1f7a29742d58d770ede30dc54c839d1a8a178c561811b150e0d042038f4d17b253dc9a34d459f7a297454c839d15c61dbc6dc8acd150e3e8ca894c37981a029e53991e114ba0e5c0534783986e0d8a053c5bd014e0f346e88acd0ede2eb45718a7306722aa42d58f4d1a8a107c9368bd920622e7451289ed135e046c2648ac30bc615c46ca859b11e21bac3c14d4597b240c460a8a2513da26bc1b187a30f4a0d94106853d225206343fa85b39d9223c2053c5b30b7a16ac3b791e10f3250946a28d77014e4a6c2d64d779bb619fc08892da8b6729cc54c8395067216ac2de876f144a27b44d783cf14ba35dc31c8ddb159a044410985b319a219fc6528ae29aef0f3c2de85ab0ede50946bb8e5c99a3026420b8e2892af1ef457145ab8b560f1c4ab45aba3c229748b585810b0a1dac2b687670b7a1dbc6e88acd19a2044c2d5868d1cca07dc0fe89572bce0dfc0d08b1d15b6189c606823b15320e749128e73150d255e33b895699a32aa42de8dd1159a13248f080550ede1e5c0a785af09e2074c5668581158648043de8adb25da2b8caa58d94968b1f1c35242c19f221972065c3cf126500ce01983cf005e16fc4994033805e1dbc0198de9005e032c01986992bf9032e83c811b088e032c5328a6314663dacabe40cb819646ac16092ef168a27044fc8983148628e451f8a3b0132401c31386d7099215bc3304b45882e038c3eb8d971e0621d455a8ef314f90b06a768ff08197032c524427d8d0a09f43aa40cba46e2a2c9e18abb2ada2a72019c0330582111c97690790236032c7b38f19168a320c5224b4581c633442648b4499a32a341d59406968b038c5a28a8f259a29f25a2cbeb11ae2c2450340cba5da2b4491b8a49278629dcb068cd0806700cc2c4802f0ede16e462488990195161e3e58be085831f2c5f0802e8067111ca1d9079088e4bb4389802f0ede1a646c48d8d223600846ed91f1023609441608b4500a6161c7b3913b052e0c248a38f1515fe4bbc0198f74a28f0ca496c513b9ece46ac34c876f040e488c6af8f150f9644ea6afcaff082e4bbc6af4b458236111c1e5827904fa112417693970bb2054cad98b45269e3d9a88dc6990ede350a6c4c02f1bb61a643b78d88a0f341e41e2802f1f7a1dbc34c8d330c16014c6f592b7011a17546c6c5191b1941e61e2802f1f7a1dbc34c8d330236111c2c4834f0c161f2ca9485d6a0231da4285c34d0a153fc6b0b8a789eb73d6c54c4fbd8ede45527adca87156e291498b956c888f046c2234ec780423d126edc6430c8a02326ccc0771bb653126c6cf0d1fe2569a6a1c4ef1c9d2d263de8d4c93730c1412c48eb8ed61d9c47544fb854e2bd427d48eb840a19948e544fb92ae0a9c2de858322d615b43b889b909f65764831905b14e62a644d789ed144a2b343de86252ae22b8a27dc9b912ae19dc15385bd0ee213ec0d887bd0aa323ac97e44fb92ae26e42c084fb14e62b0c54c89af13da28945718fbd14b913ee15385bd0ada) (q (ReplayFast.packedGroup 6 0x1f2c27bca63146a038c2b791ab020a298c1cc8a7b0fce1dbc5f08a4d09ee012c31c8b9b21352ca65fb85bf146a29ec53183ab29de2a2c3de91ab020a2ca41ff8ce7228d2fde2b78a630fce1dbc4c78a05139a3294545916f14f2342c5fb9570a2df1f9c74c87cb0f362de41e584808fcf00bc53f91550ee216e43f38d0f26493d2e7a5909aa28f180453f4d0f8d362d9a685c98f140a27341a78a789783081c68547e7950600bc53f9147150228d44c78a05139a1f9c99181b1234e2a2c53c85e31a1e1e8450f8dfd0dd62c5c3018bc08fcf2a0c2b88625140a273453191ab22de038c454875f0bca235c43890032a3e03f42e287e6a34f30348aa516f94c646acad75147805e29fc2b88a831502451c8b787710b7a29e45418625131e28144e68723150e06c43e38a8b172a55c4531516f805e29fc8aac60114f9451e53f83cd0c0229f43b885bd26461f243cb513b841a3f6c7fa5129922e2ebc69a49ffa96a27fa88dc2f5100143e637282111e41343e2f1857112d2236c687859496832d0472b50ed8bda434e0708ccaa187035406950978efa254c5ec85eb294a2ee283cca1f1c7251f283acf3922dd41ce39290eca0a71b94209821520a5416e1d6877b17b62c02498cb9d12623aba7f8c33f01ba0d9a7edc7590eba3402260cf5d0cae195410684c08cff19fc67247b5a1521ed4a464fc586821f6490b88049d9715c47654fa3abf2165a7c8c39d28e53d261da947a8afb0e6c2be48039df6200a1a7c395069d2c9e0708b26800b0014ae5490388be240a600c3391801382e1ca8e0a961f00a4587458b8752162a671c39519c53d1619c90749e37008482d49f393e646e262fc3ab18bd23ae1a688ea82e7160c6c841679e92111a046c167011905b60b6808c81d303a404640eb81d60232079c1730119031e063808c81a3034404640cd819a0232062c0c5011902b6056808c803f007c0794177803e05da00ec01d02ed045e00e8116823b007408e4f0394c22f345564ef7947a3a1c5244ea3ac122a42720d0992395377e2b885e1098a311a038c6fb15b21bec379930c8063006437d86f30da216240188ead00e2080e101811080e307fc7b480711476357e3008a3c80e3038c3f18ca8806301c434f95c504ba162437d86f30da2192c5eb8df1072600c48b581e11dc2377c7b491ab26163c7c3d18d5f12d225bc43a88810fd623e4741846708ca08644229134806301c434f85b90df61bcc5eb8df1072657143b885890dfa1b4431d8e410ce2081c7518f6900623162751ca772bba399619c8ff880630cdc6af80309c83134425291b89c7729ac0f98a7e833b06740c98be69b1b0444522474981aa3aba038cd8d0df600642c486ff21321bf437986d11dc2076c3e58f6903e61d2455f8a831b2a48f44b491f911b60f340388a408e933b84391811114ba2b0c3a481ff054e0e5c19c8d950b723fda6edc1db0c35363637d86f3003216246c4cd6f1dc23c7cae08f690e460ce44f28a1d134e29649648f1a9adf26bc4f68a2515c604445398a452b9a2a626b0ca5921b62a52664c57115212cde06a80f902992c967208a370746293a4d6c63b044e5674736933b04b123ae11382048ccb2a545478a37149e36fc54645898cca18ec2c486fd22b6006437988eb249e144a3c7c6190f1e1872475c34b0c760ae41138df32676116a2c4c5890df6006437986d10cca23ac1e28e652495199637e91db0782162437f90990de609fc34f86650706066c3e591f891d73b8447592c90bc63b42475c7a112d225bc78f88810fd654d43918a83223229623d5c49511d6123a3a4c77103fd16263b880190de6144e0ff82038e4640b20ffd07b1585073e31d87731bda358496341a58a46271a00cc1ff0df61bcc0d290990da2080c00c8ae315c22a1c0e78a73198642a20e7c3a514ba0e841d38a990f56291200cc1ff003226b40e780190df6069484c817b0e462a0c56c8ab30ef2254c5ec85888407073c0ff80190df61bcc0d2909902f61b44101803d0a261d244f5c72315651d2636886f30df642640bd81a503fe00640e78203007a144c3a489ad8e462b5a3a4c77d12a62f643918a8315b21626392911720462c92289c9af0a25080e0e781ff00321bec37981a5213205ec3688203135e27b4289ca2515c62b8456a8a8719921e8c3d0840f0bd61fd43968ab70577181440041cf8dfe4e5c84c85811ade073c2eb852502d305a404642038e4600640d28a8303fe3f1456b41cf83fe006406186ff272e069484c86fd0de618ec2c08e3b0bae064c10181ce856b08849f742038b7649f20e7c02116aa4b0c7a28207254e4cb48d58e751d22254c60a8d4b2ac1006637d86f303fe1bfc9cb81a50b8642640bd86fd0c76144c10185230d82073c00c82ef04a60ad42cf85810ee6432c2eb856b1ac23fec34284db032618649bd86650b76081419b932d284a39d4748895312b225445ec8c1511822c2488b8fc3254e0aec6948a4d14f6298c0718c028577500c01d80fd057628145268a7b14c6012c6a5850309763be215dc1f31402202a15ac01904a600844d68765040a19942798686839f080c2918513004207fc37f9397034a426437e86fb0de6073c8f987630ed616044d6823b049e15ac30e86190f9e1704112932d23561de473a91ff12a1080e289801d0df61bcc0ff86ff272e) (ReplayFast.packedGroup 6 0x178c728909f868656ea844c21f011d2bb63b985ad0ee61d9c576916a808713bc2788773008541ce8308acb0dda578a830c6df0dae5782613c7cd0ace156c6108515184d3fae3e694ad1842309e03d93971c2d099e13391d1184e0e948484e7f8dae1bb4510907515a5384655a86d71561309e6138e7f1c224bb43e480551e0f3f644a34c2784ce47441cb8e2c98172a9c36b8aa284cf2984133839714ed099e5308e7f1c224bb41d290910f920ddc6a88ad9155a2aec2708ad12c1a3c1c613826104ce302caed4f07923a248c6048b77171209ac2814e7f9cfe29841ce8a9c9cff474473f839d152539fe8e886d7073a2a5a716d5d314d938467088a6107462922708d1d10746383652186d7147d34363e691db091e12340ed8d0b865a01ea67bc341074a474a62fcd95158130f63fa866f042a19723f8c0650a7a14d42608ee30fe12fd626487590d7e33541098215041a3b243f787f50a7a14dc2ce850701c601325f6c41d1c221e8a4afc1af03991f9e34980c28f531de45ed89988f070e6c19c8fc28e370ce41cd841f1c1a2bda33fc69723b919860ee87cd17e9135620b8e8686df194484f42238ac21cea0cfc7bd2239059e2408a870fce088c34c8a4d02ce29e418a839d14f61a4454084c90e422a141b78a8b0f7a24241ff84651142244c0cf86590caa468c3689546833f059c53c87e704461a64526839d09022a1c18a8a7b0d222a042648721150a0dbc54587bd12120ffc23288a111b6067c3ac859486df120454387e7044629ec3488a810992067c38d416784460dbc3f38a7b0d222a042648481150e067c3ac8571197629fc0b38a8a86df1f9c1118a7b0d222a042648481150e067c2ca88dd16664d5c697867e84471f9c3b7822306de19845e9436f89aa28d41b78a7d276a067c53191ab0732422466c46618f96088a1b7cbd70447198426a8a791516120411187831be21f9c31c8a35073e2a1c0cf876f131e28144e68a7b1b063d44913836f045a37b45268a7f0c0630f23c1c481150e067c5408a7b09921c6a111c4d5146a29f49da84810cc22a2c53c839f04462a1a330c4d5146a198453e87bd0f0650344848a8112164fc45314783888e451a330c7e70ede253226ac7e70ede135453183c717d913563f3876f09aa2a2c27bc5bf1949135619c835709022a1c0cf87e70cee263c50289cd09aa2a048cf84f714f24c2c1ca8b0118a61ea43c1896917b2293406e94df041a22044af930f0cc23d74707884d0496342a4afc3cf14f20e5419c87e70ede16f44af8f4c89ef13545408481150e0f340cf8feb14f634dc53e44d59d321f9c31c833906ae067c53c930b072a1e943c18969040e236c33884b909aa16f469a8a7c89ab067c53c87e70ede263c50289cd2bd63a4c5264481890226143f344818b7e06c4545819f0fce28d41bb85b914c629f49878cd911c221ec26a8481046e4c2ca5e44d58fce0ddc531819f146a16e453e8cd911b625a4470887b03622a2c27b8a792616317c3d3820709a913de2dc8a7d0f8e1f9c1bb869509ed30f618a8c3d10aa21645ec88a30f421c94666905f272130f602586390ede33f411d8d829133071c235467f9e6a2a2a111ca790fce1dbc4c78a05139a18143928af9136a32ba0cfc19f0bbe19fc3e58223187a2a2a111ca7b0cfe1f2c3f3819f078201ac54084c90ede51645269433146a012c1bb8c0d261e29f454385e3233e29fc44c8223020a0e8c67b838b0c820cdc5a642239502293451a8b1b224a081c111810507460b0459483ff01aa393244cca8114f62a149ab8627166655444b58de48cff1f9c0cf8d0d0b72177c3b78e2d1cfe2a2c2f18a7f0b0222649ed84ef0cfe4b4c6f64e7f8fce0ddc54387bd227e50f2716c7e7033e16e41bb8a870ede25340b98a8b25a61c842f18a8514fe19046f64d0d8fce067c1bb85df0ede34347de83c50d3251642df87bd00a60cd454592b70bc629fc01991250c82361c9698b4c9a1b29ec53e8a790fce067c1bb8a870ede293418a8e7f0d2218e492e8a3500960ed46868f0718ce09cc103823b16aa38b43384f078fce293492e8a350096216c5bb850309b63a52686c7e70ede067c1bb8a8714f22934348925d146a326441383b50096164c6864ea7995e2be264cc3b5009618e442c8c991d4e319a73fca4d14fa29e43f3819f06ee2a1c4c78a05139a2a0473f87bd151617b42f58f07166643e48394f0792d637f48394e7f95021f9c0cf8a4d14fa1dbc4a38a35020a067c7838a7d261e13243f3876f128e28d402583b517ee0ddc543898f140a2734594818d1cfe23a48308c6710aa302487c90ad0cb1418653e8a05139a137485e4f078bbe17ac2f08a8b14fe44fc2234e7f809621644608c671a423bac2af90bc97ef03fc06d8b298b32464c09749478b7e2e520cfc7e714c6251c34a86910d322a1c54091a3149a067c98784810f1629e4629831515161ef48d59061150a24241ff8e0a8f1716fc3b787cb1cfd067e3f389470d222a0434a8a870d32298c2ef876f0b7213ec3c587cb16522a2c2f18a7f1132185c0cf856b0a7e4e0a594cf07273a29fc2b884808f1716e45268a6314f2314c54587bd0e422a14484943505d61e2c582494794c61f9c3b7898f140a27345948a7d0b72253454585e314fe312407c8bd714f20e544a3809896532fdc2df8b2914f2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e044a9895912a2248458494a90e4e288456582fd083e1e0c73f42fd92b2248404092f50f3a1844a54877718ca372417e80c32c26180c70442fd865e1b4417e918905211846040916e8b533724197857d8da24caa295c5df15ed14a6294877d1b921e7424c8e0d0f9a1ddc04092f518ca1b444a892f322d21b5c06189e914422b4cb0986031c1215f41ff8bc91c5914a624c83a71c1912660ee811f1b921f343bb80810da212640618529065a1d3a294c11f093202043bc895318ca37249cb861d0c3615a42dd807b1c224f2c979817b0c0a39fa24ccc0b0f3a02043bc895317b22e7497a8c652c263a1c2f185711d5e43ec623818b01660d6c26480e71596286440b9496827f13241e685710956015488980d50b3623745998f071cb5049e19c8be5229902063ce80812122049c0b38dc906ee046c7169613067215c42f1813f1c1a0e640718eaf11ae238446d88a910f625a46a58cc10c9e12040a2413f8f3a0204848902f1b91049e6e4879d01024244093902f1c19049e3ce8081212237241bb8e2d081a1a543b78b2d17763842040c13f028a0e8404094ab027e2bac0a24081a396020403e807f20e5020609f814507422bac040895d0fd63332040d1cb1b921cc409f814518ca2c5c468856310721fd447e882d07422bac4a9895912a2257447788c116121fac24c80830102383c17c82f50eba0d041a28343120e119423587d102ba1e7c0e58127020a181c2e58c0b0936141a24cc13f028a2bac4ae87eb12a22c244ac88c1074219dc63291cb1b921cc483981af036a3f0c2358907068a0d0c605803d0fea2c5c42587d111a2092c2b182650a0a1264283413f8a5206a409f879d0cee372439886d10f9a45a43a691d104ce16a436b89e914421dfc4ac895110b22c247b18cb48a5304fc6e486d112ed04fe6e486d10a5214ac09f8c270c2228843ce8dc90d2e4744133877f12b221644a88b091ec619dc39881a923e518463ce8dc90d2e4744133877f12b221644a88b090a563d8c3088953182a2ffc8e58f9b035241cc38d8e2d1fd647fc1a084111de53fae0b88b029f3737242948feb0a55309e61380168a5714a4295801703521e74b0986111b921a5c8e8826718161dfc4ad882912a22c244ac885912a630548e587cd03aa3d8c839871b0bd238b457b83ff030e062c24783bf23853d8e707834123fe1cac7b1452b9b921e7434b826718161dfc4a987cd1b92159c04a879d2c261804708934b23da14ac2a190ad0c2d18466e485290da2184422a80171f361b5c8fc91bf0f9a159c9a591ed0ea614ac23d85430c3947e66e485290c2211547f5c0170da204fc613c567184e15647f54f9b9b921a5c8e8879d04ce14a43bf89510c22115400b8f9b1612256442c86770e6228847b191f29f371e746e486d10c0a180c708961309e2309a7b1cacb1816383c1208f3d05ea1d7419c8273040e194c716804b084e38341df9417070518466e4869723a21e7413385290efe254458486770e6247fc30889e914423d8c6e6824119693d8e0d4845c8c2347fc8e583410ef611744a88bff03522c247798e0f08224182294c79d1b921a5c133867723961cc4177852908a61dec4a88bff161247fc1a08fc320e6015c2088ef323e514a66e483270126025c3ce869704ce1b443bd895116123e6c70887731ec61e0c71687cd2782180c2b4934b2c26476c2948581092247e4309861103b64e0a8ffca850dae2a028fcc34b17f20fd43b682b30c8603ca8f9c9e919693d8e3ce8dc90d2e099c3bd895b1052254c60a832705de302c8e891cb0da21f349e0856920e605ec38d807b1c5a10e46868491077e0714706804b1ec53e6e3ce8dc90d2e099c19382ef181647448e586d10c0a4f042b490731b921f343bd895b1052254c60a817b0e3601ec71684391a1a12441df81c51c1a04147cd51cb8dd61b7456551c3991238328d3cc1f0d0d42b62dd8e0d0bc615c462384c9215945be56486d715a512066e492f30d2a120281ec8db11560d0c7285029a5e616fc8148dc88b5316a43ce86d11b9225dc24090910ad21f348b4874f065a01ec56586dd02f637243ce82670efe254458480550ad207540d487cd207a38348738e2d0672383c83950e7877e476c07790e7091d25de3e68977234d40f61d38e110ade2b2c36e86df1432268c4f090ed0fea181493544818b523a647068dc906ee38b4708879d046e40f4240811b0c02584a81ed1d11596103419d8ffd13e721d477945a99b921f343ce86d10ee627cc27891a7238640f42d4916f0f2642428b7cdc90da21f344f984f1234e302c8e1903d022645ba81ec79d181613bc27887730b3e16c4afd85bb212238341d381a915961b7c50c89a313c21df44a9895117fe2e748568b0928962a041a08ef31c1e104481e51c383aa06a46e487cd15961b7436f8a19134627843ce85a70b02187c30d85690bfe05eca3e49f39b921e744f99091239647cc2d78c0b0b76470c70651f38ee637248e58767194645ac2e6879d13e64244089916f1815472e3ce8dc913e642443b985b727b6302c2dd916ea3870e9c8e1516f9c1a0e9c8b791c38b0242b45db516f9b921b443e689771b921b448d3897122dd469e00b83270e9d468e3e6874ea2df03e41d3877d12a625448568b09289634a454050ad973a2b2c36f8a19134627843ce9613289a) (ReplayFast.packedGroup 6 0xf1c57a8111023e00dc08d85570bc61c842028ac08aaf1b8408d834b0f4225a448988db0aae2a3466484c91e422f042cd45578f421c842028a5b158228844f48315073a3232202c6411b7245ac15c8c871cd900de08d834b078e047c50c89e115264c9c52b8abd073a178c64687a11d0e1b4481483ff1f620dec01b845a83fb033409c95c70b721dc45ca87bd078e2bd408886a52222155c72a811b2b8e1dc4088872309924b2465d92f10c4607f4a3040cd82ce03342dc877102722e543de83c72b8e1a941a0802f15ea044478f91110aae101c2028723159227944d38a1d157e21e4315862912c6222471245578b723b7a202c72315924b242648cba819b16e409c95c7019a1d9c6bb40cd8272571c34c80550b721dc45ca87bd02ce0f1c57a8111080a2a4c5468a4f153a1b8426480cd1226236c44088ed0caa34a43ac8556819b2a744b487a10bbe3a8c78a85811892361c6f68e53019923b6264891311b62204790865504c21d648e2855781f231240a68ea31a7d101634c80550f7a059c088859f080a0e7452b8a51130e27f44e28a61257e23cc94e84c912d206cc392891315f2202c92b8654880b1a640b387bd022216e43b88405264e2b447379209114240a444088ec880b101418a8a6111e625a444088ed1e85101608f859f0aae101c20289f5145a50ec4768881114211ac39281af201123b61a083891a5208ec07c8e370b62053c0e992008aaf1194450889f11022f6444588f313ea28b41a08d2911da377209ccaf50222047c2dc87710b3e13ec09c855718161ef43cb8db1214e0e4c6bb8c5b02ce46ac6328a651496272450083151e9a1c8444591e712120ffc4e583df114222041c588ed9f8623b2632ce2b02cd302e2ab8c0b0d323b8409c855715ea302c34c8f690b7213ec08887711e3e0e5463286e11ca9302e09c8c0b02ce4dec0f98144981716e427d81390aae1a946bb8c0a98b716e4605cd911cb9155e09c84fb0b721dc45eb894d0f3257142ab8c5b1dc2302ca1d4c5b8b7213ec09c8bd70ee225343cc81112b8a155c62d8d8907261c8c6e48a6f18163d926e4cc5b18ca3c7c5278c0b2835319619c8c649b130e4c3b88a6d15262b4449a8c659fee2bfa62dd2ed18163b843708c278e462b22605c17316a3190472e4557872604443b8816723564dec7fb94e70dc250da09cc1390ee216e4af585570c7205cc27d8c5b16aa07ec3b645578ee225345eb855682731dc42dc95eb02721ef43e586910aaf00bc6c441398ee216e427d85b10ee216e43cb84fb0272483c30f85572371253ea1781669263551427a48f38dc2364a43ccabf0e522a52425ca691286038c20087d710e221e44448baf26d617142cb480997b230246c993688e53178c5f446b1872e0e8c51944939d4a1a12199c1d5091e124c21c83328c23178c728449989921b5c95c8ba51cad0bf60718a3c84d7091473941459ed21dcc5368a730dc228044e4898b07b60bf4a73849904d646ac3e58e010f2e28cc53382a707263d346048b9d028909ae53982fd0932292c53a8a7314da1b843d1841116a2286c7b48773140227244c585eb1b2a2c5c53585810b5a299c26d87790992254c4ac89511812230458487251e4233542818af90eb609ac7e1449994da1b8450089c9131616e453a877912a616ec6048b9d14ce28cc0a2ccd52072051478742fd92d22ffc17e87790b7229d217ec96917fe0bf47488a7485fb25bc3f58bd907b63da43b98a73149646ac88c8a650f961e5c27d83931e99099e48988db0caa16640a2c0db21b904fe2f18930817302e460540c38bbe186205cc79d04ce020409f909101860514308877912a625745ce87eb017206bc39392f32a5a119c264879f0b2902e630880c3028a1cb404092f512b22484a54895317b202e42cf91cb20e6015c20d87a50bd2202a05cc79d04ce020409f90910c224bd463291cb1c221de4270958b12a625644a890fb11822484471874703da1cb497987270c0a35c43008af9017223243ea8511097a2022133c0c3028a1e7409f909115d625743f5895116120e843ae861123961c9c7e18e0f29563334af1413f8f3a04fcb0982fd04ce15c471680c3028a105c706808125ea049a133c2671c2216e41338e110ee23724afb84988b5346143d245298c06578a24cc79d027e584c2f1861118ca15c417e8e0d2396474402580c3028a0e7c59384991432020497a89e115961b7c81e88f30e521ac483981b30b9512062408ba089331b5c37684c92aca27a451087f5090316541a1834511ba1f4446082f285fb099c70887711b9216f417e8e2d0f8e2e5217ec08125e613240618145082e020497982671c224bd46e49303042657648e842678f3a1804b09813f810200ba061cdc90f3a030c84887c9010200bcb0986010bc615c47088481181a302c7168237027e474422c8e0c8187030c60580810f3a099c3bd89590c2221648e884991c1a1ddc02586a705fa0c24a2142fd9b921f349d740c38a5207540ed82fd1b920cbc3ce84990f9a1ddc308808125ea319436880530ef2256449094a90e4e4bcc51091692656030c2b485672c2601ec00b8c1f0c06114c4a783591c110bf66e4832f093238343e686d105fa0e4c1d9848d1c5a476c2b4932a85fb14a40ea8dc909321f34308808125ea31942d485690ace087402980171c5a)) (q (ReplayFast.packedGroup 6 0xaec56f92f10b721e2c55a83f126ee336474a88d709b6238c48a496d9906038c39082bb15be4bc4226896d163e3c543e5806b0f363c642dc8afc92db1c8452d82bb15be28844d589e90796247eb118f149013106481047d38e6a1b9c374892b20be071caf1478b8fc6453c4e58ac085771ef422385b50e420aec978876f1e12113622680d7088e15c42dacac308b31c84560444d889a035c22c8f6700460d040b3444da5e21a4478c869901ae111c22c8f670b6a1e2c56d89e9135628845608a5b154e290c264844d18122e7447890f90b3218a431580db0fb2165407085e10ff11136978869914b62a9c2da8a4300961a4478c84c901ae111c5608adb0ede215445e85070a061ccc26d8b590c460e8c226478ba5e21a4478c869901ae111c3908627135e28946c68ac314ba2aa44788b590096132445e86db0db22e847e585e5208116d606b87bd25e21dbc4a34529879a31aa22cd2f10d321a442da872114b63c645538459148600dc29445b58222247a294c35725e21a4434c8529022216d2294c0d7088e1c8456082bb8c022ad2133c213149d035e97886911e32099c97687211552055448b8b7701ae099c39082bb156e1604978869914ba2aa46c6804b0d223c648dc84db1ec10aee133872101ae0aec08d8a868577099c3908d8d15524bc434c8a5d00961a4478c861525da167c3908a2513da189c98b84c90fa6395c822891716660d1c5d78b7712d62cfc69087a314362c3a133d2f10d22035c78c92ed0d321dbc56d8adf154e296c392811b0992099c5218037156a2bf42f585ed0f16374c16086050422578a133c11b02ce2a9c2648a5b144226ac4f4804b03222ad42dc85812372136c28188bd181220245d5945c8323132469b856f0bd617b40c889691226099c87c87f483230aec81c40d7a5e21a4434c80d703222b7c52d8adb15962b04553852914e2178c501452995b62b0460685e315f9064630a92f10d224bb478c872115522b0c0aa8b3312d636520aac4c91cad035e97886910d3214a430a8f1525e21a4478c86990a52189c9768bc113da26bc5128d8d15522974561872b181625a44b6891303ea395c692860309ce082c10884bd100a1fd43ec841b0bd207240aa80d70321302e51289af13da1e846fe85e90bce139c3fa4bc1a5e21a4434c87210a533c649768adb15be296c5608a970e4a317c56d8aa712d225ac4b18913127e229c577855f1782195432e8211181617a42944c0b8c521d6451089ab13d2180caf187e115f223347ae850f02aa172a5e0c4c9154d26b654a89e5143a269c0ba40738f7a01ca2c1c583237125f6206914c8aaf1a4474744b18ee219046f692d30a16149427784b12b4914ce20e901b209d139e3018800889b1cdc273868c851719143b64121949612cc53a844d14de048453b8f6917824f22090ca4b096629d42268a6f048a28cc53295c11402262c4e4933512a625644a8895d127e2c243f58dcf14c6048453587271ed21cb49b194ab061e0e3c0808fa1051629b2090c951161214cc08080fd14ca25743f58953173a0914500898b139252ac1c48343061e178c75784bf024225f2299c245071d11362598a7514662994ae08a4b0a66155c4d68a77089a254c4ae8b9d0fd645dc1878a01131627243088a6695eb08ec71b49ad8a6612d453284b314ea26b45398a4b0ee6155c2998a332b8228044e491771ece1c94320877f12b2257442c87eb0c0602144248a670096319c9488cfd043608ec32589f6935b155c29984b314ea2994ae08a4b0ee626b45368a6522ee1cc433b8a01131627243018af505f2201465a8ec323a62f068a291aa95eb373490d49ad8f8247946a6823b10f337345314557896629d4443895d089914ce2598a7514ca57045258533170628cc0828a7514ca28044c589c9225a45dc1c7834505f211344a888e30c0a2be43ea84dd14cd14ce5348773096629d45258a652b8229ac51985570c8237b453383371402262c4e4804b0f0225644a8895d10b2230458487eb0712383c7f492910476432c26d84ef0a0a140c1a9853314c62be48d48f488aaf29d4ae08a4b14022724538872b14ce012c3c0895b105228ac40544b387a22994ae08a4b0aae1dbc43c8a69054e26b453584b31ece19044e58ded066e57042dc87971e9a1ef4a7b8a769397046c0b349ad94ca0f442ab8a4b2b8221e453489ad096629ca4d6c5c314d2299c3b78b430b7237443cb8a6d0f7a29dc476c5e31a5d21e65198a6514ce0414025876f0ade1804535811b02ce34a4ab68883110a188c42c88af0b4a136c346868304761a5467e8a728aaf299c2ab8a6f14662994525941914d21dc42dc8d0f1ed1155e5258a6f07a228cc5328a67283229a43b885b90f322d143cb444d95d62992202c72714dd07f6063876c82734b4c3b640cda2b62caa01bc1392b8e16e43b88b950f7a0f1c57a8111006e192caf5925d251203340b38ee125e200c431d81fd0b621014113822f29c201ec28d87231e3a1b2c52c840705325022202caf5027216e43b88b950f7a00dc92e9289019a4bc40188405078e18ec1bd867315e24b4a202c44d045e3bb416e93850d9507f63b5858322d6089c1bd933f2001033692e87710b7257ac978834b0ee231644d6916a806f04e42dc8771172a1ef457a80cd03fa1014a1d81fd0272571c34c85b9019a) (ReplayFast.packedGroup 6 0x42a429e8ff3093e222c60a833b06d200a40c687df0ffa20cc433889b8b1e0374478948d263a226c7c64cbf97b210343d285e9215214f424f888b067632fc6f84e09979e52326f8cb8111e137b62f18abc9b9f18945584afb93e226cc57d4dc98e9a1d3c34286830ace08ac7174d898d3a45a265fc5c71d8607949ac4b8185aa4a2c5c049db86ae1ac41cc8a309137020c0af40a7814e226c0178bd9197e4f9460a89db0f960cec2068eff0d2a1a646c68ffd14b932fe05387cb113600bc60a89db00d60d5c65f86950d3250da65fc7cb00d63a644be8a3e93b7103419d839307960f345b183651b12081c0718dc9147d029e44d802f0dde30545ec8b9d081a0cec1ab8cbf27ca2a6434a87c71b9e1e6c1c9836513b6038c52780a7146d373e2dc85bf151a2a3c8158a36997f00bc60a8bd9081a0cec5498639197e2a648548e070da22a5c2abd2e30aad32fe3e38e8b205e0e4c65f8a3691371bbc5ec879d11363a8c6b14dc98d2218e464a925316a93626206833b06ca276c762489b91362df43e58c1517b236241e68e9900d61a5455e93e515853626206833b147a0bf47fe836514aa0e4cadb489b8dde305444d8b7d157a2afc5488d8912fa28f26c4ce9919931a6c7684b7d97b21034743489b97b210343ce889b134e279455f92c928c61e9c37586ed093e222c206833b1d023fd4314815707bd226e377840d06761c8c31288f12b2633242b88ac311364b042dc90429137305460482131da60da2377c88b17b22bfc368948d05323624377864b0172117c60a8bd9081a0cec3eb8e8711363c8c017489b982a2f64206879d113612ac77b46ef9b121cc45ec8cc111164c740c18aff0a7a1b4419d8fad093e30543ce839516fa2d8c3fe8207125e1bbc35680b91dd200bc39392c89b132f64660888b263a060c57f853d291a0cec7d6849f182a10346c4802901621ff43fa8867105a1ca42c7815f01063e344784db98fae36326c4c36506d20ea41d5802b03ca36343fe8b0118d5360e3708c8c90c71a5c8b447e789721dec33ac95911823c9a24fcbd91ac630542f18a15093e28a4017876f0cea035407189f90b7e1f9c50c8d0f2bd607ca3f3cc1517b20d5c05389fd13b6274c1c985851411029e34c84ab1d32029c37094e68ceb00bc03f807d00b6027c02b8059081a0cec1b28369072625f44fc85bf1ba2578410989fd0d323a646718a08893f3054206833b093e163c9f5449f893e27f419d840d0bc62f6485486d10eee285460a8b9d11e2218c06e8369040e193c50c87e71db219d2431c33b11e22f64854807f00fa015c4458d831062218c0af8f8d26b1360e19d88f100b23054206884717020e6c6d74b818c9e2e0224fcbd90bc642a403f807d00ae222c60a840d06760ec41b2948d263a03742c7815f11e220cc4328f8c893b127424f4d778bd22bda69fc07900ea17fa690c40715ed33667d880169627422c1bd838107260354589877c98cb3a344a98bd9173a0ec4799821320621e847ed8c6521d532e63b5812522d532363bc8b8b97161cea643c62b19070d1c4544c6b90920862632c75d067a42ac2ca4c5f8fbe1fe441987d90936428a62dc187031604ca173c2e7034201ea4dac9dd2c2226d44cf8a151d4d26864d08a8e98171bac65c949e978318047684b9f8746120a5bdd16b0ed92d36017912516992c3e1a9876c95fb1a547ca4a03973e3baa4f9cd231a2624724f4c1d5216126863008a90860b0fd422d83050d0926560f9816692db1f2c5ef491f878a390a081c10301fe2bea404c09726bd1f4e64c88828f172a7c55d8d2f1561162e07580d286eb2dec67e42bb85760dd455b835915c6111c3c5437585760d6457192f10ede11344a64359857636341ac8f6701c62b6c19c8375023616d42b887e31d5e1abc4d043759b1a0e6419c80e30f3a059c936936113e625f21acc2bb15b60444978876f089a0d6431c8d830476162c78a87d302360d2c0ff95971be23d4496183751ede45ac0f8830507f23e0cafd47d39b1a0e7c0b3899d0682259420388811de5162e978876f089a09fa1acc2bb06b22adc78c92f10ede11342c5811b0f1718042da458b95b6189c088827f1eb50d669788359078a16e449943599e320aec97891c10992363456d86270f3a4bb43b7844d14ba012c32a891716ee140c26d86830ece46e215dd2f10ede11343c587990e420aec56f87d306b21e2c404835723ce046c2da85e314b60f342c58f1490134bc43b7844d132a3d9a3e9c359079e4bc4499878b8b7e0d6639082bb15be4bc422683590f16296c7de85b9066a3c640198afd0bc616d23c5c44d25e21dbc390835904fe3c5464183b505762b7c51089ab13d21c943c588810fa6227c5ec8a1f222e247c40495e2923f180c0808ac11a52272a3e9c44d25e21dbc390835904fe3c5439289e91356288415d8adf19061e2c440917711b60ed488c91d902ce046c2da8611154d1e2e1da8315114232bc44c8af886b31c8464182bb15be1c94978876f1ece038c3c585e31582046c0b383590fa63c5448f92ed0066453c1d78a5a923f1f2c5ef91e68fa70cec07183ab0fae453c60a889f0fa51e2e6418f6701c61c8415d8adf144226ac4f4891f1ece25b43908c8305762b7c97887cb0f162de49768f190f42084c4b4887520051e2e3908c831ece25b41d7825d01c6))) (q (q (ReplayFast.packedGroup 6 0x28c3478a250daa32325fec09d013e0e4c1df877d180a27e21bfc37f06e6035404e809f0ef2256c4ae88290fd604cc4fc8bfd06f60efc6c1d2e114112ff61ff843d196628221bfc393076e0dec21e8a0886e70dfc4fc83bb06e628b484e838114120ffc5fe437386fe27e41dd82050efa254c5ec805900b601fc02b807d2bc60e041ff8e211c0e1b441b980b886ff396c1df837e975339ac3bc43739dd22892146c0b91ab90816050809d175208141b9828d14520e943bd895910b22304139823b0d0e136c04e80a30a0a283261fc0a10146360a5c5c10502612e167748207173524ae05080a317361dec10389590cda24fc61f437394120dcc7298a2886e71dbc5048ba906e622961c983b50f3216fc4fc43738ede24aa11cc76f17a508164528a2d014201fc03e805b00ae028c02c8205144a08e4af086e10e76280411c893d18720e5c833423986e60814512823914022ea432080a101461dbc3368a290da20ec4231cb8b0ef50dce231823917521904336801906e61b3a102c239040a3b9c50c4205840a280412e864b08c61dbc51483b11d1a2e1496844639752190412e8f9503e25122102ca01114a28b45d4864100fe01f402d805700b239fcaf082131d1e08141ff84631c4a08ec7ca876f1b4e28a2231c3ff0142027c42a8859093e228c5028b1d085628241d484629d1f016402d807d00fe015c5d48e7f2bc22294516876520663e5472384ad04760d4c7128a05017e2152102c05900b601f403f8057175239fcaf08a01114a28b432082050476389442a849f140a0fec72386c71c3a3a3c0b58773142a3a463008a109d1f38740b583729c4b084c050809d04dd08165d48239114a28b4320825d1f2a1a1c10287630ede1b1c7238a291cea1b4437b8e1d23ee12b46ae81690bbe175a11cc64104ba26fc712823905d21b1a73fc6f31e453896500825d137e39fc1038ba90c823894514876f1d621a1273fc6690c824e143664e2587622e6e3bd8b851e8122964528a190c822ea49b848a59e6a28241ce88a514521dbc79a892b9412028404f846b17521904050809d114230e45cd8272914b3894512864b04ba028405188a5074a1dec4ac895d127e21643f5873b25a21b4449587b0914b22943e28a08914b1ddc7128a250c962ea4320825d01420274051845f076e1dec5fe895907fe24fc42c873b25a23d0413986d1040e08ec36286c70f6e1a1434385430ec61d9489984ad23ee15641c083d9114a03aa712cba904ba06c45148e250f86396e5048e53876e3946050809f1c5b1dec4ae87eb08d5389632086f50d8e1b143a7874d193a0bec29f8331176a38d25d4cba91c4a28a25d4c3a5175138967128ba91c5a3944500825d07460e744fc8a09240e2c14aab4e51872e2ea2712ca2d1752389402c805b00fa01fc02b8e2d2bc202840518695144a38be370873b127a21f47284de385ba37625d4ca0d00b2016c03e807f00ae38b4af0825d1bc62ea49684de3941a016402d807d00fe015c71695e1014202746f1823b04e62ea642d8b771751378e7178a2900b2016c03e807f00ae38b4af08de30d2a2894729887d127a396c5168e6f8f7a242272dc0a101463ed2729ca0d0c820274051850509b63db26f1ca0d0d2a28945d483ff117a23145ec87eb1966282421e8de3145939465d48a0c9c5f38bc050809d0ef6256442c88c104e608ec320809d01461a347db8a0c97fb1dec5fe8cb29c5f38b43b78a291c5e2832495c09f07fe10f44958a089c5f0e9402c805b00fa01fc02b95e1013a028c3bf8959118213242834e2d8d2228343478e2d144a28a432080a1013a028c3bf8959127e21644608f410a0e081c25c8c3f0ce538b63488e25874a28a24e3c76d22d612bc27985591386271a18bc725062d38463d18b5b1aca10442078c8727f1229678088a52491382631d94c889cb02fc1d88bb6847f08fc2728c249a0f0efca2346c38a461b0c7ac8016997f0ac41fd46c38c8e192407987690d86147491e83fa91371ef43ca400580561ff449787f504123b2406e88f1000a3be22d9c5bb28ad02fe0538b7d1c4a27c444d802b093e222c5ec840d21521e9416a853d1a0e52340f280bf042644ac35b889b00562f64854840d0f4a14f416a849f0fea0cec2d940bf97b242a420687a50a7a226c16a802b093e1fe405389f106762e0465f80bf11e1341e4458e10817f226c5ec90a905aa10343d2853d093e00ac3fe88670ff2211c3ef883311160cec10c8d0707be02fc0af80831c11389660a8bd9081a1e94712839b1f7e0cec24f889b00562f6420687a5215214f45c088f1182a163c1b24e2591362f6485482d5081a1e9429e802b16fa127c60a833b29e60ec41b28fbf2256163c7164e0d8676273a6f8c5670ea9226e24f8b7d17b210343d290a90a7a305419d83690052226c325818d1c1a44ac6f8888b1c4938b65ec90a911160cec712c8f10d6e5232706cbd90676222c7d64df1982a0cec206836917b2163c3d2489b8676305420683691b5e029c1ab889b27b22b3a44dcbd9081a1e940c690a90a7a00a424f90310fbe1ff441988670bc6226a5becb7d17b21cc420687a5111637c40038e0d1c23060c98e4e0d80562f6485486e1081a1e9429e8ff3093e222c19d87fd109208640f283dc91372f644cc840d0f4a42a4445833b113537c65ec840d0f4a) (ReplayFast.packedGroup 6 0x2894506803513fa1a740fd95e0840b0814af0427787624b82099c133140a09dc506807d00fe016402b805b09420ec43bd895912a223045848dcd0cf6308a13bc133140a283413b8951093d09de3b98a11076202740518b091a52168c24f895911821412099c133141a215c504845308aa005c3bb803513fa156c508877504ee24f43008a150e8e19a451247478142028c39d87210da2350451046698d2e1f3427c455b90ae28243b283b1006a27f404e807f00fa016c02b80a300b21dcc25087230f0228944ac832f1182141439384db1442159c995855b0e8e3874360923d20ee385a13bcbff093d04ce5068761076200d44fe80a1013a01fc03e805b00ae028c02c8857141219a4516877d12b225444ad893f11822c24414813313f219845128277187e1cec5008a190a0e14143688339097219ac1c486930cf61282099c765076200d44fe809d00fe01f402d809f00ae028c02c81330fce035450887730942141433d838906722804213950e90af0ec4728408d811a01ea3f3c3b1013a027c5c5474780ee01fc03e805b00ae016484c87010dee57845168c3f144919d6ae789f88cd31d943e2842d086a438c3d9449f8efa0ec601a89fd07360e9c1d08a0113f228240ee8277065e1f346838373a3b615a423b861c84ef00d44fe8a2500fe01f402d805700b21c843918a21143a3cd413b8641145a06ac61f95e0851b1a746174205941a07ee3bc84c90ce900d601a8a29074a00d45148b6d03f500d61028a2d036200d2102c205006b289403e807f00b2015c02d803504df1c8c2504235882e32ca102c20514121f2401a809f046a2804506826f29e238044fc802f01c6285464591931d5d09be11a8a01118a217403e807f00b2015c02d80350942028404e8397288508d603e807f00b2015c02d8035094208145048a0d048a08d403e807f00b2015c02d80350942028404e91730ee21d1c39388c51442217474f820704dd08d603e807f00b2015c02d8035094257843128245040a28245068c0d14221d1c2708857117508161ce92e1114230e40fdc07d00fe016402b805b006a1284050809d288500d603f807d00b6015c02c82052bc60dcc19b87e7051a28041d88a09006a28a40fd81b1145a105c7038cb31b0622841038e2883f700d45fe8a28806b016402d807f00ae01f410295e31cd60a3450083b114121f9c11a868f03f624ac7748a2d0da2105c01a41fb851a28041d88a090fce0dcc19b820703f628b420b8c1b196507ee146825d06e607ec11a868f0ed23acc33487c1129108d61468a0106e6016402d807f00ae01f410295e304ba08d21d8c28d14020dcc02c805b00fe015c03e82052bc6097424f8a29114a28945c28235abc20ec45168e5b03f608d25c2c8a5144a1a3c1468a01093e28a43f383730eca2e143828a2d09ca2e6c502820706a630cc64a4b85914a289424f8a290fce2e12452c28d1402127c51487e706e61da402c805b00fe015c03e82052bc602840518e530ef62e6c4ac8207127e230439d8fd31e4d127e10282bb051a28043f381b1093e28b2146c20517521f9c050809f051a38b4504428d914a0efc02c805b00fe015c03e82052bc609741468c0514590a36452820506e61f9c19b805900b601fc02b807d2bc63a945cd877b144a081c4a98c09182e3ba4af09061051a189c87e8654982f1dec4a98bd9181201fc03e805b00ae016436887a307fe0e0c07787152bc2189c6b290fa980b10f460287b121a239aa602c7c31cd522966028a2913f20dcc96987e70eca1dac60b8829013a027c09880f9020a284427785b6904713bc2c147e79d1e0dcc1cb8a01073a28241d28a290eca50ca1b9c3730fce28a21b9c20500b2016c03e807f00ae208caf08373040e229402c805b00fe015c03e95e31e82215460481f5145a3a9e0d882ba914b08144528695057522961c9876f114a1e52747c3a313f1208e10287e71452208c15d48a5914a1f2c50448238fce28a4348876f0c7206c48a98a2d1402208c24f902f177628244fc8a11082e3d544508cb29047454c5008393075201ac3e48a088fcf0dcc10383a517350dce02c805b00fe015c03e82052bc60dcc500882314523a3c51683b10fce2862611c09d014614121d8c3b104264dbc6118f408fcf016402d807f00ae01f410295e3104628a41b98a0107623a3c5168ea5144a1a3c64a882314520dcc50083b10fcd3a9605080a30daa118a747c3731402208c514805900b601fc02b807d040a578c72d8e6b8e422892495c92b144a396e1d8805900b601fc02b807d1faa57841098b9a92570ec402c805b00fe015c03e82052bc624ac729c07f00fa016c02b80592bc2419c6118d7c925718e44954823904628b40d88bfd944a08145fe482386e6280402c805b00fe015c03e82052bc6360c1cb8e0714120aec24fc695013a027c74c89f901c604cc4118b9d093e3abc5028e2582362852703c417075200d601a8cb29b0701fc03e805b00ae1b448308639202d30161028bfd06ee28925fec73105750dce1028373175328a41bfc37705750dce02c805b00fa01fc02b8c052bc208141bf8a2d06e6578c3bc8ba912ba0ffc3f5837b01aa0e4c5fe8d82980b0dfc516837301aa016402d807f00ae01f410295e3013a027c31c8c051d6e0e4c3be892b12b628944148b57026603bc4fc4c058142)) (q (ReplayFast.packedGroup 6 0x9dc4e283b50992140c462885d19fa57fc4f6427788f20ec44e0826f13ca0dd43b7803d007200eca2c89c913c609da23cc26f13ca0dd45f089c50b7209bc4f283750ede306423c89c889ab038c4c44479839e0ec44e083af20ca214c5848e82876309bc4f28375039e278401e8039007616f46a889c9067211e44e28397076111e634c94fe8763084c5054375839e278401e8039007e1f1c3de87cb0b7227b44fa89d10dc20ec44e2803713aa270426483b506ea140a1d8c26f13ca00ec7de8dad1391073e13789e50d22073c8da89f4839f073c4ee83b1072609bc4f286910ede11e44e48e8310fe2f642dc879309aa1f2c4e8447987620f144e2826f13ca454c4f683c113a20e4c01e803900760e3c441885919f9073e13789e5039e09bc4f28691236a27d41d8839313923a0c43f80a71395073e3b786911a8616048a981cf05750ec613789e50b72374213bc3392b7909be13b89d904de1dc41d8862513c21c8c23c4689807200fc7b043b1a9520ec44f0892316ee00e401f8f6113a90ec64928887007a00ec34489c9071e0ec413b89d904de35444e0877126620e8c4e24689924a221c13b89d904de1dc41d88e8307260e5c6f389c484df27c41378677007a00fc33a839b07420e944e489d1138a04ec4f0891b184919d601e803b17060e3a1d8c72307621f344f6413b845a0ef4197869d1d420a5c14786691f7653ec029813b12f519a61de869d045a0cbc14b8ea108762d5c31e92af01d6014a1d8c9d1076227c41d083b113e200f401d877b12b225444908b09242252a22adc7c713d9127e58e82b92a3511e64f684638d362eea1d8c7c704dd0cd674189c8852b1f1c31d80312b1e1d342b391150d8909de13b860113b909de13b89f113aa00f401d803f0ef225644a8892111c619f43ac8d7084ef19dc017426f8e4627b205ac59f0169096e1a195a8846b2b6496494d8840b0ae4158816d02c6146c03d41338126116a051c0a302661bd43e187b10dea190436287c3168e2ed2051c6f50f86028c0d88acf0f5e2dd45908bb50d3a150c344413383621bd43e18aab0f6206c43e184c915ae189437a80a314ea1cc42168a8919260cec0508571040a04cc19788a914be243c45f42058ad22ed2099c6f526a5028e21e87b081432b0c0d88ac4813f3a8c2f18aaf147a0e7c30289b4813b1904341951d2342277a03fc295052e093c911407d88f23a8c5808dec80b719c42528b5480b317ac73c4057806a009c01c8b18806b02740998a29005e2854748807d00fe016402b805b013a04cc514803513fa027c0518a0901420f141e78a0113f20ce41028a2d0f76578401780e3142a338c50280732ba2578c3688e4b1419081601a89fd026628a405083c514020ce41e789f90726028c5048417046a228443a87d6814308140998a2900fa01fc02c805700b6027425087c7014108160998c0f1451028e0998a2900fa01fc02c805700b60274250803513fa16e482180a18e46289204ec133145200d44fe820514020ddc512876f0d322e6404e8a2d014201fc03e805b00ae028c02c85bf066a38bcaf0420584b628241028a11013a28b401a89fd026628a434c8277142a046c502840d165a09ba13bc2051d2109be74c89f884b70814508809d145a04cc514809f072a4a6444f86ef140a18047124205826628a401a89fd0b721dbc34c8b9914020274516809f040a178c50a8c4901f22f5c5048395180108160998a29006a27f43b786990b722e64500809d145a2f5c8f08a09163e27e204ec03513fa04cc51486990ede226c01a89fd026628a4050809d013e0e4c1e283cf079628044fc8a0908d6228441295ce826704cc01a89fd04760ec402c805b00fa01fc02b877b040a578c3938a1d049e09441378a2512ba1fac13b8a09065e2544584825b07120e3c19c80f91402109c2318a11020a341c4fc4463a2d61dcc29085b684b704cc11d83b1093d08161d8877b12a22c24099823b093e215c50483b1026608ec23194d304de28943bd8951161200d44fe820529f60e247318339085628047e781952a21081642b8a0904de289412d82051459096e2168e34840b0ec409984631cda096c04988571412534c1378a250ef6254c5ec820507fe48f437b86cb0d863a1c50a420580b2016c03e807f00ae0814af083b10266118c250862529a61dec4a98bd918120fd462683370da23594478446384de28941d8877b12ba1fac4a88b0908c609dc5044463826608ec1d88463093f37345024463806a27f434b832f21c219040998251063e01ec3e681db0eaa42c424f426f8762016402d807d00fe015c10295e10ef625743f58959127e0284051873b0da61b845108a2d04ee3cd45044205840a289403e807f00b2015c02d826f076200d44fe863908c61dec4ac88c10d2645c479344638da2081451283b10142028c231420587621df401a89fd0d3a04cc11d83b1013a027c4a8895b161220a42ad8a09065e1f346178dcd140a37bc91e8a0121de19d20fdc76722d607dc3364133840a283409983b1006a27f404e80a303f5156e4ae87eb04ed07ee0fd877d1432256423788c11f6d127e2b38016840b01f403f805900ae016c250849f0e4628941d8878112ba1fac01a89fd00fe01f402d805700b209dc50487cd0e4e28848b486f30409127e03e807f00b2015c02d84a10e46) (q (ReplayFast.packedGroup 6 0x281465e85951816559469c86ed11b60d0c4b48a1f1449047608e870909561c8c08847098ee201b43b7902c823b16fc03687710ede04741e382030f8e1e6c816877100da06c475689a10ee201b45fe82450d36564c396870913362abc54f8ab10bc618947d48c0b0fce309426f8603100a22fc01c88a5115625a450f47e7923a2f6450f86030d851c263b8806d17fa1a6c39682452b2618044cf8abd154218947d484e11b1e27cc08585ed0ddf17ac361c8010fe9047603687710ede080c3b8806d2b261dbc0d8811d1d5a0524173862504ce2a3453389971409099e1338d5685cf37b437742678672564c31288a9121e30c4502826716b905263618ac8823b1f1c0d880550b7e01b43b8876f0ec21a6c3cd8393023a2d545ab8e9f0cda125c368814905ce4c1a0a4c1d90b7e1c240a481a30e851c2601087710eca556c0498e13259d0b9e6ab833902ce4c2c053887f13de447c9b38029141240b208ec5bf0f8e1a6c3cd839300da06c43b8876f0eca26fc38486d100621c1c08e82e701aa37e41fd91ab260e4c2c4f78d568e131a6c3e387610cd6305c1708cb0823b26fc10385bf0f8e1a6c3cd81b100aa01b43b8876f0eca00c438a870903b208c40a4811d259e186c0b385df0fce4c1a60bc7c70d361d3a491cc0114c115de312857709c2348c49188af122a357a607c60114d530164cd8abb15f229a2600cabb155a29241428a7681b3084c6048bd9182a42e41b387f901b21f625fec2e314a5096e08283a3071d00e601c825a806b00d47084005807200d40024afb806a2bea5c0c03517012fd601a912a97e300e401a8c64975300e401a8c5e973700e401a8bf48fe300e401a87f0827f00e401a813e820700e401a8102973300d461e4191806a00e40c844e7807200d42734481807212025c5c039006a3f12260c035007213025c2c0350072446a4abc03912ad2e0e01a803920e905d601a803902e90d3e01c8035069d2dce01a803919a1154601c80350aa12db601c803520f12d2e01c8c2a967700d48d4466f806a19ba58fc035195d2c6601a80391df12c5e01c80352bd126a601a80391351184601c80350c21284e01a803914252c3601c803521552be601c80352c4528b601c8035200d010601a80408f1300d43c44a29807200d45b9429b806a00e414d417d807200d40be4a25806a4fe2510c039006a500250ec0392679286601a80391f21285601a9038942300d496b4a0d807200d4a0847f7806a1fda505c0351d7d282601a958c940b00d401c9570940300e401a95668f0b00e401a878493fb00e401a90d493f300e495948fb806a23ea4fac035221d0c6e01c831a901700d401c880a93e300d401c948493db00d401c8bf093cb00d401c8cb493c300d401c925882af00e401a8156813300d401c809893bb00e486e49d9807200d493549d5806a3fb24e8c0351fad021e01a8039010d273601a922c939700d401c91d6939300d49144425806a10924e2c0391d85270601c9134936b00e401a90bc935b00e401a8b0c92f300d401c897892f700d4846493d80723d5a495c0391d91249601a8fe4923700e47ae4803806a00e440148e9806a00e476044bf807200d425f48c5807200d473d47dd80721f723edc0390fb51f5601c87d48fb300e43ec47d180721f4245fc039006a2be2402c039006a2012400c035007220023f0c039006a1f823fdc039006a1fea042c039006a02123efc0350fbd1ff601a87fc80cf00d403347f9806a1fe2452c035162d1fd601a87f490af00d459d406d8ee21dbc036482194b21c8c52e414d879a05323f3c3931ffe355a3ddc0350072266c5348a53151e3a4c55d4747806a00e45338aad132e29447498a8c8ddf00d401c8a6d126a268c5498a571c7a2b42361ca6f14b226b456c408181023572344c1f515a248dcb0686588ab72b3c56b86250ab62b5a183c741060d19d601a803909c250842a8877e8ab72a2454d957514bd122e1a08a8888f34e7ca304335a5a60cd20e8c1d10226052a1d8c45307f10dd607594e1029502de01a803911160d046948e0f1f8639ec04280bb016e219c4788ddd07ca0b247bc433581d60df201dc03517de00ea13bc561204909be5848d29228d073e7c38fc2816b0f741f281811f3900f617d848a80774404916403984de00e44f8803d0076254458480b5120e274205ac959118225444ea868913c22c2401d803d238a273405a89c5039e37bc19a426f80721de44f841cf816a271401c89f1007a00ec8e2839b139a37bc4e440b5807227c41d280390cea27c201fccf31d0d00e64ea81cf13b200e401f826f016a2782137c277138209bc4f2869106ea3a644e8437584ee27040e7826f13ca30dc2ad826f13ca09dc4e0837513921a443b7803d0b7e13dcaf589f5169627121bac26f13ca09dc92e89c084ef09bc4f2811f00a60dd41c982770d2201ac3e387cb13a20ed41d589c505ca272213bc27713c10dd60e789d90ade00e401f847913a20ec44f084c90a060dd445d43b1839e276413789e50ede1a441d8827f139111e608f8053039e27642b7826f13ca1dbc22f827713c21a441d889c922a60b944f689c5193223a482443b18ade00e401d80e3025e20841bac8e3209109de0e789d9007200fc05ac4c90a0622ec47180b4839f09bc4f2803d007200fc0e789e113aa0ec44e0847913a2) (ReplayFast.packedGroup 6 0x27c0d882e50bbe008c1e587bf024639f4226409f8d3e2afc2c38ac711362b0c172869f157e1a640118b0114d616247de85b90e4a027a580ca910d3e2afc34c80232ac6226c5618239157a2b1c580896910ea105c8a68a3c91371a7c55f8ac704720ddc2558a6b147a226c2dc8aaf046e365c548489b8d3e2afc1bb8a6b09562b1c8218bdf15211a7e5638023133e1c8c56186a10f8e12ac6998a3d14d6038c44d8aaf0b72410c34f489b95422b1c11c8abd0e462b0c2558a3d00461f1c3508d3314d6267c264823717d62a4446d83ab01311a7e57c8a9085cb0b9451e84ab158616fc1e7872312662afa2c4c4ab158616fc7de8ca885cb008c1728a6b078a162456387bd113645243cb458995420b9453580230b122b0c3e38dca8b13162411c8abd0b7234dc557458985ca29ac11c8abd004657dc7de8ac32be62afa172c0e304722af43bb8aa11b4223744708b3310f6162454883ab05ca2b1c0508cdd158201cc737816707fe35e22c4c239157a038c5508da10b120b94563458984722af40718aa11b42237459980231bd22b0c66e8f3515810b9601188db12d20b946f48cc115210b9611c8abd1b3e2b0a149c4ad0d8908e611c82930f962a420a0c0230d3e3c6c1e2822d123e0b94029814124ba42fc957838325a655fc33882eb099e162438c482784764792149c23905261f1c5614293850a1cc41498ac70046267c15d87230c762afc348925d0d0a29ac11d834e852708e414987c719522b0a149c29314aa08e43e38ac3062a28f41da8285158e008c4cf86911542012c64c8827114625ac947911711320c3c3f4c7250d850a4e22f869f1e361fa453583c5045a2c8402982e506ee0a4a172c22d0d3e0f1417282929643008c3f48a6b0b7e247a3f4c02307a60a145ef8ac6850b1ef411cc7e9157e16f43f48abf050a28f411c8a9100462b1c5908ac30d361e545ef8a6b078a295461b8aaf28322a8261bc02316422b0c34d8f0897bf267c17e8af8964332a43f4c285147a08e454880230c721a4403587e9155e2a84ac98b21158e2d241bb83c50d062b0c52a84db1932353a590c6910eee028459084588fd316e45bc42858fd20a1455f47e9804651dc52a82391522267c12285bd158e0d3c5358cc90fd116f63bb872301410a165bc85bd186d08e63bb828504722afa142caa1158a008c5ef8cb3050a303451e8a552b2636fc5574cb3804614a2142ca6b15422b140118bdf14aa28f46598285155d32ce56282a7154228f40118bdf14aa012c53583af05fa16e412283391e9508e6562802317be1a44035823907260f345358339147a1a4431c8a5500462f5c55082fd2c221a14025823b213532c61a58e58995f44fcaa18e1a8edf1d745b088e30edd324e1d18b2e99173d3c3654c65970a1fd262fc70b0f7122c603388b09893101c7e44c3f8da62a4a145c34d051530f61e192a29857287445f4c25a7be3b525b3c02316cd0b8603a927905c22d5a611c17d08cd306e4008f3a98330f9416483de982f4a3452b4c139e462ff615d941c8c7b18f431f80ea978f083c20e8da69783269c39389aa977f456c9754a0195ba0e6c53849f381721e82491c39b178d23ae24588a891cb1b7c36e87f4909739d4a9e8a5e8607005c60f830311d51e1ea7085b08ee3089c609476f870e1692384c2af00f50b363ec880480db373c5594023804601b479a8ea680db1dc403682cd0e121dbc12e80551096248c35882e384ba564c171899b155e29a451d85e30672038c2cb89d511ad1dbe38482cd00461dc403695930ede1e1c5578a5514d60f2c55084e113e63c6c34f8e9900a628f41498915040e239460a900293e708dc4f94787859a1dc425a82cd00461dc43b786011576294c1e587871e361a7c74c805314760a4c07182071d5e2e8c8014787846e45ea18dc60115650b36500878700aa212c03687712b261dbc8168ead059a0b8e30082e3154236fc51e42cd8ee201b43b7902d00aa212c5578a530c0609143b88a9f1476012c1d1873100460f0422f872d288a2efc4b48c3904e709c413982cd06352efe3b8806d155e178c54f95930eca1d843d087a50da20ffc36295ad270a563c5584a0180da1dc43b7851293e72f04a484187830e03847d1484b9fb2008a3c3c02300da1dc43b787872086144a3c3c02300da1dc43b787870b7e014c28983c10f960cbc5df829703ee53ec701821c89030e5404c8881140104763e887f480471dc4036876f205a1dc40368023090204749188a9e89031dc40368bfc823b1dc40369593023a008c592884b13362abc51d8a8f00962c9c3918ab703622aec2f189f3156218942648fa90902302c3fa49f38ee201b43b7869b052a5112425cdbf1abd008e08e877100da212c4f989a100da357c3b8806d0046365c5968ead07fe06c43008e6f0b69008e082825d0ee201b4ac987650c02267c55e8aa114d6189427083c52b5a55b448a8d8f02ce2394123802322b630245ce8bd9158e14bca508c0f89922d7432a82d5144927ce3b8806d13421d843b2959710960474036877113e63ab46af8b499b2e303a4f9c7610eca565c425811d0ee201b43de928307fe27be6ab8b2d1abd212e12e811d0ee201b4ac987650ec22abc51d8a8f153e27bc558959714d2038c6028b491096059a4f7caaf151e266cac984c90c4a52440d88abb0bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x118c5718aad136e008c01b85b914923b84348863902e637445eb8b5507262a74103844d14c2012c18a8c9918ce220c451885b16ee13549618683015a45dc44c84db0e4a22fc28184eb89761f5226ac5b90d222f5c31c817316aa081c226849f87a23742226cdd10726008c954891f2bba45ac7328a76889337142cc43af94922aec54e814114ee3ab41d4cb2d023610040b34301860251221a6d4210ef904961a6812486ff13245d38f20836f4b4c9aa8bc3036e123a08ec0dd01ca04721b1d2d50a3a498c2ea42e5873a01ba137c95312a218bc5848a1084d70e8454c4265a3ee1b1212fc4eb1bc1090e3fe886e847311ac0d7819f8e4a202a0bac17501422b141db877d12ba1fac4a88b090c0a06bc0cf8aaf08d6119c3cf81b5071e0e2c11d824504be1d6c55f8d270ee6479455e419f81422b141db877d12ba1fac187899f12a62f6450f8bff013206d40d7819f0fbe20643fa83b70efa25743f5846b12b620a44a88b0922ee0e3c1c5892b04ca0d14665813101cd067e0508ac50efa2544584895317b22e742f587a10a7616543ae838a82eb028456283b70efa254c5ec8a1f12ba1fac4ac88c1133e181c405890511fe0c2c396883f116e0c3c2358067039617ac3d08aa10a6e3f9a08cc0a1158a2a842648a55074a04644a88953173a07741df8aaf2b264ae463d85df01aa46c45b880f90ace15a413791db1a1a2f2c6cd411981421de456240d98c92127a050c0d902ce027c52a8239157a1ddc4cf819f01422b1c08c8a9102ea29ac109833b07522dca0bac19f15860ddc3e38023128e027c06c82391f2504660cf8ac302ea08e455e811914d630341e083772b262afcaa98aa08233067c561809f14aa08e455e8119157e1a541728e9910ee2a8451e8b33075e135208cc0d902ce1ddc0cf80a1158e103404f8a5504722af422f8118833f067c0ba8239157a1b843698ac71cde2b020cfc73102ea03640b3809f04722af40118e3b154213240cf8a3d128e0f1ca1987bd15222b1c20382c113ce16220cfc725033e090c557419f81b2027c3988e3b02ce29546068a91073a0c5490482bb033e2b1a121c239157a2a840ba80d902ce027c52a899f03222b1c737845882eb03640b3809f14aa08e455e8023133e05d43e58243158e09ac4a38c0d147a2abc550836315861b84392819086c708e40ba802304d61f2c4a380d9013e0ddc7c9426b82ea027c52a8239157a29ac109826b15860d8c43b8b3306fe28f41d784d515410dfe11c8abd1d321a545508f5f157d0d8e1218ac701b2059c19d809f14aa08e455e821302ea0ffc5b1836907260ebc06a8585147909ae06c8167013e1cc40f9424382ea0ffc06c8167013e295411c8abd00461ddc050843d1e6a29ac56082131afa246443d8daf07260ebc5d685bf147905d61ff80d902ce027c52a8239157a1ddc54881750142436c39088a1158221d40cf89d314d505d604f8a5515220e7406c816707fe08e455e8023158e11240378ac30f8e0ddc4a38abf089a18941358b3d0ada048e26d91b881b305d4563824314d6048c06c83ff013e295411c8abd048629ac1098175158e0d8c56186e1072e42021b1c0d9247a1f2c22f83ff048629ac1bf8175158e027c52a8239157a1cc48598695157e04661098339072e0d8c6de8c150dda255a06cc24314d605d4563809f14aa08e455e80d9024604643688c69157e1a5474c8ca08d3f3e5455f411982ea2b1c1218a6b02460dfc08c8453056e313208cc09f06fe090c06c8175158e29ac09187c7004616f4184869f157e1a5432081191b911a7e1218a6b013e29541cb833904722af41098625048a09b468088548b7b4cac2b3856913d2005a2bbc6950e9d03660ba8ac7048629ac04f8a5504722af41098ac30dc20e5c19c802301b216e455084fb1e9a0de66048f2081b305d4563824314d6027c52a8239157a084c56186e1072e420420e841f18a62a443e5899f155e036451e81dd079a123c02a8455297d03661098a0710fe302432b862901b1090e1bf8239157a05d4563809f14aa267c1218a9106f20e4c1e3857716562abc2268ac30c0a01bc550841908361c943778d368aef0de411c809f06fe090c1e3839302ea2b1c5488abd14aa0ffc217843122b601bc56187c7089a38742b485b90c2e11dc2a18331056e1b2a037c6e1062a01ba226caaf013e295411c8abd06ee2afc2bb8aa086f308e404f837f04860d2c226843106f2275c32482b916390de611c809f06fe090c226843107fe05d45488a55004603541bc8589147a458458d8b0f0c822afc3918ac30f8e1e5c55085b928322aba2c4c239157a2b1c01189470f8e2b0c01b86e11542564c3d184c9286225a2226c34b06fa0dec69e8fcf026655a40ca801d02ee03aa121c34b00460f042138e452866090a1bfc44d14d62b04393837f157d11360ba82392c262b04563809f14aa2af49b78b3312d6113457f8a90889b08e455e8175158e027c52a872115864dbc48c887b05ca0e163938abe85cb027c52a8239157a084c34a8aa11d3228f41d795d71a9505d63bb80a100e6116206cc3af0eb618ac06c4123952208e455e809f14aa267c0ba41198f92027c11c8695214a328204fc2e50d32048c548809f04722af401187bd194a0e142dc8d33147a2a845578a6b09922fac19c811885cb2afc2de809e8247) (ReplayFast.packedGroup 6 0x8c2d543cd8c721a445eb83cc857700bc15d87c71d1609e631c869100463a2474a827900b50aee00c82ba8b13236c58f87250c0622fa1d7c5c3075e29945348b4914650ebe1d7860114750ebe2f180e31b820eba2c3c0a10bc607fc2c389690f421b84785458790ea46fc3008a3b14a6084c80145858bc61e7430087ba8aaf0ce4ab5425784ae26e473644f78c762f5492744cd805a00a42cd4447aad22f9a202c8b109990a9e53380e314710066017863900310576058817f02b90a164df83f882bf057c0d8c82f117d0536071813e81e3189420b841d149e0ce41cb821311e2255a06cc31312e9006600c8556815b15c45ce8bd9167e1e843d282d7013f1c9c5fa4073a2c201d48fe4011815a03c4039809f029a004406c8a69089a117c3de81b10be6111c6738e9b2869036606c87bd054e0a1405085f31a750a163de80230b721e5c1c980d9054e25342b882850d3254948d591c6850b036422f84b2802303640a680230e1e0a1425a8011129a29c43488404813f01cc056809f02ce06c4aaa940d0575027e0788073015a13dc0b3840106760d5c22f80d90b0a28fca8083ab01c621c460a8b091112227c9b58e9d14ae161c04f802f0d3246d42e745878ae217147c4458583620aec0b3858502ce10041ab80d9121628ec2c3802f13dd161e0d881f30f7a008c7158601013e17cc6f58d3a8b0b1ef401185b90f2e0e4c1ab80d9054e2534200833b0b0a240c3eb8699005e29047a68c9b0c4a3a022c2c7bd004616e43cb839306ae0364153833b1ff115de6b48a5089ef03c4039816708020cec05681b1159a363448581b1159a111c56d80a10c4e36e42b88be480e701cc05644ab8b7228ea078c0ad01e201ce0d8807281e302b40d880f11e6a0aea253c38b1a2204ba1e6c02312da1a442d540f1829a03c21d7c601151d05363de93ab1d4d03c606c8ea714ca28dc3de89091bae129c4858a9281b303643de85bf0be6111ca1a929f160903660d880d90f7a008c6d8803709ee251c078807380e60aea078c0a102ce38ac25a40d98f7a008c2df81b120c6251c6a68b79129d032e0b683f6815b032c2df80cb0b723ab452480d914c20e8c06585b9278602b4b068aad00962aec0828b2901c236fc56c8bf715a22e5c53b89b7023616140b3845f068234a48be8605110a246c4148839039a04c206cc0f10d32036406580ad004616e45078ac70066046c6f5864102ce1db40a68587153905365248abb020a4f0cb06839f1a5221fc4428b9d115e44849f4891509b2549c96940f1819600bc2dc8eac81b316fc065c0d901e205340658a60829b03c406c80ad2c1a2b444db802304ba01541d7835706720e5c109814d0956046c05083cd153a16242bb8ae3062a1c947058ead0c06104c20a84fb1e9a22fc604903b114915de01187c70d2a3e5411d85768b132b4456f9237207e1a222bbc0ad15a2084c1cb8339071221fc4418c0910b23b8c13686d1061215da1e6c0d90f960f34011879689570ebc07880d902ce12ac54e83cd02ce1f2c715879a895702b45688213072e0ce4556960d004610044e98d49227a21c491b88a116123a746e68ae304762bf20a6c0ad15a2084c1cb83390eb215c47ed8659158e21fc48c811b10f6059c1b389d31a52035454e80f902990ebe07880d9004629dc1e383770f320ebc56384ab006e4f0a255c11b02ce0d04011837715c60f1c12e8055023e02b4b0694d509622aec5d58a9d073a0c5439284ab1142135623590c50c0a0ea61d481ca8957236c4408599166e34a21d7c5c301b229dc0788377006e3ab2078c0d901e2298456c84ab261903c605680d92c1a097497d80ad00460f1c5ca8b450f310366056960d155a2b4452483af153a0e7c06c8ad9005e1894050857109aa0d14078804b048a36dc2c48b27136a17842ca8cb711ba14dc930458985e6137c45d8b611a4503c6056960d149203640788a7700462984afb8ee089ab02b4b068aad01e200bc050857115a22b64312839f136e135447895651152038443f85e1121e0e246498247181d03c6071833909a9036652483af153a2ab4056960d15a226dc011867701e229dc1bb8fbd15c650ec53086410b0a02842248a8b28c2283c595916b08620362224c57100960e7c59383410c021c943018571117e2004402866f116e2d64314891b09d2036c224458594922ab4530804b015a0ddca1d8ae3153a0e7cb068ad1136e046c258816715764f0cab6860517ee1c9448d88be81e329241d78a9d155a02b45688b9701c6298434c80f10b86046c0b38b6708022b8c596872519c6118e0e3880a81e302b4524833901c60d5c1d78a9d073e583401180a11d5a15c407890af0b310ebe23183ae89ab02b45688ad9005e18940508571142d118e1e5802324990ebe55680ad15a2008c5308b97175629da1d4c7fb107909fe2b0806711a902b62c28a4909aa046c0b383a915c62ab40568abb08c61a4413f8a9d00460ebc70287d314c1161626a811b0752118c011925d0b7e57ac9bd43a988c640bc524837714ee09fc54e80ad15760ea426ac0ad1d59118e056802f1d59113630080a084ff113413f869b1dc109fe011896d14c2113456c80ad04fe3a64600444d815a2aec55680230d2218e42318a6104fe3a6453b86850d62292419c844c88c7008c4b6444d84760414adf40ad8046)) (q (ReplayFast.packedGroup 6 0x15a42b380170352015c0ef8913046a099406692f520964bca132c03306ee00bc05087c7037215a40a48567002e06a401187930aba015c0ef823511021cfc3cb83930bc615c40b3834104ca4bd48d2426586820e2c07c82650b5d08d601980230f8e251c6e580b9019a059c01987c70046372c1bb82350e5a0bd417b8a5918922a5211ac0b90d5a077c01180330f8e372c1bb87310fc224e43978881005e02842b881672b9218941a088aa83bf00cc1bb802f0142178c01187c7128e372c3ce89691b2a3a1c4f983ff05ae2cac0b382352752101c20886eb0e5a264c361405780660ddc01780a100461f1c4a38dcb028a015c396902c8373052401983770f8e008c01780a10bc615c44a38dcb008e048c0a286d101e1011e0ef80950c3e06e4023938e829300cc1bb802f0142008c3e389471b9605241e08d55181a0c9c13e87530da2051213ec6130ad256120a4c093012e00cc1bb80230f8e251c0a485b904fa45ac8dc89310b6109f604980970042045c9c74149829209e601180330f8e251c1bb802f05de024c0508dcb028a015c133855d03bd015e01983770f8e008c01780a10bc6251c0c389691d0e0b5c8df86eb034a132495c88dd118226842838a1f0c06015a133c03306ee1f1c011802f0142251c3c8818712d23a1c1ff91bf0ae20694aa882378c0201b20d2c601153d061e05085e30ae2244c46d8c610b2e16548df82d10c9a1bb406d80e111560d0c586414980660ddc01780a10bc615c401187c7128e372c09181450da21d3c17d86c6828b178c2b88d950fc625a448988db0b2a46fc16884c30996132406d80e114a225e4552412381723e049798cb709322b4a07ac1a30c4103c636391bd0ea5029e00b856723a901f61098f3e8067008c01987cb0a5200cc3e5802300fa029c1e58be10f2e00bc2dc80a101af18048bd40a780fa00cc13c879d014e07cc0b3811b0b0e16e427d8bd70d4a208c5a880d6814f029c2b78b4314d2046c0a28166814f28cc5338a7314da1b84525898b1a5e178c050811b02ce05143928191166901f60198279046e01f435889db149501f603e80a10bc615c413c8033046e029c4b4891311b621d407a80f10246335c51f41238ae218942bb82df042626148018601095503c62f18571099a29b45338a33149618ac0788f3e81eb178c2b888db099a244c455893506720d0c5338a3314962d74078c2110c21029e13c803308be08dc03e80a707b602842f185710e621f2c4f98d951d0e1b4416b80f501e2048c4c58a6d14ce28cc52586eb0096061c4fa412393e61ab44cc8123067222a43af890f11ae221c7e181490aed03c632080f082930b7c61888e88247268c49a8bf50a762e8207ac07d0142365474382d70da209e42f189f30d5a15c401982370e621f2c31180f12a4a0b7c4cc86250c62268c5518a3f14ae2fd4308853b0a6e280a078c023130a1a542dc8dc8814f02842f185710e62059c8d580a71ac61e946ca898b14da299c5198a4b0822103c37584c900961ff45d090ff10de193c42a9046814f46ac0b3802312d222044558dcd0c4608ec33c91b305bd01f613c8033046e1f2c3ce80230b8600bc08d89850d2a3a2c0b391ab0b720e4c03e83f101e225a4440872b1f86029c6c086231df903c605c91ab21523dac5198a690ade45f2053c0230f961a544c285b900fa3a2c34186851b9242540538021095a0954049960322f218242ec40a78b721f2c2799275233213e423f848924e21e3a03ec6411f2a40cc64e8f4f235a391a019c023006601f43e380a7176216e41d780a1005e190434a8e8b20660f4464e827d272e361c93a40a780fa1f1c39880f504f21e742df902f2a8200bc0a482e7014218942b885e301e21e943a389690992439203ec0f5006609e403e85bf006e029c08d80a10b0a0f3c4998512814f09e401980f500fa00dc2df8995079e24cc017851280fb1e746b789e300fa00bc08d864102ce46ac053887f071206940f9407d8f3a008c050807d0bc60ebc4b48bd90b7213ec46d85571e2103d601982790f3a29b45338a6501ea35bc7b486e10c82048c4f184b304ce059c08d80a1168623b2133c965034b08ec8f8412384f229b43ce80f51ade1b845328a671316047c01b8a691aae34dc08d85ed0bd6059c98594e7253a25bc392860502fa1fac3c2846881eb2994533827914da262c3e380f50b7e40bcaa0802f14de549452580a11f521cb413385e309f6302c3f381231a4503d63e38033004612cc5d886a10b720ebc050802f023640cc3209393193a271c0d283551e5100ce01980f506b240bc9b140f586b200cc2df827901721e743e3902f2a8200bc97a8f8105ce028419c8b58806709e401180f5075e0284017811b0066059c09083d103e638ac3e3879481eb16e407a835885771e3453840f5804603d213cc02305c616e4687827925e209e417180230b72343c01b83cd12da278c27d82bb0142178c1cb932f23563fda13cc02305c616e41e682791c850f3617180230b72343c01b83d3079a127a1e9c2e309f616e40118d0f129e0d641cbc0230c7600c458782930b050b8e15d80a107a616ac1cb82e287a7008c4b683d3075d0e5e15d844c85c702842f1879d0046294c3dd87cb0a5229a41cb82e315650aee01783cd0576046c0b38691004616ac5dd803703e612ca2d5c6390d22) (q (ReplayFast.packedGroup 6 0x9961108693237508de31a8b8a846b1c147ea868f045e4a1210ec5711289080e67494868003002c000840483ff178c4cf85eb1149078e2f685eb17b2267c4788b810f45077e2c887f883771e0c40041b98ace15a43e6821d23b62f240dd81db183e567a0dbca3d07660bf45508569176a064498885df19a60ce44a98aa1173a30546d08d4b157a081c34e942283231b4437a870515822af4313917f0efd061e4ae87eb02fb1fd44528b851072520a0a4c3b7048a1dec5858906804f0edc3bd831512b2257449f88590fd6009c0be818708ca4764235879f114a2bbc41c88d10ac206bc0a44187883649ba0bec6e71f3d009e013802b04e905261db877b12b221644a98bd9062a072c0a282f90235051639987a30283200420c87f482370eec77a411792a62df40438a6a822328f453f83a709060d04067cfe91015033611690e9242a19c496984a500a6393c06740ad8c7a4aba04ec0ef0c7a2d5a039c3c91c6501ae9cd8dd8808f0cbc877403f92a22c244a98dcd047a02da01bcccd100e5682019c7cd0d3a0cbc1529168806329c40718a42805f00e4469402389a6468200cc023006600fc00c80472866044401b803100d61904017809c80d700fc1ac4047807e0064023864106b1011e01780a10bc600c401f803300e63a1c4f9806b07fe0f041e295151656011a039c03f006200bc05085e30ae225a446d80cd1ca901ae01f8031005e028401985e300321da40118e8713e60ffc324864706fa4fcc300917b0b724af2018c019007e18ec1ac4019806600641e087cb006201ac606803f22f600cc00c83c10f9600c4035802f089900c60198019007e01cc56680ad00623c5a056c033181a46fa039c0330032303401f80730142178c056896911b64ae426481a4815b3654370907a80e7006401f803306b200c63e5802f17c2046c0119433078201cc01887ab03b606dc9338c77169901ce21c91db08764e5c28e8d2b01264ca4199403187060dec03992d2803300fc01980310032028401784b106b10066019803f006200dc2dc8019015a25a44b5896f11b630e449f87eb022e28fc0a08fbd1ca905065668a931546178c2b884cd14ae0ed40258c6719fa078c8ec8610822f178c2b8803f022e2a346978a98822f00fc01985710bc603347de84cd022e28e45548a510dc20c541da8aef20be33bc265856111a2476445241178bc6370a066c7e5222102b62f18033007e00c401b801900463a1c4f9951507fe5184595930122d5015e2f185711a5d00c600c80330062015c08f85bf078e027401789330236059c056802f007e00cc1ab8777019a2a4c52b9327073a312490482990da2304a066c6e1019a2a344c98a4f099234dc39285ed0bd6045c20781238fea181440041178582181410886c2819b1b841a0856f080e23cc94e896912c625bc302872502fa244c4448c870fd620041ee911908d2430442182c5042e3c82056ca8f1562294c20382e4813b16fc01983c7007e0284ac985e3089a45ec5478ab1153e266c49986e10992294c6ca8cbb073a25a439286030eb618ac3148589110220143ec859b012b02bc1c54057806200643ce80570142564c2f186010f15015e01f83590062025451b801915262a343708a8f1326046c0b3802f007e1e7439280570322293a04ac11b02ce0d040178031003200fc3ce94f710fe227c88c8057164a28c45988a5280af008c34c91f106c60272018c019007e04445668a45153207fc55b839f023604140b38f5b1a520d04313887f29ee2b6a00cc03f0062015c04a801903fd025601986912586008c04a4057806600c434892c30046015c04ac50b16f5015e018869100661e7401f814124ba2c940118057151e2a7c4cd8a3b14a6326418a88dd1106228c8bb8899061e1c94308880a80af00fc30080a1003300641ac4031807e00bc0188037040500c601f8f1f0f3a00fc0198141005e02840238b250bc615c4325805714ba291455489af15aa012c59380ad10fe54d401892fe80af00bc050879d006600fc0a092f10062059c394840712de1c8c3f58d60806300c427b404783fe18044f5403f8066008c1bb802f014200fc687869b0b720a543009445205900fe01180330f8e251c1bb80cd0ece015c2dc92bd007e045c04a8ce5237100fe01983770f8e015c2dc803f019a1d9c0118947008e025c67285ac808f16e43e380470ace339400b85830229015e01180330f8e251c01f8377005e02846e5879d028a1b44091879300ae09e42ae8753066234fc30b412380660ddc3e380231b96251c01780a1028a1b4406685710bc600fc09186470372099c04b960b0e9e149ca60403f819a00cc1bb802f0142008c3e389471b96303401f86490172051201fc0cd0066008c6aa8377005e02841e08c0d0f8e2f4c3b489471b96275c06a87e30da2061c0ef8969046600fa066c03306ee00bc050857100461f1c4a38dcb0f3a03345e983c11aaa30340a286d1030e25a474383ff03be393406a81492c1e08cc46b837b066e08dc45441df865a09f4995414987fe1f1c63b81db034612543a590de819b052406681b980660ddc2dc802f0142178c2b880230f8e251c6e58b250246051436882672c1606e40b3866517d225a43008881223d06e61a580231b96456c22d82b106621d3a066c14900661f1c0118dcb06ee251c3c981b90aba) (ReplayFast.packedGroup 6 0x295423d847508fa028456280c114d6267c30f861d08a2177c5638e8d12a62f643d089990da22fc43a68abd0d1e0bea08cc62701422b14013877b12a630241e840d1865e0ef424640c185be034456187cd0796009c0508ac506ae117c4cf877b12a625644a8895b17b22304414811907e2341c51e839707b603042ae8aa100a606e452a804b170e141426d84050da216f45e581c50c2604c407c85af2c2110163bd895910b2254c5ec8d5d0f4614e40c789f505a61012060c0a1158a0f2c013877b12a20344561895317b20fc4683839706960f6c51e895910b21f3422f875526561b446ae87a301822af434786f3157e1c9c56040c1831e30241ab899f0872081c16989f5084252d444987590eb618ac314882d0fa2058407e9427018110e60c780a1158a267c5ad865d157e14e434b89f515422954202c2cf1ccd0fc61ff91db0f4615a42be411981422b141e580270ef625444ac885901a22b0c3e6899f06120cb4197832714aa2a8420283f1155e10e451e8119157a113455f92330aa1113634792c30e9a095438391e50eca089221cc0a1158a047c7338105072e081c601834b084e509a202c0d115860cbc02a8327065a028456283cb004e1dec4a887cd0ace15a400b91db00f60754873839702c611545fc43f181a22b0c2cf8aa1065e295418480a1158a0f2c013877b12b2216416f91d5147a046c120880a87a71bac45242df81422b141e580d1158606d43028aaf0352009c3bd895116123f0c694838f0eb629fc11d83d305be005c22982b728b50f4e0508ac5004e1dec4a98c0915821c9c55f877323ca2a841e8cabd0172335216fc3cb01a22b0c3028aaf0ace475451e8097036a009c6948a7f084e0e3c3e683f1157e091452a832f202616f413bc1db1c3903461e5802701422b143918abf0ef6254458483d114fe1164068864108a6115400b82770c0a06d41e9427787961c8c1e8845901a229fc2298455002e09dc51e81dd077e028456280270ef6109c1a5872512b224fc4a98bd9173a267c40594a1052a1ba46ae87a30bbe0b3c169873b05be157455e86192b2a514471185171ef509de0508ac5004e2afc3bd895317b2445c4a8872511c62c244ac893f173a267c1f8880b100202144028b31020a5284467885100720d0c1c7829504961374374827687e31904302810107a72abc1c7877315e90f460508ac50796009c3bd89511612254c5ec899f06820f3e7e183c081a3028456283cb004e1c8c55f877b0e4a256442c893f12a62f645ce835708be29fc58180d10ee62abc96586051002224c46783cf1aba1e8c0c7842100ca0b3c169873b0ade0b7c2b08abd1bde295413a8e6709fa28f42cc83bf03ba03548d843cf81422b141e580270ef62abc39286051002254c5ec8b9d133e0f42068ca7f08be0f2c3918abf08b232c415b8b03084e37cc0508ac5004e1dec392895317b22e744cf83cf0c0a200444980d107a31ba437394a10fe903461ab845914fe0d2c0508ac5004e1dec4a98bd91aba1e8c0c7842105a60b7c55e8c59255a12bc06843cf884e1c8c55f8aaf08b20d2c6f9864116f50f36a7c81cc87972b1c79a8ac10e422b1c6558ac2872f29fc58480a1158a04441a08e0e806b02841d08ac4804f0e5c0508ac507420e9c1d28a91147a29540ee80271586404c33491db157a15a401a402781422b14550877912a630241e58abd09921b84013865c8797028456283a115220e9c51e8397074a29541c9822d015a1c8c55f869321d20f1e02d868287831c944008a14806b295419787cd078229fc1cb835701422b144cf877912a625446048b9d17b21d543a98aa10d2e1b441448035157d0f061cb80a1158a0f041e38abd1bde0e8454843c781422b141e383a714790f1e1cb83c101422b141d08a911542077421390130ef22b0c1bcc9530dc2009c1bc43c5914a2f721e0c0a1158a0e9452a43af8bbe154a1cbc0a1158a0e6c5354377865e511a1b1c93710090d86513834307110d66513824a86ab062c4fa435188020f6c0508ac5075a057c2338465035e0bd43fd890106aa0d44303435581423204562415f88020cec450889f10ea222c1b283dd26d60bdc0d980b102fe057a1a8c0a1158a0eb453f833b0802254c60a836512ba1fac445860508ca119c9b58185138202c47cc43338fb620f2198c0a10efa2b1217ec6310fb10bee55f8953182a2f6419c8bed01422b144a88b090672383c3c1895317b226645ce899f05f6091c45f81ff1e6612fa17dc99f01422b144a88b090672383c3c1895317b226645ce8a2f05cf200445f87fb0fea07fc40f90970f423ccc29d887302190b960508ac505ca028456285eb05f6028456285eb17d229fc29782fd07260ee451e959505ce2af217ec0a1158a17ac5f48a7f06961df44a98b9d05ce1e8471c9117157a1b4429d8ac11586165431d8c5d0ada1d7452a8e2727922afa173c6eb0bd60b9a17dccdb14d50b9e0508ac50f420b9687a896885c7130c32880391151009e37080a1158a30245ec8d65173a081c4cf8b3f0f4613247878cd507fe0b4c2ca93f701aa0d84315862914d628944da8383004e036c54883bf14790b7e0508ac50ef2254c60486e11e422a8215ec3a10ffa272c42489751e610a962cc93f701cd0a5684b86c284fb0ce4843877c84f30d440b7426783e20af2066c3bd0199)))) (q (q (ReplayFast.packedGroup 6 0x26d413a41ff92a62e7455785df1a6203540138ac7023229ac6ec85fb12a22c240ff8229272a36946948a7e84db00cc54880a1158a2abc002877912ba1fac4a98b9d220a009c563811914d6267c44b8a7f0e4a181461541ff8bbe3764698844301aa30f20f1c0a1158a00cc54883a1023229ac0138ac701422b145578033152200144cf877d12a625745ce87eb0e42441456086050f0a11941ff8fc10bbe37645dc81bb8972473208cc0331522028456283ad000a2abc3be8953173a25743f5910512a22c246788f37140e0464a6e88370e4a200208cc0a1158a00cc548800506a229fc0138ac7023214bc91c8aaf075a1df44a98c1512ba1fac19c88f912a22c2467881091e6e2e748828c09061a1c8445f8ac103763f0431d961d1bb106ee4cf8abd0dc6130208cc0a1158a00cc5488005155e0eb43be8953182a25743f5833911f225445848a071e6e2e74882899f114a20e40e5878508d5009e002802700662a440508ac5155e1df44ae87eb23b2254c5ec86050e4a04620c3d3f701ca194c4d441759836323208bcb6d08324062044d0f31dd10016561800514d602246558ac6811300cc54880a1158a0e843be895d0fd62544584895317b2267c50f80890832045c2cf8605212e04640c382f91f49045e0198a9101422b141d08ac30efa254c5ec895d0fd6287c0448419133e2abc0ba82e50fea229447e886b0c0e020ca5c408988ce1e8c23287a5199a07fc4e040059586001408b8ac6800b00cc54884170672028456283a10efa336c71089530bda17ac60a80891ab6163c16a800503c500d60198035152106de270819190021ce44f84119804e02845628aaf133e287c14a411780662a441a8914514fd005620b834f06720052060c7cd1c3e4c4203ec32f051901ae6948fe901fa215a019c0c114d601f40db8ac300d62b1c0c88119006606ec56086f30c76045c4a980bf14fe37cc62686c5137e02341fb835315e219ca0ddc1bb070a01f40db8ac3032204640198a5500d62b1c3e680c114d60284562868f12ee1d343a78569065a01ec2728a7f02c60a1477442058c0a27620ddc0a1158a01ac563807d036e2b0c3e6819102321c540ed84910e8a1b440138d171ab904660358ac7157a2a840dd8119158106ee0608a6b00d62b1c03e81b715862af408b8953017e29fc4ac88590322009c3e681bb189a081415b82b10ace15a42de801700f60c24197874b02c629541fb821304da0c043b282450d3d08166268df3157a02843a6875306120cbc52a86a7042609b4320823b0d8a02341fb876506a612b434641bb818229ac03e81b7158601ac5638aa1022e254c0c88c090f9a1b4470e81db09220cbc8668a54832301ac56381b71586030453581910ad248f453f80bf12a6045a0c8c3ff03221b440358ac7004e02847108ac483230ffc0db8ac300d62b1c01387cd01422b143a984851a2e2bda035c07d036e2b0c3e6806b176a17ec2b4870b0c3a12143a9406b8f9a01ac0c88c2d0e8a37fa0c8c5690f9a473c988874b277501ae3e6806b03221ee20dbc459036e3cd456341b7818229ac08b895317b226647f980c114d6045c4a98951161206dc0dd82d8811b0adc1588205002e145c298808c85b3267c37387e8838b1c9445f41bb81421e0c56241b797b21e8439285eb01422b140608a6b133e06ec3fa417f8a96433a08bc027066101f60508ac5018229ac1cd80c114d60284562807d158e05fc08b8ac30ace0b9c53f81b1817e2eda08bc17f0aba0284562807d158e0304535899f0e621c8c55f833112a625644a8811711822c2453f872105ce16d439285550aca190419c8fc3295e2a844ef8389100a202c2d1864b0b4243ec27f81ef093a20d20bfc1b700fa05fc0d88ac2836f0284562807d158e0304535899f0f9a2b0c198895312a22f6460a8b091fe61c9419c8fc310161c6c14a41b185be2b1a0bfc0a1158a01f456381c5018229ac99586d11aba1dec2ef89511612187419c8fc3295e383c0ee8da5101501f60e2807d02fe2b0c995806b0323385c616417f80fa05fc3e2839682ff1f145da84730bf6187203ec0a1158a030453582d906720b9c53f807d07fe2ed42b48ac316d21dec4a9895111162c246ee8fc30e4a52bc0bf81b11f3901f63e2819105f601f456141918bf6152c3dc407d818229ac19c87c501422b145508191239e1ee42ef877f12a625446048b9d161201f455f8b2f14aa011c0db407d8d1e1a5c55e807d14a90bee398856a85cf114c6cd42d98f8a159c2b28ac3176a0e5a0e2c1c505b20b9c56182fb01422b140e282e71586157418480c114d6267c56383390ef6254c4ac895117b2305449f8b091fe61c6c39d87251f861b9c36142e785fe030453580a105ce2b1216cc1c50aba11c417f847d01422b140608a6b05b20b9e19785670e961d1452a8017239e115456384e514fd0b6655e830901422b14561877b12b224fc39d86d10dc21c8c2da8ac7157e1ee432086c705b237620e2c47108fa0c240508ac5018229ac4cf81c515860b9c55e83cb158e1b843bd895312b225445ec8c15127e2c2439d89551fe61e0c19c871b1c1e14d436143cb95860e5e390890915810b9e0e28ac305ce2b1c17dc72120b90b9e0e28ac305bf0304535833901422b144cf87250efa254c4a88b9d17b22c247f98999295e3f0c17341c5865e) (ReplayFast.packedGroup 6 0x120b4c1690009147e28f80048bf317e400245d18ba200120b2c165000905ae0b5800482e305c400245d38ba6001228cc519000917de2fb80048beb17d400245f38be600122f8c5f10009148e29180048a2b145400245258a4a001228ec51d00091ca689280048b03160400243858eb60e122a4c029175111de29c87f0858b152423b429b86760a6a020c2c5008108fe006823e8d13192c344438796c20e1a1cac39508fd1c6e1cd8bb28527191c14944c1a25e13022d9d3ed0909017696985b280670174019470f8f9a37c2385c57517ed1bbe781847e875b0eb482946b19fc611ba355d29308fd1aa6a8c841487970f2c24c439f8ee64e32143c3bb191102961cf80a4823b00a408e4133850e04ca081c97302051a9e0158b18887f1f1421f46a5877a5622351c02d16191a860158a248d3f4ccc239469b8ef211fa12fc64704bd0c0e31f83028d33190c94a42b58c7e0ad234ac6411c6d1a461de95808ce3190489b426b84d61212332c6ff1c11198e63e8498835718e40d54651a48e11ca326d52d0911187e486847c8c274f6420a45dd8cc6059a2eccc570931173e63684988b97129496f45c19cea127a2dfc5d9000916e62ee800483fb07f406941618c8205822dac3a7148116ce03d80ed27024e9c119401180223e3a2d5c011140116460088ae68b1300444254587802223aa245c011091516160088afa8b0700442d9457d80223f422b2c0112029156e00895068a9f0044acc453780224df2298c011212114a600895028a270044a9b450b8022312a282c01127fd13ee0088c3a89f300448fa44f7802233ea272c0112689132e008937e897f00449d144b380224cb2258c0111b5512be00889f687b300441ec44ab80221f3a24fc01114bd126600889b2891b004454d448980222b721eac01107a90f5e00883d6890b0044570447f80222b9223ec011155511ce0088ab888e300442e0446f802229d2234c011148d1166008877488a30044354444d80222b5a21cc0110d4510560088ace880b004435543f980221a9a1f8c2910792014a1e8c21f27dd0f2e0168a23133502f62e581b301790f1e28785ca872f00442ad402380461a0a1cacad915a218941a090fa870b18a43158a2084df004492d94cf153501b64a98677067209bc03688f086f300445728adf15a22b8cb06912681970d4c065408d8d8e0234362436b8b2a165c0708b0c86a30d04842401b80362aa2198c8a1218a11ac30183a8861b07e49fe401980721fe2008c01900210bfe18092a107f10bee6028a8e84f3192413c42e584121f5216fce1500f50b6619d8159115654ea162c02900560daa15ec785072a11b418684130d85059e0b38a88851b37ec22d42858c922f5204ac0b3012909fe40d8801201a0be41c7426d9382118441788a5058a3e9a004c341016e002446241ff8c5213a20f1c7590ca231ea0ddc7f9161a205c152419f867e1f620b0c7730d0504b686380b482531dcc32082e71c6238da080c18b1995028636f82d31c4100d636f840f1c4100ce1d6877b12ba1fac4a98c1500c2105468d80e512221d7419e833f18f6332c26484bb03121f442368843062a0862013c3ad0ef625644608953182a2e746049053023100160508ac500662a44002803514d60eb43bd895d0fd625445848953182a2ffc4cf8a130672448c47c8d1b0476040452a8ca901422b140198a91006a29ac1d6877b12b223044a98b9d18120d4453f8027133e1dcc5508119157a11bc95484ef06a6460208cc4c917364fec63d8c4701ba1fc447d4035806a2954080c0a1158a00cc54883b7000a1dec4ae87eb062a009c2cf8238806b001401a8ca8814b071c080812c806b009c3b98aa1006a2b1c0528abd0c72237c34981ab0a9e350c26840a5800a028456283790ef100d600280a1158a009c550877912a630243b98035157a132466e8ac10c8202942ef85fd1bb217ec6238caf045215b43058b1302234a942d640a5800a0284562877912a6302466e8ac11116009c2cf913f014a225c3db8a7f07fe067c0d98faf07c1029600280a1158a1de44a98c0919ba2b044a88b09173a1b4458287ad1e423c3c10380d50e4a1a2c7dc8110806b009c3b9822d0c721a4c1e34027823229ac0138ac7014a2af401a852f211602845628aaf000a1c845608fc10bbe37640dd8a22814b04645358027158e00d4297908b01422b14557959300662a4400286e309961de45118c7b12a625644a885df0a6a0354604893f16122bbc68e86550cba2954560875b040e530c1c1868b072636941c5403581422b140198a91074200d436880a1158a2abc0198a9103c61de44ae87eb12a22c244a98b9d18122af44cf9105014a04a432b8807057904a60508ac5155e00cc548800503c61de4ac9895d0fd6254c5ce910512b62af44cf875b0c5618a439286050ff6201445f8785106620f43ec8a1d025211aa052c0a1158a2abc0198a91000a078c3bc9593006a1b444ae87eb12a62e748828959127e30244ad8abd133e0c54577846b014a1d6c31586290e4a18143fd8805117e20cc41e87d9143a04a60e580db01fe05843ff40a58cae3354403827e806b00d40508ac5155e00cc548800503c61de44ae87eb12b221644a98b9d157a009c563899f220a09b42ef8dd9177234c416184c3114a20e40ff8a55062a11ac05280db0252)) (q (ReplayFast.packedGroup 6 0x2414898890c920b11bc1cc84690b12244448684730c76162430085f50a462414011491191d22436391844c921716242c8832f0d3a1c3a482c7630ba9240e29186c4920318e465148fd8d7222aa479c07b11db05ac2eb402380464e4c4e188eb8e521b642ea48e98d2616ec4b887731d12093c8b5878691a71b6439488b18a461752457c6190ad6155436548a38b7605ca44dc51d0ba903062208c2d05e20302310c7c51bb2188244cc16b0009224e17383f6911f1f6446948858be60fc21b6c5df06da17ca417c0f30bad169e2d386188f9f172c6b647cba28a059a3cbcc8313f112de010864309de45ac25b46d98be217d403d407d8f9a01f2369c68f12ed0c0e181815712ce1b6423f46b78be217d468591a28d6b4e146d145418f9a05c40ea85d70b021592298c5670c3914160b884cf87ee1dac2eb44a78c661ad20abc3030d6e055c36885310da617cc3e4430382ae0c0c29891450da50c0e18185910912055c32584a708fe45143e544a788de0ce424684990dbe1b742828099069e2be443a8f05004a039450643038d6e055c36888770a6211fc3cb83030be217d4417807a86070c0c36881570d6e21dc23f87970a62456c3e78541099e16fc0798227094d1f3e3e784888aa71a3c34343038da2055c35b887708fe1e5c298834b110a223c1fa813307f64544181816b01e601ec28c8569099e154a447c8850da2055c35b887708fe1e5c298834b00223ba46b681f9061a05ac443d34101e5221636881570d6e21dc23f87970a6220be244822f105d21de2f988968d6f12243e581570d6e451423f48739796005a437c1d512ed1ade35b86d98f2e1f3405c848909321b44008868f12ee1d3c3a681a9065a15a44ec807b02f6239235bc6b70bc612243cb80b90ae21264368848d073a00446b684b9046a23940c2ca1f083625a42d488db030a166a35bc797017215c40ab848909321b4434e860108e60044357863903560c94651846f002e281424681818d3a1f3419781d5185e42c20abc4890d6e11fc36e86df0916059c24c81810bc6055c779841111ca08d639584e683031adc23f853117fa08d4245816709121b4436c80110d1e25dc35781a909321d7c44886b307ca0f740c089d911c9216e8ed856923a9212e0b285be8db315bc23986b708fe14c45fe82350da21b643b980108db315bc239856d0f9a1b642dc85d70be217d403d88350b5a182461046d98ade11cc2b687cd0db201dc0ed85f50c3617542dd883524391b6636c919d08de16dc1cf8010907f16dc41f85ac90870e64234483f8b7603e42348399071520d62568fde8db3059c0a9919d263a16c444685bb10ea25f423446b7846a2ff43e6848b02ce122436886b7082a15f43df85710ebe224436d86d909321acc1f283dd030205643dec9d90fe91ade368823517fa004434791ce8d6b18d408e41578ae23c1445586350d6e1ad40ab888e846b12243e582350b2211bc0b384890f7a14c423f864b017e227c23f848d09320264393887500291ef636887c10f7a17cc3d747bd82ce123411a846f0802122c24485710f7a113431688348f7b15c40b3848d046a11bc200848b09121ef441ac8ab1de51ef60b3848d046a11bc200848b091215f435b8fd507ba081ca2f888c846b08d42988cab0da508d6368823517fa129e7748010846b12243e5822d044e08bc246848b02ce12243de823508fe210c9698407094e1ca43578774894f11f42448167091608b411782351086123423f84070dba1b7c1ce849f044e126425380eb106a15bc41f80f901a6054c6ee888d1116236c4408f05113e45dc8828a20908711fc3688d6d0d1e12341ce8499099e25c403d847302f615bc472883f0216276241fc6af06a1129e3688d6d097208b411a847f0d1e12341ce849f045e059c244849908d2012c2538497099e25c403d847302f615bc082870b11ca0d4431a87d0894f08d42348d6d091a0e7424584d1267e208c06a84a7020a20d67138472905f3ba43de482386fa0e0411683d88a8718e43478c330cd50ff62dc85d70a86569a0f8c353002e17340f883fc87e31ca42ea408f865e0fc4047481b82e216e2192c6930c72094419286870ea2172c33547ff8d3a1d3a3f8c32b24f11f9e12391c48bf3180423945f78bf217da3edc37d06f655a418643fd81e60ff23e9c5811c4d1f3e6b687bc8f971c8424245f78bee01ea186cfcf25d60c32329c72709110eae07183ab1a36352c84987f50ca624ac2cc47c98f86526a3e3c90f16ba11f23dfc7b10f5e17dc5da47bd8e4e11323ddc6451cb91eae1ee83e51676056445f479b953230fc54b4799956e2ad436a8aba8da7122424286d308291bbe3778a488f2f122436a84848f2b101c3cf848d1532362c5494793883222923c8cda90ef11e3e6f980ca8f1704243ea4777a4e619842c447758ae24284743439d87420e7424f476f879212540d0814a8ecf307c8f2447783b217d430c431d951e15bc87d405f80be11da18bc31706391a263568688817b1d7405e47538eb61dba1b7c75b06dd154627085508e9715c4b07474780f249a2046c28501191d163b290108d333fec65346958ee61a622ffc7730d29176e03a90368b87170c2ff401d8b8600720bbc5c302ed149e2e185268a5b170c29640058bb600122eac5d50009175e2eb80048e734f9c00240f381e6) (q (ReplayFast.packedGroup 6 0x93c14742798442093c13c45358b7645ac45187730f0d0fc60ee82bf05ce0fc4214950a87e3077436c839b0a3a48f4074807a8737457c1f842bf8a46176c8af88d283a33ec432082850d8a148c292851d05ce005c91e80ca837f19044814173837e0ffc2c4835f0b220e4c1bb835f0b2207741cd81d114c616242bd8a770a6a06fc1ff812b08be50b43bc895317b2160c32885bb0b560afc7d882c105ce005c0b9878e8b5736543d085810bbe4f6c2ea861909e23dc22c1c77912a62f6488b8b9d14c60ffc4c59101007627d46ca82c31ece1b6432080e9098f110436241d1898e50b40df839b0af629dc208840f0b12262c1af825d0b22117c2c185eb0f3e1de44ac8725127e1fdc0e8873a8b07131ca1681bf073615ec53b8411081e162429a898b06be1de44a98d8b17b2184c88b8725114a0e4447486508af706fc1ff858902560d7c2c885798f8a43bc3dc83291bb114d61cd8f69098f16240df83ff07260d7c1bb859088ef1b1418f84418a3a01ea1ccc1b3117e202c0ad85c9123622aa0dfc39b088229dc0df8398889f1f142f987b8888350142f685e30bd6177c1af8591073607743ce81bf285a262c3bc895317b21e8c8f587250dd222941c886510b76160430c85d50a3a3b3a1c8c605117d06fe2c4835f0b220e4c19794470736262c1af85910eee1f340ee80c114ee330c3d187a50bbe14f42f6853105ce46ac531877912a6222c6ee83dd1f5a06cc17b86c282570d7c2c4859107261b440df832f00e604ac1cd8a770cbe511a1bfc6550cba18ac16986a0825716442c4835f037e01cc1c9832f0f9a07743309447120a3d4c095844f029714c4173412b86be0e4c2c885890296184c0df846f06720dfc1978073288e1f3448283910b7611cc7a981dd08fe11f42158167017e21fc45e861d0aba1cfc09591c90092113428084db0d0e08ec2d191c487230cbca238f5303ba1d0a1bfc14b0a6d0da63b98aed008616c2039c32f185a1f0c039435fa4e6210c23742c189e217fc9ed824f22d506fe160814b0b1216440df81dd0b760da422041bf86be06fc23f82c10b7616440ee87590ada052c0df84850c2614dc2b88cbb0bbe18642ea855512150d7e160814b037e184c2c4859103ba16ec220835f06d31c0c1b4435f88fa121423f84e51a5e1dcc2ef85e30b0216b430c84f112150c5e08581090b090b060df8473090a1c943028591037e117c2c4825d0296184c237847305820ce424286d1100222fc434835f06fe15bc4208b33127e195c39d8215062d0dfe08f825d10021fbc0268805109e22fc239847d0932246c86b81090a6e230c1c8435f8b2206fc0a5847d08de0ce424284990c261b442c4855f03ba1f1448283690b0614dc822857d12362c1406e817b06fe085445242c188fa0ce424284990da211fc3918477161218143928805117e213c160835f041a1e8c1258969098e22ac2bc857b0b09131e48d810907210b06242880110d222fc23f847d09321b4429b82c10cba107420f8c09062e229449d855f0e7511de48789630f460d7c790444183ba1c4c3e289050e2e152c31040e982d62f9c0d3872901d2149400241bf837e0e6c1ccc5911e6a3d9a1b4cdd90f8a18846ed854b00f506fe30f8779285a16241cd872514ee262c0a586130da209742c8845f12a625646048bd9127e1e843d1818f037e1cec368839b285a29dc0a5895317b21e8c3d08c090b22184c60e81d18a6a15740c785df03ba262c22f89f506d218620dfc2cf0fee0c5c69284c710d618ac9a1865c829716240e8839b02961bcc7b48693285a1bec53b927321321bf44c584410da206fc3bc89530b762f6453487a11b2a18142ef8719078223b4531436994ee262c3bc89530b762f64534829f8c0a0f020dfc39b14ee49cc2b5877912a62f646ca8476829716240e8839b24e61104368859107263d9c9b187050e2a29dc14f877703ae1a740df8767234e1d8c3b98b4f09e629a4300955b0296068c2ea41bf838206fc0a580d503461f8c38c85d6853f0e4c2c8858908820744939839b1ece16ac14f87770b210a7e382832f05ce46ac531944714ee1b441ff87a312d2258c2dd888914d20f742b788fc83a311042c4859108de0ce41cc81d10e0a1bcc23f85ab08d21264368866105ce059c854934f0f6a25a40d9829f053a22fc35c893d11550746242846f073211a4220858903a2005c3908369213212221b4c723089a1a4c4748ffb04a211cc3b186870c0240142fa85d483a311bc1cc84690b220774488847f090a0ce422086d10b1209740d4836903a20ffc3d189691102245437e9099247a065c0b387b50e4a1c8c40281c3109e03e48638390922b245424241d1890a074484c89158e4216aa0e8c591072611bc1cc846903ba16242208485122211fc1b489150b7649fc0e849158e46113423986010bea05942eb81a703861ca409a826486d306a419c86d105ce059c20690a9269e1ed44b487210e4a1c8c43a84890ff622fc226909910662184474817b179e11cc1b486011de1244637d8bfc9217152c2b5490586520bac87744418b221624220839b12ce29dc48586d1122216ac3bc89531ed22f6434987a11b2a177c291890492231104485872128591106485844121322ff2482c5d50e333b1c39444418b22242c242858900ee01d44b3871880e7110403947198e32) (ReplayFast.packedGroup 6 0x3c8466a8bcf0eb63f8448d42bd8be61eda15ac5e521a5061e00d81870e420ad455492f10ee61cac2cf84850ef2254c4ac895111822c249788639150e09ac4ce83411f8631bc11d800909b63a245148f42856b2adc98b84850e5609ac3be895312a22c241c88a87135e09ac1a0838b213e58143c541878e42006c3ce8485153226bc5548a87159a1de4264862712a64ba4604888b040e4b9468e86db0d661cac0c382b50ae2139c9fb87f4856b167c2f985811016175c0d481b326424dac1f083e51ece0ffc19b8380830f26bc2428911262e13dc9fb88fa8037006c5fe41438be6009e2c085d48037050c00d82e913562a5c553877912a625745ce87eb004e2b2c15a85711bbe180c392818714e2164401987fb100a1e14af1883d082611b40e593fb139e12ec0cf402785d2006c553877912a630546048a9713561e7415e8a7100660eb40138ddf0c061fa215ec2e9154e1de44a98c09057a15c4878938b0bbe035444b8fb90da2081c79042b58be6160415a85d707ce05ac92142e98e42006a15acd4d0be6160426787b70baa175c91c843707d60fb49c281710a2a14647138017105e18fc15a84511b450af61a58433028617cc2c088770baa175c2a2830d0e2e1d1c174956906f616ec2a5401b8286006c15e8a73155216443be860312ba1fac4a98c1515b6377c4d78a990672276447c8d1b0fe90af600d857115b60af43bc8953173a061e38892f1112e2f8c1a5843323024aa40928227030d0af65548acd09924e2c9dc92e880372b6c54c879d0be616042eb816b057a29cc2c8801b17c61edc1f58e2725e1006e554877d12a630545ce8c0915b626bc56684c90c4e35d489d8d1d13da006ca6b88fa857b2aa443b830d0da22b343bc84c91681050e5fe877912ba1fac4a88b0912b223044a98b9d02861e6c3d68a71154e2ad430287250ff620f454b8605006626aca578a070b46537482b82bc8f5b1de4390879a899f2f8c3d6816b099d1e6e0a18adb156e4c5c4a88605135e29cc58489532bea0ce438d909f02125814166414382864bc2186c93110ed050e0a1891106191c466ec836d045e4e92186c34b086621dc3888be302d60fbc18692a9024a061e1bd80ef07b1050e3ce8bfd02862ff43bc895318120aec78c81870ae2006c3008f1280371de44a98c09102a43ec00d8c7f06ba4e2a0c3c77912a6302415d8591182a061c3ad862728062a5c5538adb0066009a0c3c77912a6305460488150f36006c63f84c900560b5497384f70ade14f40c388fa902b4b943908cd5154d050e0a189110be515ae63b956920dd050e3bc895d0fd625444a98b9d06ae3c640a187590eb63c4c3138a97154e4e2c3268b090716383c88283911662042440a41438ef23c6421987b70da2254c604834b0cae081c488837b1f72050c2a5cd9908661edc1a58943027a18642a5856b0aaa1c5c04b8885055a116a4a1d16118ee20be394882e8287050c238493d90fe222c92a419f867a067a0acc15926d515663ee88108a4f156429347bb8ee64f6c2d884ef0f765382323c6470a361b1249dc697049e1a1a499c601277d230e3008a8f14fa3c4c20091e90b92230a498c16b17c5247e1a487d4922b079c35048fd88ca119c0e388fc85171dcc145401d855a4564099801c922318044824177804241bc0bb80931c2604ca28fc51f0ba924168648ab492070e74a10848c91fb07243c248ed948600c41d98b8e8bf732dc23e44358e4e11346ec870d0bf61f0421a86390d1e2fea21ac435091617cc2b886ad060610542be88a9121e055423e44359bb21c343e0843491a7105435683030c5a14dc82248c392860f7c53e42eb8f5e1ecc17585d50bae2d1c5b248438606122423e84150a6e44a40aa419d8ace00841a98e630572067421590770c3920760108e6316a601dc29347f78c7619244dd47878bc6333c3a540f580f608941be847101e91da60ed847b2b051b2e2f886d923b60cb437c94db0929162628e86cc89eb0dec3b4876b0ce64e142ea435f811a2c0a178c427037e3ec4173801702e22fe20b9c16b0f1e398c079412b82e6164417883930b120d7c1bb81dd0afe1984060847f08de052c91e8167017e22f4095847d0f9a13d42398731023e0974431844d0c27138439686050321052e3e685f102964b122bfc1730bf213d62c4859105e20cbc0b9846f067204ac1af83930f0e028c23f867f089a07741bb87cd0b760ffc3da8613265615a42b3923d02ce02fc43f857f0f1e160427a861b107e1b642fa91628aff189423781670b3e0ce408f857f0d9622342b888aa8d9711bc0b380bf10fe1264265948d02b20a64365872d0a4e201424b881d10ae04348e2457f8afe056c62847b58f9a36223c7c5250c8e1b123c3c2f1025616242c8867f02e600423bbc7690c8e03cc1fd42f1873216442c4835f025615e43e282f10f5d1c4e28e86c48ca30ac49ea82e70ba251aa30fc52305cd160e31c8d72873305cc23f848508de0ce424c812b06be16242c88bfd0e461c9422685830c261b84328861f0b3e16ec160871302ce4f949a7839912d11c4e2dd82851f6245aca9c461f88fe190424286e10c3d194623f84850dc219043b9861f8d8e11cc14c860103a2187a310c5bb2a71187e3da81668b07190434986c5270a1904335457b8c721c649a685d4851f17b445242218442)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x93c10f85ff0702455c485819b0b4e12c20fcc5f30b02050c0fc828b0bae14940b48b04873b006c33b817b0066105429b848508fa123428c8371015f11bc2b884990afe0ce405790450ebe22b44558ba10dca1b8c301887b175e17941d5878506c71c9419840af867215c43158629073a2c241b187250c0633c44d880af0b090e76314862b0ae2235c44e88710b321acc47c811c86c72c24392860306c6448a1b8c7730c820e72174cc09173a23c41408b5c82f700cc242890d006611cc30080330036121429b841508e6168c0b3817b08de001c27c83710dc61b9423985a302ce12342378401067615bc24c879d20fa0ba407288fb17410dc623985a302ce11bc19d856f208a13e4174c47d08e6168c0b3848d08de100419d856f20fa0394314862b02ce11bc200849902562cb41b88f45121e235c45d87d11a6a017c5cc417b8c8205ec2228443098d05ee2f9847d090a14dc20a84730b461e7415e94c30da205ec1748167093e1c9424683150ade122c48190450c5618a418b86051a52071443f888311ea2d7c49f82db0bdd0ba612e856f091a122c822862b06e2243c44e8f21040e0ba4345826f100d0dc6314862b02ce2c243028725100a0c5c42790d723890ba612e8357042e211430281c485b7157c29e873a83f317cc0a1851d298900ce00d8033151a0ba431d86fb1e3e1b14363938500260b6c0fc8dd907ce3f043008231151d0ba65498a990ef22544584895311162e74174872506e229e4264899306820f7c35985710c060fae87893f71002171460c87f487bf0d0454785f31016050c0d987831f8614941ef8a65284209bc1ff871086e30ba45478a990ef2254458489931e3e1c9432087732c3a0e741b88a650ae21e0caea94af271622fc057891a85d3132454c877912a6222c60489930d5a15bc300938b27ee181478f8725038a200443085190cde0ba453c43719bb216040a185d70a3a05ac03d40338826006c019863b0df61c8c36286c7270a004c335820705b607e46ec8fc107d610dc1188a8308a21de411689531ed230546704231a302160c1b88230886f0ffc44b83e92302369c7b443eb8df618ec36386c5270a004c16d8dd91f820ffc0fc87230ef225743f58eab07ce1804559858314a50f9e31d86fb0f1e131c39481ff82d2175a019c41300360f9c0ff877912a22c241d0803309ee2a040da8d288067104c00d83e703fe2a8c0e2877912ba1fac4a88b0912a61c8c56487730c82268c2cf872500662a0440580091bbe0faa019c77912ba1fac4a98c151346587421b8ddf073a29b449a803311f222921ced46108f247bc8b541ff8ef218fc4a884f70c06050c292851d0be62c240da839d03fe34a453d439d84de0e74095908b0e234b4ca5d41ff92a206bc4ae87eb12b620a458489591182254c604859f0e461c5c23581ff116a22cc38841ff8e6e1cd48f181ff19a91c5e2cf80031f1602dc4c747118fde25743f589591182254c5ce8c09296e132439b8735062a141c66a8f0f009a036c48d45618cde1582359c5711db515862b087850e7518fe3928805109e071440087230d660e842cf877b0c7e254c4a88a7b154a2c241a08773101615c426746b387421c94402884f100207142cf87230ef6254c4a8895d18122c243f5863f132e2a9432087732c3a376421b8571099e1d6c01c84c317e518fe3bd895d0fd6254c5ce8c090992202c2b88b6f1bbe4fdc452866f100e3c821f3c01b07ce104a28ac4c921e2141c9fb855f0bdd0f9e3bc895d0fd6254458489591182254c5ce863f039e071428a89a315022a8c558834107420f9c1c541cf874218140e745158ef225743f589511612254c5ce8c090e4a0714402884f0a2a29ec54f83411c0a0e846e6922b220a286486b463f8e4618fc56485a3156118fe391863f0c06181428c8ab28c7f1de44ae87eb12a22c244a98b9d18121c9439181c50a2a2a7c55285a38c021466320961d086d14561d088010a2a1324400899b101615c46ef93f70f0a22945cc866f08ca43e41bf45158cc615bc882938b0cde025448d8cd4898f2c1426344cf871223c4a3890d704ba101221bc5f30a321474292923900f620bc0b58be68827006c28a8a8708261beca06863b0ef2254c60a86c70d8a4e14009820705b607e46708dd914e63f0411694c506e2114428e918120f5104e28a8a8700361ab43ce8aa90ef225444ae87eb1612254c6048acd04d634a421b8413036a167c26745158a2a006a28ccb531109145613585190a29152e37d85f3057a0e6c28e92388a3318ec37d961d0d8a37649c28fc1112e004c1ff918914e51456356879d086e167c5668aa90efa25743f589511612254c60486ad0f3a104c26784f78c0617cc2c081430bae14740b592392985104e5668aa905ea383c862875b0eba104c87844cf89921df44ae87eb12a6302404289e5125e466c01b86f11bbe202a21bcaa9159a13243be895d0fd625445848953173a302455b91051772104c3ad862507d9104e5668aa9135e31fc97294b5100e282a1f6cf3107c3383c4f241878eb60ce41a194b5181d006e00d8187154e2b6c54284890ef2254454b872512ba1fac58489591182254c5ce89ab0c9a34a41a08fc3117e0f9c1f08009098a0fae59d88fc87cf44142d1905714390f86392880b117e15c46ef93f714390c3648d90fa85d3) (ReplayFast.packedGroup 6 0x69680285d481e304bc095877f12a6302415d80f1034a04bc095877f12a6302415d82c123563c643bf895300261f1488382eb07fe2ed42b68da716d214bc7fa90fb042a02ba160c0130f8a4642078cacd15b64c5c07841a58ef2254c3008c0925ba2ad2097c0131e6a15842ef85f31e3215c487881a4803b17f40098f350f8a007416040ff80960a1c09781cd01fe0cca2b0d2450025155e5668adb0c4e3dfa2a5c96700250bf631782fd11e1146608e81e306cd13e632087450d061a143b684f10602465a1e3c34b07b21f6a0aec571173a1654261859716de1acc47788f10682132c41888cb02ba0f1a27bc6a11416568211fc23f041631fa265c75d1f0a00e2224cb0907c1111611d84338ee647921aecc09039e35d45ce8627227624ac478833f0d4616641ae92e8884b109423344138c4e1b6c1088656839f34740e743df8db6201c32b439d805a00a4015916d13150d462ec898a85bb2fbc4cd4107820e200212fc25f002d0b665ce8c091e1e335404a87590eb6246c42684ce858310cc3d8429d898a12ec3cb87f485030cfc35182810cb1092610985710c4e1dfc8e98953067a0cfc6048b9d1aea196409386a2839f35d43fa41278ae217949d6409b8d720f72036c5631fcd00962648e848027004c0368025013632ac237833902561ab4246841507be1134312914502ce10040e7857111561d7c7398351024e0b64446887b0492132c1ee86011b5e056c0868bcf10ca207a012c06d00261f0424484351ce201b42448013004a11341ce848b053a11cc263857111a50a76245856f11a5009603684150afa122424680130cee0e74245802508e60b7424484150606392c23e40258916059c2b788f111521d7c43f887111221804655846f0256100467891231df6274c9b583dd004a3e7414e89371061026e37a863b013501b6009806d098e0b04655812b0d5a1cc48a291ab082604ac5b5441396120dc41c583890cf619e42b8838687bf1bd4320809b8d8e1f0404d8de312110dc6584860307c10b062099367002611241ef870500da104c263839d0b3e0b043be895306e2111460a86230d3a19b48b38eb526c511164a98951088a2c243ad860307160e247079167178200240f788052a6203f431987d88893104c009806d098e0e74160812b25ea1122263c7c1096317cc23cc58105d511263be844592a615c4a7a916688270e7403680130ee6104c1ef8cab23561df4221c951086f2c24413838888270b74655812b0efa46ac09587730cee1cc44a88b091f86383c4f28413152629e453285712611104e1d0867712a625444ae888b16121fac30184130eb60e2c7078c1113ca189c35c8a811546377c3d54413874215c44788341150a29ec540898f0e5613246ef8c7f117e4fdc40388a485bb1dcc3e08cab0be616040a185d7082620d416e93da8827375c62f437192a615c49d9936285bb16dc2dd8f8281e3189c9d9406d80261f041b886f500da18ec5ba87af1bb20b74363406d80260dc4655812b01e21df41ce80131956254c60a812b2356500c0e784b50c022acc2b8806c839f1f042f9809a81e3004c1b88cab02561ab4398867701e21df48d5812b12a22c240e783ed151d073e8d5812b039e0f82078c6410dea1f047d8831f1bb21ee491c856921661a5c078437180260dc41efccab02550dc61b88013228a1df44a98c1511164d9c8b38cab12660f7c9b1437180260dc438287c10d1e18e44a48d6c87d3178408e43e7872604ac90a8902875705c42eb4371858204ac3be8953111630541d58371073a4d8c8b3893307bf100440143ab858204ac3be895112a6222c009839d23560eac2f989511612254c09587c10f661ebc175873d0ada1d8ca3843ab918612d21ced14500250dc654b8a93151e502c53242c19956004a15ec57119ed0a2e2c085ac83f32a1c4d7899d06823f0c0fc423188d627ec23341f9939223c20e9c881091622ac1c5862b0c520c5a0cdc1ef049505fe68d8ba3220905ee29d853d1a6905de26182cc815f18a408e40338c0223ea00ec433069637642f99219003a05dc075856a8037233c2b040138066139400d80af006605ec0bf940d0d2612cc31d86fb25c61bec009914b239a08c46ec8fc082ff0dc40cd938502fd066e31d86fb0d9a176c8af8dd923020fa47e0417f8c761bec00985831a3d05ee00d80af00661234239863b0df612140bd940d0d2612cc24f83150c02059c2f982bd298a0ffc2c482991f9105ee300854a815f00cc272817b0066105429b848508fa123433b8773073a059c0bf846f015e100419d85f30b02175c0a9936b111a222c43a87d708d216ec2ab41118ee61dac088417f873a05ec01984150a6e121423e801b033607e40b387730c821234245828b0f6e53141ff844302fe240c1d5417f8ee60eac13785bb05821dcc32086c70c8e05fc7a792d30d1a1db490081d30b4d0eae32086c705323d3c1ee868d111a222c26d887d113e13fc39b8464851715c42ef8dd90b2a2e8446b862b0c52229c39286030b0a270c0ad8c428337006c0bd81f9073a00cc3818b050e023764222857102ce1dcc3208677082a14dc242847d091a1264245819b080a127c48183150e4a1124198888104f73fbc342419b8ee619040cd92d309de09ec34684b10d1608ec1c180d50b322e741378c3483371dcc320876d22d6)) (q (ReplayFast.packedGroup 6 0xbec0f1922a820f28ec84b810680e71f34095877d12a62f64818899912a22c245ce8c0906a201cc43186d11e1e1e8454f85eb020f0e149e9401d80264f0c0098a4901c6004c9c58aac801f19dc007812b146629a4160810518ea1df426d8951096a2c242418a63003a04845328c910476241a00ec641063e1b643e681d104ee1592007c00f0256041c05c812b1c420d443be841d083e254c5ec89f30bd61fd400e829b947e2ac413ec10504f9007600e8a43281628ea00ec77d12a630545ce80e3212624ac2cc836f0039041e009923727861b32007c013025629dc4c58a6d1ed629c45198a690582041c05c8105212e43b422f8e210efa48ac63a895306820d141a18c09124e27d466a82c9001e1aea124ca1314f1041e00985910efa256c414937512a62f6453b8a6514da29c45348dfd017718145b640af82e2150483886d880e7004c6ea87a9085a1de44ad882926ea256442c895317b22e7405185772062016459a82130fea181479e8800803b2bcc876833d067e1a8a009c01312ce007405780130f8a18fc03940af995601ca00ec07319560072039c0131e6a17640098f35015e10542be843508de15c4039849f0f96084c8f487c6815f10d403980af14ae296c1998a4a815f04ac0578a6d159624d405d9145150103ee173801703aa123a05dc9a31546450431a86330efe254c4a88b9d182a02ec58481271dae13146e68d290ff21fd412081070fb102be8a2812b235603ec5388a85042615c43bd8953173a305489d8e810d663b5c057836681f704ac12482bd14c5000619d80e30ae239243bf85e50bc2254c4ad8b9d182a3ae441485991dae0d9c49286a71072413400080fb039a41aa060c543193e35b205dc571173a305484f8eb90b32165476b83e8814755341098fda80e7152c15d914505760304655812b00e60c3405191ab05d6266c5588ab514fa3c4c5348a3b0efe254c4a88c1511e22c246758d291fd215c405d888b1812347489d857305350bae30082ea8183004c3e180c085d710d415d40a380260aec3e1807308e6028c2be856f05d611342fe853708de0ce44568baf17d611a4060c1dd0182011a175c2bb0026028c32942bb8a96007418684850576113438f8488857700742fe846f067201cc239830d060615f4153c4150a6e4f8a039c5f3054e152c03942a780261f0c21e8c07179101ce2f982a70026077403983c90b7610fc7729310854f0bac2f9830d00224bd4263812b0efe254c6048571054e23c436882bb12690a9e5ce80130ae223c449a91ab0f92177c1b6859509920a9a21ac0130f861efc3868c2d0bee323a175c5f300261ae4175812b0cb21f0c21a89a3159628fc49a8a6d01c64514540867906da11e42f980130ae2077e0ef86970ebe39cc43d866c83bf097431a81de886b0bac2f986b9002619643e1825d086a12c235cc01300e619fa248c2e7092119e634b88d711c22c2443d8dcd0cdb400c11d866c83bf15c43bf8e4912a617942f08c152006453416981de886b04ac2b884350cf21ae453386cd86722bca35cc57102561dfc264895318122e7484f8d1d16de1654aea85e5181d19e6aea8a70886b3dac3138aa7099223b2175c5f30cb2105429b857d002617cc32c8489086a0c0c23787c302560ce48a181670cb615b42b882ea8cb71a5c4208e73166608ec32d866d840e023a32cc0130f861bd4431463fa23a2ff22fec0130f8a2c1a2f9c0131e6a176600e8bfc83af0efc0eb80ef02a1171631a829a8b830ecc79545b38c76194429185da8b5b20144e2880a89f31dcc27c45a78b02160a0bcc77b12a22c243c183390e4a254c60a8b9d18121acc093857102f1168e2ef85d68b2f1c8c2da412d8e46373469483410259160e45885d702e2005a2bfcacb154e00c478745799502335453d4561900a289c49b452f9f0616e2227c91b0ca910b6a4585c08337201445f87d9114a17847b9401d8026259c00e412f825e166200ec30d0039001e003819b1b99073e5198a4b1322299a0a1c4c9271604be5cc80dd13b903c60c788fa803b4bc478c812f003a04ac3be8953173a30241a880f1039e1d740a1857102124d5a0a1c5710285073e097801d02561df44a88b0912a603c421691ab288229c43c181ce885b0074097812b0efa254c5ce8c0901e2050c3598f67024e04ac3be89511612254c60a8c0906a20ce43c1872502f343ec45f8801100a246c5cc82e31fe1050e009842d0f8a17cc0a1844f0e421b442a28aa71e1e3bbc018401d9e320074297812f01e21de44a98951161215c42978603002610f40e783930ac2189c1d283a714b6290c0bc85788ac32e746048013087a23c419b8b3906f6177c10394b127e9073e3b9943d0e4a20144278341099d04be4d78acd15b615840958a73067204bc2b98aa90efe13244a98c09173a305489d8d1d1aea24ac4f6811d039e063c2d9412f825e2b322b0c0130f8a14bc2b8801d150e33dc5838a5c803b004c3e2801d232114be00985f324890b062b78a68825f189c554877f09920ba44a940f181e217cc09780131e6a3c2c095852f06a20b02297ca7315b60cce31395d4861b3cd400942c18ae21c943be89511612254c60a84b506721e0c87d88bf123603740f18ff082131df44a8872516123f0c694880b038a04242d0830c81e3004c79a80f085771d6c19c8edd0ca9) (q (ReplayFast.packedGroup 6 0x2cfc72493fb21f612ec19e833f033e1f443fc841d00823882051c01315a22a8c3bc8bff1592268c55880a31526164404c40a380262b442b7877912a6256449084e103da028c51f8601017e2a043e681dd02521984023814b247904a64d187790aa2295a081c3ff01f5028e3bc856f12a2238c9e293fb09761cb408140638e62003c024812900c61de4312895318123104051812b2275018e4d38aa509921de403189530eb218ac3148c09173a2f649c5828920620472094c0130e6226dc556960d15b21894031c77918fe254c4ac8213041a08546048b9d05d223043ae8b9b1256018c3f788cf13da3f2c0c789cf009904864a9913b01471de44a98bd9206230243d4949f0fea24ac87d833f0d462c4435f40498026003c3988a77131629b4a928a6f0092167c53384c90ef24d8c8ba895312a21b443758c0917b22c2439680a3023e16ec09f812b024209740948a65143e202c02f8fc282531f340ee80470c360ffc29541218256047c2cf8a4b0d6200fc26d8a630b5e0a143c794e08147004c5378a672a4a29dc3bc89511612254c5ce8a6d099245d43688c7f05aa262c519812b01460974090875d1fd22e0c2f680e11b4104863bc8953181243c447890ed030d028e5198a670242292c1fc87cd1d2e2e1a03fc1290ef1017e35f919b05aa2452024c01314ee262c534877912a62e745ec94a10c0a2e0c376880f2b41003e02f846f001e012429b812b067201fc186849e80ff004c23e85bb08de105423f807f0ada1d646a4840d0f76059a03fc333042626c4aaf862b0c520cda024c01300be11cc2b7846f082a11fc24c800f014611f429b812b06720aec24f8049091a28b404c8a0516e6236c81a8629042a016408e404980261a5c237833908fe1f3419783c90cc2011c387875505ce01fc2ae8167009202fc43f88bd0712140411d84db19210aee009853708fa15bc20a847f13620aec315862906660cde08e86eb1a8a0162199c2130dda10746da42bb802611f420a856f08fe42ec6a4879f054d028e095801300be15f418184730ade11bc20a847f0932003c29b80a3093e0ce45028ba1091a178c3e681dd0cc2011c0a5923d0cb6059a051c01308fa15f4181856f082a11fc10989b1054e0d6c840405f857604ac007805f061a1dfc4a980a312a22c242dd8773023e1cc414d858101e21eec07c91ab0715028e0098c15173a30245688aad2c1a44ec051430d8ee61a5c9c985348147004c53086c913123b8c5ae8f3f1302413c29e82d70239017e15d812b00be028c558909727a618143be895312a22e745ec8c1516125284299871b2bc1028e02f82bb0256003c1a8877d12a62f644cc903117fe254417587cd0146011c43183ff28c9028e3be895317b22664818895116122e7460480a32276016438d82fb14a62a7c10989b11302047217dc60505290bae15e8a13151d0af658490970c0a229438d88be80bf004c15d812b001e047c55d8ad127860ce4556960d0efe2ee44a9895918122e7460a8ff511e223042cc862901ca037402f811d042a413c16b865c8577004c53b8a6d1316003c08f87310ef2254c4a8813f16120aec3b985bb0b0203c43dd80f9025655ca15dc0131612262c08f8a7717b22e746048a690582528402c82bd04ba04ac53384c905761bb41bf87a2857b292c095801314ee2e7402c8a6917b25284584898b023e302453384c905761bb4108865c85772e743fc8385102e21b4152429b8efa0d44094c13f12a503c62c085b080e708143fa401d87920dda007c013001e1dcc00e849908fe1054237846901c601cc320847d02562be45cb848d093e1f3434b939310c625c48b586d1161e156a039c013003a11a420a830308de003c23f847d172e127c24c80e315f2123409584890ee61e1c2ad858100e6177c67c8c291b4101ce19786970f9a17542eb8541190a3c342e680f2803b004c00e812b001e01cc32080f115a228fc49a80e30c6e273c3be8a93081a254c5408b9d02520c7c7578e6d0db216040e7c5d50a4a20ba078c00f00e6190400e812b0ee61cc407881cf13061dfc4a98bff017e04fc5098a350b0228dc0e88b0f2b6a09de29284b6839f19043b980e302560d443be8953173a2f6460a8eaf2062266484985810eda0cdc6a581e315e615d449589ad0fea17ac2ce40f180261dcc524960d155a038c5cb877f14c2254c34b867127262e74819897122d61d2c2ce92870e72168a039c013003a04ac03989a315a22b2c05c877d1c42254c4a8841d083e2f645848e390f061ef2039c01d025601cc05c83510efa38844a9841f18122e741ae857e80e7004c4db8adf246e292419c80e315e615c4556877f12a630245ce8c151a3a35d46d080f122990076009812b001e1dcc3988a7714da1df44a9895912a230245ce88c1161200743208a67051201cc34b939312e23e548b5823b161e21e2039ca67099228cc4c5859f0cee292c0e78e8509b6233c46890cb116608ec2748bcd0ae608449fb88a4803b299c0098a6d14ee02e47b58cd4801f004c095800f08fe1054237846908e6365c24687cd003a01cc24f832f0d2e218c3aa8e1d0a6e159c0ed810720fe059a083c42b092101ce5cb847c803b0ce4239856f08d215f48be400f801e04ac14d8013001e04ac00e83510efa254c4a88bd9182a2c244cc9031020e038c03983392006) (ReplayFast.packedGroup 6 0x3c38081b114f22a0c4c7834f14991c3625e82d904ba142a382ca7911b2293237ac6f526c61bd42b986f50e071df44a980bf22cd1bd600786f514de298c3bd895116121c046d98a4a8e031a74a2a46f5801e1bd4248842d0ef2254458486cd0df71bcc3da46f5801e1ab4325873128aa1a743bd8953173a2f6460a80bf13322dfc5418a7b149a1bd42ef86d90f420b0c5fa897f167d1bd634e86f30c7616042ea93851ad51bbe24884c1067e11e421682d90ce21cb4302894b19c209a44f846cd9b6610d2083c32f0f9a1ffc38a81db0a62041a364c6f312ed1afe3c189d88d7b239435e87f48233178c2b8877d0232332a35cce7f137e3b9a355c6ab085611da358c5e30ae2392409f40318e4e00c2355c5810d55112e3be860512a62f644cc8c150e5a4f4c2998294842705cc22586c70d8a11dc3c782b70a4610ac10946ab82e616e4292852306a6224a1a7c245069d1a9e4c78a8314fa29342a88a7a85bf0c7c16f469b812e16f217fc72506b20e22065c6410ee60bfc34685ff0d2a4a1c17380ca8027004c37745c38026170a344c0130f310e56009839486f3004c1bc467180264f42336c0130d111986009943a8c2b004c30a465b80264c3232cc0132bb918fe00996088c6f004c3a5461f802658322fec013278517de00992368be7004c35545e18026576a2ecc0132169168e00991ae8b1f004c9ad457f802648322bbc0132a35142e009850a8aeb004c34d457380264c1a2adc0132635152e00992ec897f004c25f454380264fa22a0c013262914ae009944e8a33004c84a4501802626da255c0130955131e0098ade88ff004c23f44c180262a7225ec01314ed12de0098a488963004c571449180262b6223cc013157510fe009871c887b004c568443580262982216c01315150f4e37683d2883f215c1c443e18f9a0f821fbc61f00090fa63c184a0848705cc1fb82e70a4616e2045c77b0e5a254c79c862518122f641e5895d0fd6022c0d794ab048608c2045cb830836022c57b43e1a65616f42b482b7247a31321e5c6ed0f460b4c32b43b38ef6254c1d684111aed0eb65ec8a1b073b180c5c1439989ce1fd41b7c41b1aed0db63ae83490c0a25ec3f088bf0c0223343ea851109450d9e19d8bc486bb004c39289b708be0ce47e18da7188a22fc0c588a50f1240921adc01328710cfe0098aac867b1b9c2f38d5c866f0c541b142e9837e3362124c77d06a2254c5ff80bf04910b660098a9d136e2a2c19d840102be252caf8846705ea2e14434831900c2019447c8f9704d9088e29286ce842b1b440e880b880b31a5c02c42138196005a106c115038504be0ed810680b31b448ee40419f860f82007c12b008210540078485025e21fc009847f0dc211bc24c83391f861c9415d88bf041a25a448988db04262294260857500b1084e20e821520a908368189117114904be0098041082a11fc007848508de12645ec91170dc21e844cc8c091aca30545ce821306de04ba08cc14d12a5010608c804114da16440098a9315a2268c0a1c77b17fe284a020c00f023201047b485910ef6254c5ff8c091882048408e905b1e3d047604c8a988083046408e81430b2201020a1c013023204742c88677001e26dc5718a9d0ef6254c4a88c09182a44ec58483ad0e4a0ce489187831a36200404287f510a240ec125411d8256004c53b800f14e61b8408c8a65131625543bd85eb0bda254c4a88bd9161237f439288a5072229a43b982d914cd046600781191caa004c08c811d001e0e64020812180263b8208cc013001e0464568811d0f522b343bc895112a62f647f9911716121c943c195e08233004c0078399001e04743bd8953181230541ce81190082004c3b9837915c6190419c81210b0204243b68a8b06a6149440d934a8233004c007877b12a6302460a839d12b223045ce8041155a583457193c302424fdc174811900ca050a0bcc72505f50486009877d12a62e745b7817915c50476009800f08be29dc4c58a6d14e61b8453387790992362c4a985eb0bda30245ce8bd911161e3466a8f0f1e421e8c315862905a60dfc3fa89f5136a217c39280b105462782051c77b0e4a254c5ec87a312b224fc30282fb10020b3c467822280831df44a98b9d182a2f64818804118120e7405140418eb60102051c1210ef901063ac862b0c52016428c400f80821054007846f08fa14dc19c812b00261134312847f09321cc405185750ae6047419e820d0fb20cfc10a83370bd61fe219fc41f0bda436219ececd16b904760098731093211fc05185730b1e32f437686eb023a44ec1238c34814718941749565050222a48228a17117a17ac48786ed01ba2d7410680a2866f15d449586a30fea16745d2949e866717ac60542bb883e17b407295b08503107c2f680e51f11084e6048b9d17b244ec478903113320a02051c0670fea23543e88563097a137c27f4063883e2bdc0c68b688093178c1e5807e8083004c00787310092018c4d18ad115921de44a88b090146167c020807f0e5a07863c1880a8083004c5688aa30ef2254c05f8a81182a2e743d48ac913461cc4071874b0b0204a40f08e490082177c97a85d702e705ac70e817283c3004c07183b315a2268c9b2841d0fea24ac0f0872715962fd46ae814b8bbe073a094c5eb098a2e4a020c3b30ef2254c60a8b9d0f52)))) (q (q (ReplayFast.packedGroup 6 0x16fa120d49301e107b604181ed006108de24682371ee907b6007868f011e07b423f846f02ce02fc43f8dcd047605fe347817e834b020c23f846f02ce02fc44f840d0676126400780310d1e06942fa871512ee123415d95f11eea27f411bd299170a2f420d2c031010611fc23780bf10fe003c0d28469090637342228472834b020c018847f08de02fc43f800f0d1e023c0f68dcd047605fe0d286868107003c018868f0c7205fc04141ed8d1e1d8c3948cad03d907c6347863902ff05fc049817103da0eac2dc85f50d6907b638c81ec82ff1a3c07f81f1002e08dc0bf85f50db21c54190874f0c1e1d4211bc7630b9a1ca20bfc68f02fd07c63478639012e159c0f6817f05c21b620f6c6390ec6124a0bfc6390bae17540b586b481ff03fc347871902fe005c12883250d0e1c5480285f5113105fe347856702fe1fc436c417f8d1e15ec2eb816b0e2901f63e6868f00fa076c0bf407d8f9a1a3c03e817f8e2a1d343a785691a1501f63e685f5085614c443940478f9a01f491e804681ff1a3c31c87730b02328c4b880ff02e20eac1fe85f50de611da07fc68f0c721d9c0f840838062003c3258731010612f453180ff03da29949858a69097a262c84b877d1c42254c4ae94ab173a2f643f5817f199a2fd20f6ca63001e02240f68a7084270f8c3be417f897a00d4534898b02fd07b653484bd13161df401a8953173a2f640bfd4a102bf1814085c72b052903fe007868f0b3e023c519877d12a22c24067d1ab1c1e033a041c0310cee1cc4041810b01fe14042608479085a0b6420086050676057c4a5846706162e144e089e5106e05fc25b877d12a63054b028daf1efa0b920bfc479023e05fc0e5410b8062020c007868f011e03fc25b84c1085a100470640ff8062020c124408f8b021dcc2dd82128107003c22f808903da020c2808479085a131c2fe833f011e12dc07f84350cf22cb42c785430816102426288fa81ff038c19d8cdf12a6256c7248c152c0a20a47df8fb30c0a03fa047c083001e07b423c8089085a0cfc2fe833b098e140404784350efe254c4a88b9d182a58147408b091df63b5c31a823711f613142cc80dd1a5237343ea810b048222fa11bcd311a6a1314253408f885a0cec0078089098e11e428087cd0d1e192c12e804707fe3d14163887f071234a411d810b011e081c6d78871111247a43198236858f0cec60a888b2c0a427c6d783dd0fba0b1c63543e392a22c242414083976e07b40078089173a2f6405f82dd13322a1453e8e390cce1fd417d808313b107b60f6842d001e1dfc3b989511612209c6e642bd8efa254458487830e36202a0f6c1ed176d084e9ed804301e107b60f68bd9182a38e4333899916fe1fd43be895116121afa0f6c59f001e0224263834f150902263478e7f0de655bc0444031806211fc24c846f089a084c24681ed08e615bc24041ed806207b400781070021084e01881ed001e084c008403183da003c018898b097a29bc1f18a690efa254c4ae8b9d17b21faca508605057a299439690f705290af615e8a6e87c700c40f6800f020e4d8a15ec213236d00c601882bd07c60bac2258479082e131a225c44b0efa254c5ff8b9d05ba284a225ca8f152e105e31693d287c700c417582bd0ae60af4018877d0b3e25743f59367082e1cb4af8880a857b00c415e82eb934e12440a18a94857b003c37981ed057e18ec7ac8017035200c40838731057a140426084790efa254c4ac8951173a2304584872d0fc2235419f867120ae158c27f84bb14110af63be82bd12a62f644cc8b9d05ba2ffc4a881730d3a1c642eb86d905860baa15ec77d12a62ffc5ce82dd1426254c5ec8999173a0b744a88a8f149e2f1c15e41078de605cc31d85810bae17d423b403183da003c10981070062269c2488ad314b20f8c55990970efa254c5ec89990cce01ca1f1c49104262b4c4d3845f07c62a94520877f12a6256c3d48bd9105238e4333844a8063003c0f68213020e00c43be8953173a0b749898727154e154455a42138c761bcc15f82e704250ea62d986d88063117c0f6800f07520f8c08385730efa254c4ad8bd9182a20a44cc937500620ce41b2841d27421c9c5538a430252112e83588a51072257a083c69d020e17d438a86b687c71f340ee91d50b76186c2b485670db248f41738ea8875318ec37986aa83db07b4237844d02ce0b04008800f0de618ec3e68d890d8e1b144df93850ce50d3e05f887f06760b2e7e18e0f10150b0623f80bf113e103419d8499091a0aec4fe95f10752119a0f6c731069e07b43be895312b2257460a88c10fd60b0437784bc85831df44ae87eb12a62f645ce930b1c420b044c58a6f14ca29a4a50872d0e190b0605f86f483db003c0f684bd09220cfc23c842d0ce21dfc4a98959173a305446090571df615cc302842d0a021cb437d88bf086a3b5c45241ed8e621df44a9895912a22e745ec888b11822484471844b131629bc5318a690582299ca50872d212e13843028d710ff622fc3f082fb03da20cc46a840f1f3a158c71084ff059612ec48f83e288971df44a98c15017e2dfc541844b14f91c3666682fa8deb29e44c7814287531cb41d4434f801e192c39886f50e1a4c2c1a7898b14de2994531877d295634844ae8e210bd61fac381cccd013d0d3e39886f50e1a1c0c39886f50e1a) (ReplayFast.packedGroup 6 0x1fcc1e6805081ef00040078a730efa254c05f8a87135e053497880dd879207741f886ff21321b6421580e8818310743d182d51245027e2c0889a81273da4000c12b000102261d684111319020e54a8a8f151a19d4527403195a626ac55a8aa714b615443bf4001800200c43988083023e0222041c601010502262fc829b0349020e2b8847308f229a451d80478bc6351a000c00f008e020c00087730d1e25c404986390d0a3dbc5aa4001801e011c000808301121a3c029809f07aa099404980c10de61c54709816322d625c41a9811501a6068409940c18d1e1dcc31c89710d0a4e4c1a9816d03f6045406980f700ee13446b6409f801e011c018808301121a3c04f846f046e059a04fc7730c721df44a88b090d0a08ec8d5838881131a3c3b986390b76044c29a85af00b607dc8f24083801e1a3c48087730c72005c34185cd12e244e4115800f0d1e18e4041870709a23aca041c00f0d1e1f3c3a84001801e011c347890100621f34041809301120004234847f08de178c75d80e302ce3abc0c088db0d7225a418183d702061e9a000c0310002011a044c1cd013d0006007845f0c961cc4000898b097a299c2f185710efa332c57b895312a2062c5ce8bd9027e165459f87a1139a0b5c14e86110c6a2fd2000c00f0106075404987cd0d1e240400082e70302056c4b886b90a5a0f5c07d83ff085648f42b4946f01121c541d7408995ee414425b4001801e020c22f864b0e62022406e8501085a131c06081cd096e077c000843483bf15c419d81de839b1c1c049868f0ee618e4451853509a2325434293931edd030600780830e621a3c06e8571085a0cec04f84b7176e038c5ce8c150b32463c6a5409f83aa1f343b985bb0182186a041c7cd0d1e24043b98639002e1a0c2e696032272172c75940478062027c2378047091a113424c847f0ae21202023c09f006217e404f844d08de11fc0418031001e011c23480e31d5e235c2b8849906722752023c5710672011c10e88f10912188c3798f59014e11540ad404790fe0ce40238240833f14ec20c8bf482331b446ae409f813e00c408c898b097a29bc5328a670ef6254c5ec872d1d0e377c20c83988233046404f80310a161cc40e68731023e178c66d899300fd046604f82eb013e00c408c877b12a625444ae8c1516121fac396860309ce20dc434819f096e1304301850119e20ce407e862f083d067e260825d0e62047c11883391a36072a08cc731039a1cc408f829a813f020c0188119096a12f44c5845f07b6299c3bd895317b2027c22a815b033d027e25e8a670ef6254c5ec898b08be0f6c04f819f946615c47438d951bbe04be87689cc823300c408c81a5025e047c0d287310535046622f80830062003c32581190352060422a815b025e12dc280833f086a334c071857112a6256c72493fb182a20a42f284bb1f66067c83541cd8efa254c4ad882926ea05365ce814d1d5d056e0ea87cd0b76044c8ea861b038615a40cc85c28233117c0418031001e192c0ad850109220cfc2b8877f12a6256c5ce8c151052049c08c84b701c64fec25d81ed086a41ac0258fb30b8206b40cfc1cd03e2067c41d41ed8d3a1b2491d84c68233029c2b980970231056e0418031013e04be3be895b10524dd44a987310d6104663e6801705ce0c9c097871507c1027e3e685bb03ba029c1938bcb1a320ffc5de408380621cc4041847f093211bc2268167067602fc206887f113e027c2468b730e5a119440384e710d214a418c409f8106059c2378119006217e40ea87cd08fe02fc43f833b089a08dc2dd91d50226090430d8569065e1dbc2e14083810604640d48031013e07b428084bd0922130419d877b12a63054445862f19c20d9c2ec872d03ca056c16641ed813e020c018800f0c961cc410c898b03da29ba10cc1b1013f020c21686f514c5020e018800f0c961cc404f811908be06a4018800f0c96020c19d81b10a0212442b8833f0c021dfc8a0847912a6188c318862d173a131c09386f303e212dc2dd81130b5e02ac36241f18efe256c4148953182a038c9fd8d4b06ca131416988a50ffa20e442481cd20d60862041c731010610b208cc11908de11340b382c1001e11bc23f80bf10fe0cec22682410d3a07c2120cb2f093d08de23f8ebb08d107c63648010834b180423c41198062003c3258731034a04644c584bd14de298c0f6ca650ef634844a9895d2956179c0accbd90fd61c0c6c94119834a00c408c850109221304216833b0ef6254c44585a302b21cb42e4815b05fa20120d2c031001e192c39881a5013f262c25e8a6f14c6299c3bd895317b2377c6ca8e87081e104404f41a58062003c08c8491085a0cec3bf914112a218b458484c70d921a74366411980621cc406ec1b10107263c08c4031801e00c40f8808308de11fc00780310d1e059c19d80bf081a227c0d281a908fa07b42ef85f50e2a090423988c71e8e15bc06e80e5046e11fc0b3840d06761264044830309121e9c4b4896311b63c144558889167e1712120c6d908fe02fc43f84990ee6023c12084690c1618244fe8757065a12320f6c031010611fc2378167017e21fc0f68469034a09242418472849311fc2378167017e21fc206833b0932003c34786390ee6160407189fd06ca123443887cd01120754444861d1bba15a40a9883f2b56)) (q (ReplayFast.packedGroup 6 0x305425884c106724f4c79b8d1b225a448c50c8f37003e19dc3929123162a2012031c029000e130419c801f0ee6000425885010b22003c31c877b12a625644a8895d182a230458487eb1a3623e43c19123038a08ec452868d20b20cfa014c063000e1644007864b003e19dc3bd895312ba30543f580290029024e39280c080c7001c2c880010ef6254c5ec8a99132625445848102803f000400f84e4807f14942ea401f800e000478f801f000e164403180930e46269c0a1401f800e16440318093000226bc663800700020472003c12b000d002e2148e18800f00fc00385f9007e0004061800f000e11f42cf801f093e192c33b848508de126423f845f0e421c942b883390576180c0e28801010a038c41b8969104a22044558389047a20444af800b20d6231200fc007007e17e401f80c3003e003c00087730d262ff44b8816127263fec278928705ce07540b6820c803f001c00780c3000200fc23784b302ce17e423f80bf10fe1a4c31c877304f5001e000803f17fa003c0618007018e48f400f82bf05d20b9c1d48504803f031c91e86ff21321b640ed816b034e03a400f4007807e032423980c30cee0004242846f08fe12cc0b3825d067602fc43f86050e4a02143fd8851106634a4003812d0b424d42064c00f007e11bc23f859f019e0d3c0b340c78be21bf428e839a803f2f9c064801f018e03769758582819f18ec06580790bb61bfc292852305ce04ca065c5810db2027c47940c3807e0004272405181960adc1d8403f825600fc00084b1097a117c028843503e61dec4a88b09018611e43c18725117e0cfc300877b12a62e7419c80cf112a256446080dd00ca05ec88584c50846323428382691b4d03763bd8953173a033c47a895910b2305428088a50bde0c441078bb90f1209d427e8c8c819f44040728b688187000401f84b100a210d43bd89511612254c60a8b9d097a140419c87830e4a033c2b880c3096e19649fd820f0412049c24e819a8187000401f84b100a210d43bd89510e4a12f45848783019e22fc2b8895910b224fc4a98c15173a07cc28081dd0b760cfc6ef8127114a0c44107835d04ea157427e80c3188d0146028800f007e000425884bd0a0219dc12e833901be11e43be922b0c0a254c4a88c1516121c9445f808510a2001c21680f7098e04bc30080dc825f19642f981e9049503de19c96050c6a1f54125959081bf00fc25e8051000212c400783390a020cfc3bd895312a22e7460a8b090f061c9406781271bbe22fc45288e9096e196416989ce819f00fc00084b10ef6254439284bd16121e0c2cf880a807f04ac07b80cf007e000406f898b14e629a45198a4b14ce04a63be895b1052256442c895317b2056c025812918b61e940c4818d050d04a60a686050fd1040624b882e81ef00fc08084b5020203dc080803f000241ea080c1dd00a2003c01f800101be262c5398a690ef6254c5ce8bd90e4a181440094a1142a0bec53182c30dd21b647108f6707fe040206fc0df0ef6254c4a88bd9182a2c24014810282030744074909881bf00fc19c8001156e26bc98b877d0502254c4a893d30c0a2f6460a8b090a66383c14a40cf807e033c06f800114e629a4519877d12a2238c584898b00a2097433b87250c0a0414042880510a2299c26e8039071a092c0f7922a81bf033c01f810100022adc13e8a44819f00fc0678a690c0200040678a73007e003c534877912a21c9430287fb106620144278b0912a6222c12e812d14c603747b340cf807e04040008ab70c020004007877d12a22c240d88a870e36254c5ec8b9d156e26bc06e8adb0cce011ea5082fa807f04ac023803f019e04a4519898b08be1df44a98087067a2f6406f4129825e033e01f804706a21df44a9895912b62f6442c88290252299c5199117019e292c0258a2b038a056c45285ed18b62bda0adc6e906221e8c1698e66819f003c01f877d12a22c242cf81291466033c028877300023d9c7fd81d10b4e1bfc36c414d8dce157c6ae8539170d04061a8877d12a625445848bd9020500fe023845f007e05344c5877b067a254c0438bd90ae2178c6ca8e87020227320a6c03f025f011c07bc5e30ae21dec4a98951173a2f6458484cd020500fe2dd811f00a2003c3b9859f0b020a2c07884ef09e25384a9c80f70ef604a4525803f2316298a094c77b12a63054014895116122f6402381038f06040a07bc3c90d260c8c1104047800229cc07b8129008e2912094c11f053603de000812914e5037e2b88e87025e3652060c33d0d850146028806380020482028c12b00023da407b805102b6053407b8ab300a20ce403180c114b22f1c39281808183014400780f7029a0304000833915664bc439280dd1482334c4a98bd9182a3fcc06f81818c0a425c250416385621b62014c029005631120a6c051029a03dc0adc3390ef60cf4031895312a22f645848ff30e4a0fa20a6c59f00a21dec4a8872516120782099c4290ca237cc41741298b3e0af2081c0e3038903de3918050808f15c402340e39fe6445c4cc88a48183024c028872303622a0a028c00115aa29cc028900b14b90146095825d00022b5422f80f7000229cc4d7877d12a62f644cc8a4512a22c2419c872d0f06030402881290d8501463be895312a22c243c1872d06722f644cc80e312b620a43fd8805107a) (q (ReplayFast.packedGroup 6 0x4be4c78a870257445c0814109a56a0002064cbd9173a178c2b8909f0c221b7c097400f800e2a041e589f480130024248865b0002002400784bf18aa15ca004c009021203244d38a8315aa021c3bd40c982560026084800901922a0c54a8341080e056c569877d1c422ffc779415b8e621ab41b88b6a81930424007816d0336056c000864b18aa1dec0648959130e2164627419ba2ce00044c7816d001204240078c550e0a293453d8951279205243ad875d06860d141c3872d0c062c5a0b6c0010012003c53c83412792293c62a936682b71df44a9895d29562f643f58d9317d21c9c301872d199a14f4af141098212002478f815b134e2a0c4e88ad482b70424095c0091e3e003c3258723150e26bc0644109801204245418a9502b62b4c0958ab315d6425c302872b295600d4250412b8212167c0958b6a82b700040848a8306820024398800f0c961ab462a8a5902b62c241f6812a82b72a5454189a712c62274a6c90271b260c3c0ad4109821205b422c800f0307060c000416d8212003c31d86f3021716042cf872d0f1e1b1c362880b0a3a148c0d4801724920aac36c81ff00f50426004800f0c961c9c5428a9713560322004c00902420004004842d0922003c09d8fc7086901b600081dd077e16ec0a74009801201b406b800f0212066c03b816c82130004084800900da003c0d083bd045a476c0cd810b0bea41a43458b1b036300fc96941a18efa254c4a88b9d17b22c2407b82dd0c0a0f0456a8db314b9066e03692f082170004007807b045e18ec84c92e31dd901b60048109001e192c398810b0ae21df44a98b9d17b20b7430185e3204e365474385950a7601b2085c001001e04ec00481090ef6254c4a88bd908b203dc2e790270216060e31d86f325c6452c394817b8d8a1db429292d2821718140188035021501b620787f513b22fd2004c59f02121dec4a9895117b22c240bd860300da0d047078d2900124bc4400880512e603f43568571142a0bf44f2406d800205ec3bd89591182254c5ec8b9d0b3e0424007864b0e6204ec81385e31d0e36542b8840f099a311c03f853b17ea229439388b511a22a940368a588303000437991db00f608bc19691cd281e4cdc9c284d122c2397c9c0417b8ef625442cf80f7021105deab485d682db18ec84c871280132544584800912a5053627a80008233001c10d90468213003c084877b15064c8c000813b0d4d04264c7845f0ef6254c5ce8bd90212178c7438d950ae20b5c081853b188d04260078a83264600043bd895b1052256442c8a8308be1cc409d8a4d14f61c9c54280e3146a012c396806b848a28ac13940298bbe0462007c00f029a0424035802882b714f45fa415994fa29e450f82fa8213003c084814d892210b421e84790c4a050e1a0877b12a625447bb88f08267321c31283490c0a27fc396872702ee0db2097c40f0f4d0426000800f00d62b245408ab106824f243918a57159a0cbc3e68213147e43bc8ed8601013317c42b484fa80d7003c035831b00d6003c312877b12a630245ce8bd918820f2c39683b3011501ae007806b134e2a0c559860506821df4915810912a2189c224406b801e18943bd895312a230245ce8bd9111631041e5872d00d6022e0238a7c80d703dc3028b83082200543d2400f80d6022c007802995922a4c54089a30191003e035808b001e00a44d380bf152900a6035808b001e167c3bd895312a230245848c410051003e541898f14f2003c3bd8fa90292254ca5581b51705022e2cf808b15922a044d1877b12a625445848029805203da045c59f0116269c541877d12a625445ce8bd90256286c04c8087027d04ae54180f786822c24165408b8c4a1c8c3bd895312b2254479c88c1161203dc0fc877b12a630246208f390766022c05c86d10e5a167c0718053023a0fe44bb81278352202a08ec0010f9a0cbc0dc8cec81ef001c604862517b20f2c6208b9d08be4c94436810301ee35743d185ed13e9040e0038e8706aa3aba07bc00101721b443128a7b099231fc0718a3500a60394526832f03724caa072c20b05e6223c74240e380021f340ee83bf0b761b2c30d40df8bea3872064c7230ef634844a9895d295617ac0ac40bf880e1dec690895312ba52ac2f58bd90fd6286caf88c6508c902662b885e31d5e321c06d836a81171dec4a98c090c4a2f641e589510f46466c20884c30fea35943cb406b892210f4312842d0a02167c3bd895312a22c2439683411b9a3f0c47882470b5900a630183411b9a0024317806a803f0bd4405401583063772007d3251506263c54087310115001e1ab8001825600040148485000e1234237849908fe007c33b800f06722be404c864b10ea220400a889f17b22bfc6608ff30e4a3f0c373818d0d8500a6095802880c7287c0bc4029805200040038a7314ca12f44c5877b12ba1fac39280bf14960c540318a690c0a1fec41e8a67025252aca414063800e00a4532800114e602fc52583150ef61c944ae87eb097a262c2cf94ab23b211ac0d78062817f00040148a73000e29943bd872517fe12f44c580bf14d2030e3028b1f117d02fe00f80290002001c007869314e629943bd872512ba1fac25e898b0b3e1dcca5591d91ff61a649c992870352018e060880a805300a400385910002018c23c877d12ba1fac4a88b0912a6) (ReplayFast.packedGroup 6 0x2c240b2877b12a2082639282fb01ed078600087730b021f4c1cf81e125a616dc292852e83c300043b98581073e16ec145408b80021e7c3bd8953173a117c0078009131e07840df87d3097209dc969401582d2003c004877b12a22c24356816512a6222c5ec8b9d0f4a177c0ff82dd01161c9407b8605100200543fa408b8ef6254c5ce82dd17b21c9404541ff800216040d887d281932aa40648ada83fb1dec4ad882926ea2a1c53d8a4d146a04a453e41fb8dce1b7456d40bf8002077c38a81db0f9a10ec34781e90db24b0c05f819b00aa07e60a3856483c3001c01d8a7c83bf1a3c31c81f882d305a46b38009001e05a434786390da219ac25c85e30ae2311a0b4c0010ef6254c5ec800f00121a3c961819b00aa00740fd8d5d0f46177c1ff87cd017e051c23881df0da6376c38a40bf8d1e18e44b880bf03c216fc0b4871483f70024007868f0c721b440fcc66b270a078634786390cd607a43e686d303aa0784a37807a837f001c3bd8953173a2bdc1aa859c8337000434786390356033411686690d161c52040c23b09b6154a00ec68f03d239fc7738fdd1e9e43cc21988090d0d003e00e877b12a605ec00e80b91aba178c040801d0ef6254c5ec89510336302422f800f081e02e41418d5d031e06fc0ff81fa83e309740e0c00701723c648e0828903e106fe2cf80f6810300740408bb702f702e46048bd90f46374c0bd8407151a0554549417b9502189c2bc4081803a002404085e3003a1dec4a98c0908be2f6400780b90f46103c208828312a22c2400487310cee010407b86051c721ef20a3c0010f9a0efc68381dd064e0cb4298848f002e07040a384fb01de4c1205fc7cd0ee625c4ad385690a8a21bc30e400f81720a0c4f987a3031e2a145408627296a003a00ec17b017e1dec4a98bd9003a06fc0fc41f797220a0a0dfc953173a0b74043907a82f7002405f87730ef6254c5ec801d03f21dec4a88b09003a1ab40b28951161207da0b2c0090cee010454340bf803a0024356877b12a62e742b885e3017e1dec4a88b090e6219dc02040bf94f61f94540401d803a1dec4a98bd902f62e740048641037e059416e80bf14f22a1c53e8a811bfa018a05fc77b12a62e7416e8bd92a2a02fca8487a31b26408c392818f05f62a3a05fc795017e2b3460b8a92817f1b8405f8a9882cb000420287730b0205920dfc01d0ef6254c5ec817b2a2a25445ce8c090d5a002433b825d03260b740df81bda33e07f20c9c5df095616042eb85d525ee187430b85bb293105ee00e877b12a2254c5ec8c090d5a002433b817b03261b4414181bd003a1dec4a98bd903261b44604828312a21ab4004867704ba06fc0fec0070f421e8c0c78a8714f62a0488b81f189920dfa0c9c17b003a1dec4a8895317b22e7435680090cee0b740c981bd837a06fe58480f70c0a0f0402041bd8ef6254c5ce82dd12a22c245ec8c09150e29ec8cf8a7d150215e45269117294243e41c24193800200740bd8009037e1dec4a8895317b219040de81930bbe17c42fa87a10d22467c06a8d2d01ed06f63b187290042093c85b4193801207c40d8800082ef55a434841658e8a1db209cc001077e16ec0ee81bd00d900fe00085810c821dcc09c401d8002002400e81930ef6254c5ec817b03fa1b4470e87a30bea0ffc01f876b02ca0f6423894a30e850596000876b0bea076407781a70702174c69e8e46807f000400e81930ef6254c0048bd902f607f43688e1d0f46115c1ff85f50df200fc1ec81771c9900fe0008e1d0bea22c40ec80ef034e00fc70e8165002e13cc0b482531b8e1d0434341fd800205ec004801d032619040df86c50d8e1e3c8028d3d25a60c043468763018a175c9db86d90aee0abc899838101d60f62062c0010f1e4b4c362851d0d8e070c03d8577055e03141c0417b8002002432087730b0205ecada8277027105ee000817b0011070e3c7816527ba05a20c9c001003a0024320869708ae01740118763022a1b4470e8e210bea0ffc2eb935d032611c43a141158d2e19040118763037e1b14363878f200a24ec64882511e9e005c1958c9d0e721d4430785d680bb1a5c32087730b0205844b8913927264a1c08a87390b62070c30685d6803b07f400e805d0da23874107877f12a62f643d085df08e21f346ed405d800207f4004801d0e62190435686c50d8e1e3c28e90051a7a0c0496991db04121a343b1838101aa55a43bf89511612254c5ce80090cee175c2ef80412a5500760008009077a1a5c19790e123b619fc37c801d00a64aec95b8f4f1c8e149402e41fd801207f410686d11aba00042ef8e1d09f21f340ed873f0c39083e9038000841b000400485810ee605ee320817a80830d0402042098002476c1df838301d603bc38441fd800216043b986410d2e44e49c9903312e24a1c96981150e7207f20ffc40f031e1c840bc8ab483f72b3498b8adb0aae474c64383490d4507e68cf8d9483ef021c6088d2883e703dc30283c1042629120f8c6410e2600041de91db06f600fc10f822900b907be00083bd03da175c2ea956902ca147434841ed80021ca410f8b1a83d3000431c959a83c31b6442541df8f9a07542b241cd842227d20d0c0071d0e178c3d082d70ae229e450f8ccb0fbe019c40c88cd2672039a0cdc77b17b64d1a0b6ca871a422a620adc9af00fd))))) (q (q (q (ReplayFast.packedGroup 6 0xe4c34b832f0f9a04cc097c0010f9a0cbc34b83771c06476a05ac00100060e4c0978e6900aa1f340ee85bb0169050e1d28434825f00040448697065e04bc3e6813380a606e43aa412f80060e4c030411d8002093c84440fd8e62012204ec435077612da044c00100060e4c044942104de03f408e869d18aa08b40568ae92b362d5c326809d07062d5425481970afe175c300923e823b000c1d08a79152a2a4c3128341063903f6000800304de50841c985bb01fa1a7411680ad20da566c04e838316ae15fc0ec874281fb000c1d080032842046412e899301fa2a5208cc3a1098103f654680070ef2254c4458bd9173a302453c8a930c4a2d741448a1b204e2e0c607800d03ca06cc4f040f789820edc21a408f826643ea044c0030112023c066c3a7096d023e0008089085a000c1c983a5086a04ec03085fd072902263988003011e022407b80cd1cd103de0008089011e1f3400183931cd2077402a80d181820dcca2340c180020cb436c81472a7e13ea044c001011e000c09d80c101a216d48fd91550ef2254c6048bd918820222068c0c1011e1cc4066c11f00910306000813b01820334001832f0f9a0e4c02987790372254c6048bd90f460ffc80980d103aa4c7c60f92210ed2081c97a865725e50336029811c81830004047800307260ddc04c91da811f00043e680030726023c73485bb03ba015405ac14f0226029c193849523b60b14772408f80060e4c0308053023a000402981b902760cbc3e6800307261de44a98bd90f421e8c2ef83ff0c3a03440ea931f183e48843b4820725ea4bcc63f8f8080c3000442d8376808f00043e686cb1161010650d8b82806b16e42ea81991cc1003e00083bd0121002600086930199000e001842d0012003c2588041006a06943bd80070e4a180c45f87730c720cfc4ac895112ba2ffc42c88c116121fac6e68d2918de08ec26d8e89086a015411e804709820c541988eab0806407a023c0f90a0201b425b80fd09d63f3201ac04708f21e044a9895111162c2439286050e42373469487fb010a20cc4338034808f00042c087730c720e7c68440418006003c258842d0a02002421e877b12a625444458b090e4a0d043908dcd1a523f0c3fd8085100a20cc4288867006a180423c8773099e17244e281eb07c900d61a080b503d60a8c16480611f55003e001842d0012003c01a8341034a1df43b98442806b00040018009001e1a3c0f4842d06824b0c3be872912a22c2421b852b0ee608ec36c817e802b012c515901d1015003e001843d0e6210b400486770efe2544584800f0ae20d04a208040801f10f43bf895116121cc433b80f70082189c0a140038002002400780350efa254c5ec80470bc61e8400186d1035605b4373922f0d5a3a1c16b8b9d0ae213344778087002a0682023c009001e00d43be895317b2000c25580472a121e843d185df07fe023c3908dd2811f000431c81ff011e1b142df85d5213206540928728811f000428e92f7270a187430b91cd128211c2023c0010012003c01a877d12ba1fac4a9888b17b2000c36881ab008e48bc0fd93730f3e409c9cc8f4308ca57c42338eab135e09b2023c009001e00d43be89511612254c5ec8b9d00061ab40b281e10dd20b743928159008e03da01ac0350efa254c5ec8d950012003c01a86d11ada12e42f185711afd00d6000800f00121a3c961801d03d2000c39480c10db21df4710895312a2374c5ce8bd9161204bc01a808f05ba1cac0bf823b1b9a29e420c8158806b38843be895317b21e840c7895b1052256446088590012003c00e80031ba62544398864b26ea05346c98035151a293c51b804b0bd622943fc886b11a2211c74281190b1a18d414e414d831e1a3c3988a7914f6293451a84190bd6019c46a8e850972164c64a8287040e11848c3412f80020ffc3478639035608b438a8b5500b61a1c4b8823b0d165852060c001001e002434792c303d21b446b6938511d500563bd895d0fd6000c0438a79149a1c9418a905f0c060302001c77d12a62f6400a86d10f42178c00140b795da08b402d4003825e06c43bd895312a2256c5848829029a000c2e78f8b016d05363bd8951002a1b443d0812f0f4605a40d8840f029904e60ee85bb0272186497b85be82d304bc0d880150da21e8c20787a1031e05a43be8951161208320d8c169270d04be00a8169001e002484c86ff0dfa07843be895312a22e745ec82dd011603240f981fc819300042fa82250ed606c2045c001213210ec31c8693008a033200ac16908be1dec4a98b9d17b200542f185711d0e357426682d7025e022c35686d50192056a045c77b12a6178c5ce8571099a2544584808702c900560b4877b12a22c244a98bd9002a1e8c3d0818f01164e1c207820d04121c844d5420982d21dec4a88b0912a62f6400a87a10f46063c0459387081e0824106c9af15b634a42f581b50f79022e0b4800f00121dec4a98bd9002a1e8c045840f173a078416e895116121ab40b287a1029b063c104408b800205a4007800903561dec0f0895317b200543d085df0f460ffc0fe83bf029a089c3c78334802b05a4004877b12a22c244a98bd90cee00549b9834101ee18140a18e0f0b9e1abc1e089e4802b05a400780090ef625445848953173a1ab40b286e70dd20054045841103c20b740b4877b12a2) (ReplayFast.packedGroup 6 0x54445285bb072211e2074c0010006012402280b5087a10d41df842703ba050c3bc8379067e187c4a9895918122e7449f88c101d231c479f40e9867e12c487c85010006177c07488fb031a4fdc787856d0bfa1b442c185bb013e0adc45740e98dc6157c6ce82da816b012422f811f0272000400180490ef2254c5ec80b5159a03a43d0811113e503a602480b51e32001c000845f0006012402285ed0bbe02d43bc8acd12a62f6488b8a57074a3024068895910b210140ee83bf084e0d2c1ed80e9026644244fa82c30e463cbc03d87f7159208ec28e868516a608cc89941338002044636882f1184d02d602480450ef2254c60480d117b2077405a811081a307dc4d740b5800e2e74604828909922f6422f800307b603442f680b501724d1c09983f281a3362c06840b5800e2e7460482890992117c00183db016a1b848848f21026707341bf40b58002001c5ce8c090512117c00183db14ba02d40998ad505e21b4488481cd1e4104ce2648c09048a18945c48b8d10da137c4da4111a22204444cb8aa912aa1b8488b85ed01462a7c2dd85aa81a302d406840458002000c099833f0c3e0124258843d0a020efc213877912a625646048b9d1182156c02285711bbe18dc9fb80d50706081c2f08f21130219dc372866f0e4a229445983910e6613a48f14045808a04820a6cb9d17b2040a099c04908be047c099813982b6178c2b8800307b61de46c58c4712a6268c55184c5173a2f6408186e91b2904ce024825d0ef2254c6048b9d17b204cc09ac9f3268e17b40e041338092000c3bc89591182254c5ec8b9d04ba047c0228439222204d48bd94a10c0a04cc270872d0e46064209ac001077e109c1a585bb019601d400582b104520ca461e845507f644cc14b81351be901160008427008a0bc2068caf71aba0b5c00183db0dd613240df4049827203440a180010006034439883bf084e047c02a81dd0f9a341c5e5848f08aa029c02480c08273000400183bf084e034409c805503ba1f346838bcb091e115405384790c02030209cc0010006034439883bf084e047c02a877f12a62e740ee87cd1a0e2f2c2478455014e0b7403f80c081a3000400183bf084e0dda011c0010b02109c1a582428013311c016807e8007000c00480232841025e54c83b714b9008e0048003004609ba043cf1f0772354a011c00100060e4c04380d10006002408c811f04ba05643bc800300120464011826b0d521b844a98bd92a2a36540c9408780060024011804187423c7a004c003001239a402080090046000c1c985dd0286025c05a877912a6021c5ce8bd92046409c88b872502720b7445283a5028f0e445294139800201542dd813903ae17c407e4111874a2942043c0b5028631cc04340fd8002476c03d822f02220dea05ac3a514b9025e004802300aa000c0a1811f00820e4c0a68451012e0e940a34097800207743328ea10c7616ec0eb837521324e22020c009000639a401180090006047c2ee814300820e940a740418002008c004840500aa000c1c9804103ba16ec451877300da0dd408985cd012e13c4100408f8a46270a020c0090046000c9928041028644441d280b48083198c3bc895112b2254c604856f0082023a026cd5307762082004c0230006097407e804d016e18e400440b7800e440c06691fb0ef21b846c58953221217b42f58c0906fe0e9c168404d81fa0974011811f02ca02dc0ac8779087a12c419f85fd08f2256446086010c0a1c940e2880511ea1fcc0268514816f008c07e8165016e1404216843d0c3e12c419f83410ef2254c604888b0ab61c9401f85710c06377c1f54165800218e40078693045a016c3b2869882b3008c3bc895318122f640de814f800e1de44a98b9d05ba2564460888b17b230240a790230e4a021c88b9027114a0e444058a9f156206cc26486e106fe37720a7caa9159a13241448a1b204e0f1205bc00101fa16ec0a786390d2602da0a7c02301fa09743bc895318122e745ec81bd029e07dc043803f268e409c0e0414f80461de44a98c0904ba2f640de8b9d023e03f44d7813f204e00fc0f89346807f00fc2f8809e81fb008c001814f01fa165c881414f8046048207ec11f04ba03f40a3c0230ef2254c5ce82dd17b2051c0a78ad5053e2aca0a7c0230ef22564460872d0e462aa455b8605036d051e011932481fb000c07e8393028e053601192f0828f00042dd822d015a07740a386fd0ce6151c2a68618828f00048ed81470ed641a20a3c001045a476c834868b22664b4c84c807b0d4a0a4ca078dbb08b903f612e8023264a444409080fd016b1de44a98c0918822f6481380b50267001c3bc895317b2302456a8ac9222e1324370837f221102d60038779016a25444a98bd9204e2c24604872d2996202c3128f39036a1f9c607408f892210f4312808e81fb1de44a9804197b22e74a508c0918822f6430283c115aa010456640b58bc615c404390f11599022600088b10a4617d42f881770b7100fe26c8277007d008e00080030726022405a94210046034604888df0eca4b4c25286988047000400180b501120344a10826f02321a5c1d3839301fa1de44a98bd902f6045432086d11c3a1e8c07783ff29c6008a068c00328420c3413740b5800202d400181331cd207743e680550286047c1c980fd01a104ce00080890006)) (q (ReplayFast.packedGroup 6 0x56c37086e70dd2268c5498aeb074250144a988ef031501062dd80030b021eec001803d0062092c13180411ab9098e018803d095616ec2ef93c7004d092e0ac86d10a96032c158814304860a32124c0ad0121091e36882e90a95062e08f8ccb0316019c3fc88cd102e4ce407342438c921dda003c0070849075e00384f68003075c000405f800e017a120c3c7000108de003837e81eb03d400042338ad60002117d14b000108b6365800084570d7c000422990460002113c3d1000108969f080008377001c0dd41b983720002110cd85000102460488000843f1dc4000421da39a000210dc63d0001086661e8000842f32c40004125824a000201dc0070075084eaca8000827704ec000420f9a0e0002106ccb9000108261ba800084031d1400040ed81da0002075c0eb000107fe969800083fb148400041fba58600020fbcfcf000106ae0d5800083e71a4400041f1a9d600020f5d4130001079e689800083c7567400041d5800e27d20e6d4e3000107061f78000837f4edc00041bda72a00020dbd1db000106c61128000835f463400041a1a41600020ccc0071399065e8ad80008327457400041919bde00020c6cbf9000105fe5e4800082f710ec00040ef81de00020bbc37b000105b6003842082d3001c10b4165870200020b1c37d000105661a5800081cf001c0734143885e000209cc427000104ce1178000822f089c000411184520002086c22d0001042610f8000820f0ef400040ad87860002019c3bf000100c600080330062041c056868f034a4b0c29a40ad820e00c40d28001006212440838003069600cc0568435007a130408f859f0c061cb43fd881f02924f241a2810c820f00040198003021200040188003069600cc0568435007a1404248833f020e19d423c4107820e15ca05ac4590089020e04186d90e5202d46b640318266000400180330062042631c868f2b36020c7748d6d044e1b6439480b5a70a175c44c8886810700043798715086205ac077812520dd00c60008003069600cc056803d016a1de44a98b9d17b20b74a10845901060114018872701ed0116022800081ef2acc302811715a5011602287291b0902d6000800700060d2c01980ad007a047c2cf94210ef6254c4a8895d173a2f6458487eb020e4d9c9d08bc11f02287c18780b515a645dc71c8b6d0ff21fd47e1881712560d1401c84bb054902d6396880b036a0522056c001078608b4056810880eb0004379863b1eb2199497c404f8db20012019c007007a047c05a804f087a03dc3bd895312a22e74584861f0066180c2b886370c024fdc04a827f2aed00ce19f803d01ee10d43bd8953181200cc01e80f7086a1dec4a8833f1612256446089531812000c2c085bb00ea1dcc9ed85b109b613bc07c94e10a060e3c02282630cda131a03ac0030ae6044403a80ca806717f423c90f127ee140400185df000a131c68e8413006504460008435007a1304001834b092215cc0a480451c3a05cc3c780f90e52162a027c0b50e620024000803d28421dec4a98bd90006013c0a18af6809f00f4a10877b12ba1fac4a88b0912b223044a98bd918121cc400185df000a02e43d18283031e17ac0a78677009e2a4c52b8aa3159610643fc8067114a1fd439588b711aa27642b18391035e06d475e8cff08d5013e003803d28421dec4a98c090006177c00280b917b21e8c0a785eb031e0a0c4a88b09124e2e7408f81511aca00641f98dfd040e082c0dd8111009e025478741118b0216ec3b980270516175c1d585b1095a13c468a8e76809f00f4a10877d12a62e7416e814f0cee25444ac8859124e2f6460487310006177c00280b91c42063c05c803d0bd60444584803d2842047c0a88dfd0ff2019c3f98939009e04e452d901d0e5d054609c8a96829f0004a10877d12a62f64001814f280a050e4f983ff02e6050c002414fa8421df44a98c09188225445ec80030bbe001497980b925ea3594a5a8d270caa0f2c2f682e30ff10016000834b02e60114002414382c63f3a09cc6270f42063c00183db225e395ca5a83cb00ce1ff446688670a1a0d8467a40b5807a047c12e80b50272140421e8571067e187c87893f718f61de44a9895118122c2430181190c0202540c388c4827302d4099c7310013047c2f18571001102d600180b50a0210f403b84c70bee0cfc30f877912a6302468e86550db61c9c24880e90bfa11e487893f7006502d600180770172097401e80b522121de44a98c0917b20a0c4f980e9003204465498acb1562181420c8b6c8033001c2f59109031e0dfc6b283f30986164c0f182d3003243ea074c6970b0216ec1b440b5800601dc024c25d009101de000834b125a05cc02286d9000b1ca400285830a3a2efa024c007017244243bc895317b227cc0c78c0925ea4bcc1998d27079633546b286a1154e2a940f38944808b00040b982b917ce19248ad86f70b1100f600083bf00060d2c213804506fa56543b880eb016a012401e80770a82180423c916b0b76364205ac001077e000c1a5842706fa035401e877912a62e74757407780ee4264323403d80020efc001834b084e01141be877101d6565439481dd0be20eac28f82e7002e00f4658404580020efc0248045016a140421a843d096203a42b881dd02861dec02a833f0c3e254c6ef938b27ee302406a90f90e4a) (q (ReplayFast.packedGroup 6 0xbec3928164801b1ab4005800900060f6c0188d53010e1dec4a98c09173a2f644778c410122178c2b88eaf007a3a1c3d0900f21da036c20c853b00ce1f7c2a488cd1066003428790a28123002c0048031010e1dec4a98bd9000605642c0808922121e841ff85df0b4e0adc1218227039d0226125800280631ab400580090e6200c499a895318122e745ec8c410bc615c474387a105ae04fc01e8eaf201e287c06d853b17ea0dac1a190fe8017117c00592f50172000c1ed87792212254c6048bd9188227cc2f685eb00ed002e00180410012041c22f8159007a07b42c186d901120b9c005403d8ef2254c5ec85e3007a1e8203bc1d507964bca031c17f065e03ec0ed8e1d0d35010622982b7042d00f62b885e300060f6c3bc9405188e254c16b802d0a760532018c077000500260488041001200f408c80310962130408f800302b21dec5ff8063049210d418a809680c7002403184908123010400480310962000c0ac80d3086a02b404887230921034e01e8009098200c425883150082046408f800302b2018c24887d308f215d44ae87eb01a5018e00480310cb50106004803d023200c425884c1023e1dec4ae8bff0fd6010421a831500c611e4069c4c10e4a1352031c03d0012130401884b1062a046408f859f00c6025e1b184c080c708e42604041801201040d28041001200f42b8806304ba00c408c877b12a22c244a98c0917fe10f425884c1023e180c3928723066202142488313109221443b98975099d018e020803d001204643bd8bff001200f408c80310962130408f87250e6a0cc2020c25d007a00c400481190ef625743f589511612254c5ce8c09087a12c4260811f00061c941ad87230922010403184790c0a20143fd8847109e20f4882835903960e2406c846a80c7000c018803d001204643bd8953096230241ad8723092201045ce843d067e032c7878143026d010632081590da2091c3c78285011a043c39480eb01a50026031879100c6180404b80090dc21b44031815b008200f408f8ab1035650845758bff151e0cdc529409780121b9c0318041007a000c1ed863f151e501463c803a80130024031c003007a00c40ba9421024e35742ef8041069a254c5ec87a307fe03bc04b8b9d05ba445c0c7806312ba1fac09e8725083222940a38315296e071209ec3db03aa0b0c03d80c71e2903be0b580ef03b2069a093c03d008205d4a10834d012e1ba44a98b9d05ba2f640c586d1012e00c4020815b00061a24392812705d1025e031864b008200c401e8175069a254c5ce82dd12ba1fac5ec942115322adc04b9097199a287c3028b6d17e9018e0a0813d008200f40ba834d12a62e7416e8bd928421b843748a9300c62ac20a0c041006200f40ba834d12a62e7416e895d0fd625445848bd92842047c54c8a5d156e4c5c5668097212e333450f9177070a21b40dd413d812e05d409e86630ef244244a98b9d17b2440488b8605028204f401e87790c0a254c5ec911722122e748808c0900060f6c5498a4f03aa43e41888c8d0e4a306a09ec041007a2ac4547899b0d3e48d45298955062a254c4ac895d0bd617b45ec893f0fd62bbc39294b70289025e0ba8041007a00c408f8a9914ba025c4d78ab70ef2357484b910912ba17b420c87eb05f61f7c302830b027905d60ad800302b202b4048825d02fa07c40d486630ef244244a98b9d17b2440488b8605028206a401e87790c0a254c5ec911722122e748808c0900060f6c54981d5046e1c9416784c902e906a60ad8677008200f45588a8f13360e845758d5d2956254c4a88bff0bd630245ec8b09163e1e8c6fe884d046e1fe40d482fe83e305f40ad800302b202b4048825d0cee010401e8031153226bc1358ab7159a1de430294ab212e44244a98951083230245ec8b090ff208dc5b683ed0353130c01c417d82b6000c0ac80ad0122010401e817d0dc21ba44d18a9315621de41d094ab02f105f6001803102b605640568091048e06a4020803d023e2a644d7826b156e2b343bc94ab0dda0f4c4ae829510721fac0e58c6282b700c401e815b069a05f4a1081f11a0a3c7a0adc213008200c48bd8663007a00c43bc895317b2445c0ad9109173a440478f860502831c940a04213800605640ad8041007a00c454c89af15aa2adc3bc910912a60ffc20c841b044a18145c18acc83e301044a98b9d05ba2f644f5818ba94205e20bec041006200f41a68953173a0b744ae87eb17b2508454c8a5d15aa2adc50f86050e5a0c3c14a4165959a2b543768b8282b700c4020803d023e45ec33187791e3e25741d094ab0fd6425c3028ccd02f904f641e9482826f035410c4041800600c4020815b007a062ca108d5d0ef6177c4a98bd90f460ffc2f185bb02b2160409b80270bae12ac30d854502d6084c03d813d026605920c5c15b000601040ac865f0449056e08f8003007a00c402086d1026e056c37386d503e250843bd895311de2e742f18af705ae15c4266818a8127180c04941f1800600f401880410da204dc0ac822507fe356209bc5bb02b212ac0f885f10db2065c1098133184a06f422d813704360ab42d78673094a03aa0f8c5810b76056401385d70756186c30b816b0a7e15540cb821300f6005c09e8133055207c4176404184c633142f1804084c7010401885e30ae2152c356803d023e) (ReplayFast.packedGroup 6 0x2e744608d1d0826002c2b88731001212dc21e850106860d141b585e50d462294796833e80331f3400c40178f9a1cc400585f7098e002425b843d0a02000c0ac80250032033421a877f12a625644ad8c09173a21b446088291a3a104c0318017067e187c33685df00963f2c10585951256233a031cb9d001212dc28084790bfa427c1b588fb03120384847400d809a000c005800d096200c4301872500bf200445f800b0ae2002425b877912a62e74604843d0a02187c31b93f701b619bc22740318c8201040ac802903a2160c87186d9011e0b9a006c04d0c82000c020813900161f34018804f001a0954300847903fa432a026c00b0922017c026857280bf002c090404d80160024066877f12a62564460804c809f1f340208139020e018a026c00b000604e40188571087a18944788343001212dc5ce86b310da302435685010e5a180c45f815d0faa1794261805f05e60cfa018c15902e632fc027402588aa02ba00cc0030272002434b8863065e14641198e0303e500360ce881c80171de44a98bd9001a27cc2f180090ef2254c5ec800d004a4d1c1ff80190006090422f80090032002c012877912a600345ec89f3268e0ffc7348031031e3024068800307b617ac0ea804d1e3100c600185df0ee6160401383ab080a175c78680f30c8a134c8418df7095d0036356800d00320024005877912a62f64012800302b2019c1ec803122121e841ff80770e52111c0b140778bbe000c00485d70b061754ab48fb10a3a068421f40318032019c004802507b2080c005800302b21b441238fb102e200c457b83ff08b62f9c1588729039e058c2dc81a3088100c636885df00620e6c394851d032e2f9a033c00300161de44a98bd90082074436887a10bbe160c014c1390e520ae45f385d31c8d006601280291e3209743bc895317b230244f980d101720062014c6ad001a000c005803d0ef2254c5ec87290052052c3d040298006002c01e87290052002413781590da23ec40188af707fe116c15880498db2073a01ec64102b20424127816e805300a4012800900161de44a98c0901a22f6400183db08be041c01e81ed009202e49a389f3031e17ac0ea82d31e320f2c79081f51e262b6c52183a7014501363bc895317b24d1c16989f30bd6063c05c8c0901a20f2c79081f51e26028c56d4049800601040e886d10f4200c62ef85828053097401280291e321de44a98bd913e6009405c8c0901a20062014c029004a1ab4006800b0c82000c3bc895317b2056404491090f420ffc2ef85a704a20adc11392eb0d2a03ca014c25d004a1de44a98c0917b22e7409a80030012002c22f803d04ba009402081d1016e00a42d3402580621de44a98bd913e6178c012402b846a1fd2012c031017244243bc895317b227cc0c78c0905062564460892700921cc400183db009a17ac0158419114a1fd4468885f09ae01dc0438009004a019c2868e56810f2b2c05d8ab080ef00c405c80090ef2254c604828317b227cc88485eb031e000c1ed8049009a00ac20c87f510be229446885df12b620a44ac88c1124e1cc4013850900ce28fc52b8acb15463a142c98c03050e06b44ec40678012000c1ed83f3004a189c35d81e5054100965218a5b004a2a9a026c0310172002400591090ef2254c5ec89f3031e177c60482830092000c12e805104de013400c84191596057c55840518d2e1dcc0138f0d272620ba015ca4f152600ac54b404d8092002499a89511612254c4938bd9181209bc01880b902a22a4a024c0090062012405c91090ef2254c5ec89f3031e3024141895910b2117c00183db0bd6075416782d307e628fc52b8e671545005e00180090ee616042eb89611f0620bc2db84f105ce005c15982168093002400580b922121de44a98bd913e6063c6048283000604e422f83db0d2e041c08e803d0bd6075416181c12ad205c407981cd0c86393c133868509da307c10b40318016000c3568641063e0034027402d8c8204e4046828500a100ae20981d4801700b49788049005a4bd405c800b0012013410192f300621dfc6ae8e211a4e254c2f385e9083200ac3fa839d046a2b4a026c04908be00b497a80b900060f6c3bc910912a630245ec8c4113e6179c2f4807680930124005814e8063002c004820300622a4a024c02d0016002422f8e6925e600c63bf8953181231045ec92f50172000c1ed8d5d22120f2ca5a818f03a900b6356800d001200b4005803122f601241018f1f0ef2254c5ce8bd929423024620804d15aa34140bc404d8ef2254c5ce8bd929421cb4a658dfd05f50126016800b001200c48bd8003008204e402680910bbe160c3948be70ba62d4a018c009005a000c00581590b0200c410180cb0496050c1588d5d0486177c14685a700d2073a018c77912a62f6400181390082169c2ef87a10da2032c15882430d8d00b6356800d000600160b980050db2050c15881f6801b15c42f1800307b61de401e9405188e254c20d8419005a2e745ec88ef1d5e1e8429d80670fbe233441990a30936143a005c04900160974004800d0ef2254c4a8895d18122e745ec8b090fd631040188d5322f6021ca5080910bd604142a78f1f012e442420c87f9108e0e2c01c897509c62b2204bc0091aa61e7c30288fd02c902463bc895317b22e74a508c0918821e84a0282d70c0a)))) (q (q (ReplayFast.packedGroup 6 0x254c5ec8b9d0c961cc400b836f00760222022c36f00121dec4ad882926ea254c5ec805f15b600ee11a86bd11ca325a005c0170e421dec4a98bd90012000c1ed8adb14860cf4743800b1b29003e0fd9180801b003c0068007000605643e9801b00121dec4ad882926ea254c5ec8b9d17fe011401d89050c0a018c39580090ef6256c4149375295601fa031cadb0e4a030a022c007000605643e980090ef6256c41493750cee25743f589511612254c5ec8b9d0e6200ec022872b00c6181450f807e80c700240318a3a808b00245218ab5020a01dc48382f913c900ee00493750006056454b8a37151e528430289d911ca20dc3d1895f07fe01ac847400f801a000c00381590fa6003c09c845f003600ec0228f250e421dec4a98bd9173a528488b800912b620a49ba8a4314b61c9409482fb0dd2028a022c0090ef6256c414937512b221644a98bd9173a001c0018adb156e297498b8a451c721814a50909f13b223943fa88371aba02844af85df1e7a423c40280d501b6049408087d88077006c00680bf000d002e00581988037001c006802b0006006c022803b20f639fc347870106023f7403a85cb0d0d00ee3bd895317b22e7400183db067a017c5478e870076365202fc0090ef6256c414937506de341404940458012000c01483d9035e017c39480c70db223ca014c159021a06ac13c86fd21321ca40cb816b037e037200dc007001a00ac00180090ef6256c414937512a62f645ce83db08be011400d907b067a019a00dc003000e00a40e886d10dfa42646ae801b02d6177c1fb404582b2003c31c8e7f0d1e1bcc1808fdd03a21b143438e2315e2149a015c003001205648c08e2704f206bc15c83d9027239045f381950249003600692f1001a001c00181590056116462c80d70089019e7438d9505ae040a022c1590e52078c15c8257049a01140c8819708b500ae356800d0ef625743f58953000e192c01580670c06023c19e8f1f06de1c943918086811f2f645ce89af1532287c044c5e31d0e36540cf900e810f4764250406780561dec4a98bd9173a000c1ed845f0bc615c47438d95099a0b5c09580168057167c006877b12ba1fac4ad882917fe001c004802b00ce4dd478f8723163e1c945208077117d019e0048ad5148a2a64396806380ee202a022c63b0dfa1622015c003019e001a00dc19702b206341fa816b2965003600d802b008a1dec4a98b9d05ba2f649b3800d01ee1dec4a88b090e4e2ad489681050ea619ec4834045801200ac00d877b12a62f645ce80070006056422c8063008900ae00d877b000e019c015407f900222fc4728d5d1c4217ac3c940778012000c0ac80768057167c398877b12ba1fac4ad8829000e0024001815900564d9c00680870e5601fa043c009001a000c0ac8ad30e5a01fe4058077abe202941ff806b81aa08a2015c77b12a62f645ce80070c96178c2b88e871b2a133416b8017143e403c29d802b17e9019e4a98bd9173a00240018159000a018e74383ff0e9208a202fc0790266064a00dc77b08be001c00181910036256c414800d00be254c5ec8b9d00c629645698ab32942181408289d9106e257c098804b1f01018e39389511612296c55a824504b5017e001873108be001c0c8801b001a167c7c080170ef6256c414895317b2017c52c8ad3009638e451589591182276446785631fce22dc47f860680bf1dec4ad882912b221643969313009601aa00dc00308be1cc40038017004602d200bc0090ef6256c414937512a62f645ce800307b6178c2b88e8700fe357480790ed0a760662006c00914821c9c521400b8ae20ad2003c00b002e131c30a800b087a002425b800d0982340c4a98c09002e131c68e85010e62001c21a84130036017c3fa401b8e62006c005801713b2131a02fc0090e62001c0058435096e00342608d0312b620a41dc928f00960cfa00dc00b000e10d400484b7001a1304681895b1052256442c83b90c06181400a833e800f002c00684c1001212dc6818017098e1cac21e8953181234742fb895d0fd6256c41483b90a02000c1ed825d07be001c40088690fea072411840078a02071c0da94d1000d005e005801709621c9400d860300bd006e001800b001212dc21e800d09820ee4681895312b224fc00b812109621c944ae87eb173a140401b8435062a013423c85fd0c0a200447b80630cde2bbc88585ef21e2006a031c1c9220211b2026c64102b21dcc065840502860ac418240378c82000c01e8729039e1b6400cc1430562270c2e881f6802f002c00484b7001a13046818959118221644a98b9d077210f428080030e6200142b886b3002e180424884790c820cfc30f93f7003210d47e68e8509b6234486589a5114900660058003000a15c40068009096e005c35684c11a062544398861f27ee10f419f90f10c062c244a98c090772140412e89e5030e383a00bc00b001212dc00684c11a06254c5ce843d0006001435985710c061cc4356895d0fd625644908c0907721404312872d09ce1f8440290fb125222e43008017086a08fc00c87d9098600dc378919a803302cc31b40178006001439886ad04ba002425b84c11a06254c5ce86b312ba1fac1dc85010686132c01b85e503ad0036005800d0cc2002c00684c7009a002421e80170ae2006421a809d0ef6474c4a989591812) (ReplayFast.packedGroup 6 0x7424f8037000a0854244857d1086055415385eb121e245c4718b7709ba00bc74240378006002400383a300961c2c2b7873102ce122c241917d10fe220c4ee8c09173a230446782891d0900763e6801d001900d6009800d006604bc02a80c1041e02640db4025801a19042c087730b6e1a347c183010bae037c36340138006001c23e801308d2009424f804b082a0e8c29b8731006a1224181857d02aa0ccc48b882916ee28ac74289d9119d00d600685810ee6190401a8525005707fc3b64025801a004c02987cd003b1a5c197801783721d52009c7cd006607742dd91d50c3615a436c81b7065a511a008c0050039003600180130bf2000c0088007004a004c2f18571002e003431d86f30e023d6412c81e30d8a000c003844d093e11f412289030c7602ac9c28673040e00ac23483d9009609c442a885303ce2c248c1402ba2d616ec2d7811304be5382012c0030022005c00680250f9a0104379863b02720564362831f045616f4173847b08ea159c28b80f4804b003400b86f30c7604ec12b81e322d608843e68041045616f4173847b08ea159c16f81eb0c39005e0018007002600340b385e3004a123400b8be90e0225a424f88810a51009600180130bf2000c006813b093e004c0b3844d091611f402a80030012001c1228571004611a41d18c931ce621fc3188b9d17b2222c7d686108047001c3e6803303ba01b407c8113238a029c43f832717b24db424a401380060044006801308b2060a009c013002e001c0018023091a059c203800d0c761bcc380849f091624f42944023800600940118010804b000c008800d0de618ec2c086c50a46147407181810bea070c2eb401b800e00242f5828e801b000c0048007001a123422684150c4a009424f8fa90e5a0ccc00d85710bc6240c29b8603117e0614452401b8026006a012c00300360034246844d04ba004c3018003000e1054312847d0a6e1cb440288bf108e0094a158d94804b002400386ed07a6287c20d89690eea244c1a1816916b9004e00180128037000c01284730c02000c012801b093e00340158414804b000c003801b093e0034246802508d20ed4226872d02ce101c2cf8529072e21fc4408bd9111622845f48ddd0152171c40540258006006c0b3800d023e0092015c0070012000c239856f089a1894199848d0e5a059c00b86ad00562fa4302896912d6258c3f08513190e23341a4897b0b0a144426184a28057000c0038009089a189419984730e5a3ea42f68122804b001c001848d089a127c3968407120614a443f8881111622846118ddc8037000c0b3800d091a113420a8625003611a4012957b08e500960018007001a006c137848d02ce113420a8469004a101c2cf872d0056177c23185a88057000c0038581091a059c00b844d004e175c05581531f064a742db86d10ec2042a012c007000612340b384070c4a1dd42f185711d0e0d241a389690e5a180c46d8f850b09006e0018007001200342468167080e113420a8625003611cc2b7848b0b0e144c4b18605111a364c50f83dd07a60bdc45f401b8006001c006848d02ce005c203844d082a18942cf848b0eea1cb400d85df17d2258c40588890366377200dc003000e16042dd8167091a22c401385d7015614940a9828b0b5e538494e876102121b44062401780060042006c00d002e000c2fc4017800e000c00685710bc6113420a801b006e005c181802a802f000c00380090a6e11f42b885e3089a105424f86250e6200ec234802b002e2c8c80786eb068a009446e403b827201043e6803323aa159c07d4037800e000c226804f0606178c2b8802b800617ea012c8c101c9006e001800d089a001c00185710bc6105424580178006559423e400d80060034009c00500210036001844d082a18940b3848b001a127c122801308e615bc478891d002e19f2009c003089a194c00184150f9a038c234847d0a6e26f2006c0030022000c245844d082a1894398800d08e615bc2c388bb002611a40829195002f138423e40138006097408f861308f900363e68107045a01842c08027008e175c04f81ef0a4a3e0c99081b7039a4432005c003000e002420a902714361fd2004c0030931001e23f8003800e002400181590016140425b80170c7203343bf895112b6257458488290fd6003425887250026130403b8721098e20148ef802b08f206948968037018e00e41ec819700f6125c0d780ed02c5004e005800d002e001c009860108f200ac33040138006003400584b1002e00c41ad400d8012002c00380170c721a3c00681a50ee625c48f28b550476081c0868012801b001c0058017001212dc066877f12a200342608b09000605643e98479020a241c04087ec801b1a3c0018159001a18040078478802f002c0908009001612dc066877f12ba1fac4ad882912a22c244a98b9d09221404003800302b2005c260872d0e4e01dc40288bf098e18ec0388701011a0a1421a824522ee4f240a4897f04b61d6c1a2803901f20e1c23c8b4b092e45ac86140178012002c25b80cd0efe256442c8491000e000c0c884350ae6091403880410f9a0cfc08d83090b790036004800302b2009403e400b8016001c006800904dd00360018009032239a2005c01b001a005c004877b12b620a49ba80450015005e00680090ef6256c414800726ea)) (q (ReplayFast.packedGroup 6 0x1c009849f0012123418a800102b2003c3e9918103c60ae4129845b12064592004c003001211cc300800d00620002004c00d000204e40ac800f2302389c106821f088d000600580070012000c0b38013093e122c000848d12064464450889f11022f641e74001800600542fc800302ce005423e85710916006445580110026015400785bb0002426400b40118006001c00880090032220446d85e30ae2003c3258013093e1ab423483a31d5e16546e68095097608f42ac40198016001c00489690c060f0200bc00d0026015400785bb03ba00cc036800101fa005c0108117045e07fc0bb8c9f0a8e121a00bc00d00f2082493d851b19150056006800302ce003c009849f03c211cc00a8881173e11a400b86fd21321bfc0644017802e1e3c0ff4017801a003c32086c50a3a4e1410e81b0801f000c003800b082a11f402b8005001a000c005800708fa003c0ac84150026127c018848d009a11cc69b85df120601bc1ff801708b6160c15c8728802f003400281590c823ec415b92eb04461b3c079851d00d210fa007c003000e002c20a86e10d5a059c23e8537002e15c42f18d95001e25a44b1875b0c5218ac392891311b622243018f210b3602142c280b110ce2f3c1f240178006005c23980070016000c0b38013082a1b8424f872508fa122c00a82a712262204314862b1e420c5c8e282610715005e002800d0026101432087730b0208043b64013801a001c00980170d26043471f8019005206f406a87e28033000c0068017021a1a4c32080190c0211cc02d8160803300140068003000e002c00b81ab011612340b3840709161a4c009825d0c821e8c94e896912c61c940d9888111121fec04283dd1066214414c812d044607fc1f340178006002c0048007002609743568415002e15c42f18d9512d2258c48988db114e1c94301847d0a6e3c8400788bf0b3618ac42288c9089e05a40329338802f000c23e8017001a000c01e87290c82006c23980cb0032073a00dc00d0006002c003803d082a1ca40a58d36802f000c0b3848b001a000c00b803f08e5005e005800300221c9420a801304ba0a9c00a86290c56244c4408317238a18142b040158016001c0048969053d004e0058007001a000c36886e103561052008c6770019003e00180070016105429b85e319750036002800309c9002e002800309090016001800b08e618040018007001611cc2b7800f000a003434781e90c721b640fd872900220c0c009815901060eac1f3846901fe041412080251bc9004e001800700220c0c244800f001611cc2b7848d02ce122c2038d9312d2258c45588890135004600680110009003e001800b08e6180400587cd001a00140cd868f03d21b6402a81df0e2a05ec0ed81f880170034002868f0402003a002c003000a17e40038003000a178c00980070006002400687730016123400285e3082a19dc39886d102ae1b5c37686eb0c8214dc301900f11ae236c58488a712d22fa43d28a1f13ca059c1ff87f505de0a14046882d0d8a45ac0c6850922a202f4310826f1c1d002e001800b08e61804002400b800e000c20a80050bc6003429b900f11ba2ccc005847d11b625a43d383ff002a127c32a86290c46197410881550912238441588c111ae2c242cf845f0cee005c23483a300963f3462d84db219613a411d88b51b9a22540b64017802a01543e68033288e0774036803b064e123c089845c802b1f340068697020e0cbc1bb8053002d002e00180050bf2000c0038415001a055c368847d00b2127c29b86eb000a178c2b8802d02ce122c00a84690746012c8078ba121fe236c327885510fe25a413a8fe9170a002a00ac00302ae003402c86d1005a059c02a8641000a01b40118113047617fc9eb927a802714dc3d08ecb12d1001600184150026123400e8469002a11cc137810508fa14dc00284890606009c00f849f0036055200fc56f001a1a5c012801e800b000c23e8473000a00bc01b849e804b25a444088e7071e4aac2d2401f800612341028007001237f450f8e390fe90056001801d08d2004c20a859f08fa09bc00f849f004a12241818155122e2464414885d0029009600685810ee6190401284ef0055007e001800700260074137800d00a6167c234848d0d2e00d42448303003e059c02885df0db227cc088832b12d21cac1488881101608ec6bd401f800e4a7490481b3003d00d6006800508ae017200ec003000e004c2468415001a19dc398811f003a11cc2b78537006a1ab43208005005e059c24f890300720a6436386d1253a06cc17b89e48073001c001848d02ce101c2458fc907ba0c2c0e9888c806b000c003856f091a1054244857d004e17ac2f680351bfa25a446d88ab0b320d14102881301cd00d60048072805f000c003800d0cee1cc4356800502ce122c203802f0da24a746c981b312c6279444482f707b900be00281150019009e00188428037000c0038473091a24643f58605061e1cac00d88be803b000c00380090026123420a800d0ee6160407485bb0a6e240c24f828b01e2136c27884ef0226010ca7086210d02007424483030afa395c199891712322ccc60487eb12d63d341878a1f13e61d743fc85df0072009c284880c803b00149ee924908ae0c1a009c003000e002420a800d0e62004c239803508d2041423e853700a6) (q (ReplayFast.packedGroup 1 0x400780090dfa42640cb816b17ce07dc39486c10b710026006800f000200240ac82e91f6205c4063819708b62f9c15887290091001e005800d0006) (ReplayFast.packedGroup 0 0x200140018bfc8003000c00384730c02))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474028 : (runProg 6 (evenMask 217) (s2474028,get4 s2474028 0) p2474028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h27 h31 h42 h44 h52 h58 h59 h61 h63 h64 h91 h100 h112 h122 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u106 := (R u42 Z2117 42)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u55 := (R (R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64) u191 191)
  have u47 := (R (R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64) u191 191)
  have u5 := Z3893
  have u69 := Z3894
  have u39 := (R u55 (R u47 (R u7 Z1978 7) 47) 55)
  have u111 := (R u47 Z2382 47)
  have u119 := (R u55 Z2806 55)
  have good : Claims4 f s2474028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z834 65),Z3983,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1482,(R u63 (R u47 Z2394 47) 63)⟩,⟨⟨(R u7 Z293 7),Z3575,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z986,Z4083,Z986,Z986⟩,Z1625,Z2630⟩,⟨⟨(R u27 Z480 27),Z3754,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u71 Z1148 71),(R Z1821 u44 44),Z2787⟩,⟨⟨(R u6 Z641 6),Z3902,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1320 u122 122),(R u121 Z2102 121),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3432,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z4005,Z875,Z875⟩,Z1502,(R u112 Z2487 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3616,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1025 u5 5),(R Z4104 u100 100),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1653 1),Z2691⟩,⟨⟨Z528,Z3789,Z528,Z528⟩,Z1193,Z1890,(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R u70 Z676 70),Z3922,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1382 27),(R u47 Z2183 47),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3486,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z903 27),Z4026,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1523,(R u121 Z2525 121)⟩,⟨⟨Z391,Z3656,Z391,Z391⟩,⟨(R Z1056 u69 69),Z4135,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1699,Z2736⟩,⟨⟨Z568,Z3830,Z568,Z568⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1938 70),Z2898⟩,⟨⟨(R u71 Z729 71),Z3943,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1414,(R (R Z2273 u100 100) u106 106),(R u112 Z3304 112)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3519,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z953,Z4046,Z953,Z953⟩,Z1601,Z2571⟩,⟨⟨(R u42 Z434 42),Z3715,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u70 Z1095 70),Z4162,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1754,Z2764⟩,⟨⟨(R Z604 u5 5),Z3868,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1286,(R (R Z2033 u39 39) u48 48),(R u121 Z2936 121)⟩,⟨⟨Z792,Z3965,Z792,Z792⟩,(R (R Z1452 u31 31) u61 61),(R u42 Z2334 42),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3388,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3989,Z847,Z847⟩,Z1486,(R u112 Z2472 112)⟩,⟨⟨(R u71 Z302 71),Z3589,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z992,Z4087,Z992,Z992⟩,Z1630,Z2644⟩,⟨⟨(R u27 Z490 27),Z3767,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1163,Z1852,Z2792⟩,⟨⟨(R u6 Z648 6),Z3906,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R (R u27 Z1344 27) u31 31) u59 59),(R u121 Z2109 121),Z3087⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3437,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z4009,Z882,Z882⟩,Z1509,(R u57 Z2496 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3621,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1032,(R Z4109 u100 100),Z1032,Z1032⟩,(R u65 Z1675 65),(R Z2698 u100 100)⟩,⟨⟨Z538,Z3810,Z538,Z538⟩,Z1200,(R Z1901 u69 69),(R u55 Z2819 55)⟩,⟨⟨Z686,Z3928,Z686,Z686⟩,Z1386,Z2205,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z141,Z3495,Z141,Z141⟩,⟨(R u27 Z916 27),Z4030,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1529,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z403 65),Z3663,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1065 6),Z4147,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u42 Z1707 42),(R Z2749 u119 119)⟩,⟨⟨Z575,Z3839,Z575,Z575⟩,(R u57 Z1235 57),(R u70 Z1946 70),Z2903⟩,⟨⟨Z751,Z3947,Z751,Z751⟩,Z1418,(R u47 Z2289 47),Z3308⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3545,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z963,Z4053,Z963,Z963⟩,(R (R Z1611 u31 31) u64 64),Z2586⟩,⟨⟨Z448,Z3721,Z448,Z448⟩,(R u70 Z1102 70),(R Z1772 u39 39),Z2768⟩,⟨⟨Z613,Z3876,Z613,Z613⟩,(R Z1294 u58 58),(R u112 Z2051 112),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z802 1),Z3969,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1459,Z2339,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3410,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3995,Z858,Z858⟩,Z1491,(R u112 Z2476 112)⟩,⟨⟨(R u71 Z310 71),Z3596,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1000,Z4093,Z1000,Z1000⟩,Z1637,Z2675⟩,⟨⟨Z504,Z3776,Z504,Z504⟩,Z1176,(R (R Z1876 u5 5) u39 39),Z2797⟩,⟨⟨Z656,Z3912,Z656,Z656⟩,(R (R (R u27 Z1348 27) u31 31) u59 59),(R u42 Z2126 42),Z3098⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3445,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,Z4015,Z892,Z892⟩,Z1513,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z373 1),Z3641,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1039,Z4125,Z1039,Z1039⟩,(R u65 Z1682 65),(R u55 Z2703 55)⟩,⟨⟨(R Z552 u44 44),Z3817,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1210,(R u6 Z1912 6),Z2859⟩,⟨⟨(R u7 Z697 7),Z3932,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1390,(R Z2219 u111 111),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z164,Z3505,Z164,Z164⟩,⟨Z931,(R Z4036 u100 100),Z931,Z931⟩,Z1533,Z2551⟩,⟨⟨(R u65 Z412 65),Z3690,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1073 6),Z4151,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1741 u100 100) u106 106),Z2753⟩,⟨⟨Z579,Z3858,Z579,Z579⟩,(R u121 Z1260 121),(R u70 Z1951 70),(R Z2908 u119 119)⟩,⟨⟨Z771,Z3953,Z771,Z771⟩,(R Z1422 u91 91),Z2311,Z3317⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3563,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z975 u52 52),Z4058,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1615,(R Z2591 u122 122)⟩,⟨⟨(R Z469 u106 106),Z3735,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u7 Z1113 7),Z1789,Z2777⟩,⟨⟨Z622,Z3881,Z622,Z622⟩,Z1300,(R u57 (R u42 Z2070 42) 57),(R u121 Z3028 121)⟩,⟨⟨(R u1 Z809 1),Z3973,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1468,(R u112 Z2357 112),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3417,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z4001,Z868,Z868⟩,Z1496,(R u112 (R Z2483 u111 111) 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3603,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z4098,Z1004,Z1004⟩,(R u1 Z1644 1),Z2682⟩,⟨⟨(R Z524 u91 91),Z3783,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1186,Z1883,Z2803⟩,⟨⟨(R u70 Z668 70),(R Z3916 u100 100),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u27 Z1378 27),(R (R (R u42 Z2141 42) u44 44) u58 58),(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3470,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,(R Z4020 u100 100),Z897,Z897⟩,Z1518,(R u121 Z2516 121)⟩,⟨⟨(R u1 Z382 1),Z3651,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1048,Z4129,Z1048,Z1048⟩,Z1693,(R u55 Z2713 55)⟩,⟨⟨Z559,Z3825,Z559,Z559⟩,(R u57 (R u27 Z1220 27) 57),(R u6 Z1923 6),Z2875⟩,⟨⟨(R u71 Z717 71),Z3936,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1394,(R u112 Z2255 112),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3512,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z949 u91 91),Z4042,(R Z949 u91 91),(R Z949 u91 91)⟩,(R (R Z1583 u91 91) u127 127),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z424,Z3708,Z424,Z424⟩,⟨(R u70 Z1086 70),Z4156,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1745 u100 100) u106 106),Z2759⟩,⟨⟨Z596,Z3862,Z596,Z596⟩,Z1274,(R u71 Z1997 71),(R u57 Z2926 57)⟩,⟨⟨(R u112 Z778 112),Z3959,(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1426 u91 91),(R (R Z2326 u111 111) u125 125),Z3321⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3569,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z979,Z4077,Z979,Z979⟩,Z1620,(R u55 Z2607 55)⟩,⟨⟨Z474,Z3743,Z474,Z474⟩,(R u55 (R u7 Z1129 7) 55),(R Z1797 u100 100),Z2783⟩,⟨⟨(R Z632 u69 69),Z3898,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1312,(R u57 Z2078 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z824 65),Z3979,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1478 u125 125),Z2365,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3384,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z835 65),Z3984,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1483,(R u63 (R u47 Z2398 47) 63)⟩,⟨⟨(R u7 Z295 7),Z3577,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z987,Z4084,Z987,Z987⟩,Z1626,(R Z2641 u119 119)⟩,⟨⟨Z481,Z3756,Z481,Z481⟩,(R u71 Z1150 71),(R (R Z1823 u44 44) u52 52),Z2788⟩,⟨⟨(R u6 Z642 6),Z3903,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1321 u122 122),(R u121 Z2104 121),Z3083⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3433,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z4006,Z876,Z876⟩,Z1505,Z2488⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3617,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1027 u5 5),(R Z4106 u100 100),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1661,(R Z2694 u100 100)⟩,⟨⟨Z529,Z3791,Z529,Z529⟩,Z1194,Z1892,(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R u70 Z677 70),Z3925,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u27 Z1383 27),(R u47 Z2188 47),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3488,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,Z4027,Z905,Z905⟩,Z1525,(R u121 Z2528 121)⟩,⟨⟨(R u65 Z396 65),Z3658,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,Z4136,Z1057,Z1057⟩,(R u42 Z1701 42),Z2745⟩,⟨⟨Z569,Z3833,Z569,Z569⟩,(R u57 (R u27 Z1231 27) 57),(R u70 Z1940 70),Z2899⟩,⟨⟨(R Z735 u111 111),Z3944,(R Z735 u111 111),(R Z735 u111 111)⟩,Z1415,Z2276,Z3305⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3521,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z954,Z4049,Z954,Z954⟩,(R Z1608 u31 31),Z2579⟩,⟨⟨(R u42 Z437 42),Z3716,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u70 Z1097 70),Z4163,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1760,Z2765⟩,⟨⟨Z609,Z3873,Z609,Z609⟩,(R Z1291 u58 58),(R (R Z2035 u39 39) u48 48),(R u121 Z2937 121)⟩,⟨⟨(R u1 Z795 1),Z3966,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1453 u61 61),(R u42 Z2335 42),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3390,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,Z3990,Z849,Z849⟩,Z1487,(R u112 Z2473 112)⟩,⟨⟨(R u71 Z303 71),Z3591,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z995,Z4088,Z995,Z995⟩,Z1634,(R Z2645 u119 119)⟩,⟨⟨(R u27 Z493 27),Z3769,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1168,Z1869,Z2793⟩,⟨⟨(R u6 Z650 6),Z3907,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R (R u27 Z1345 27) u31 31) u59 59),(R Z2112 u106 106),Z3095⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3439,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z4010,Z884,Z884⟩,Z1510,(R u57 Z2497 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3623,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1034,(R Z4110 u100 100),Z1034,Z1034⟩,(R u65 Z1676 65),(R Z2699 u100 100)⟩,⟨⟨Z539,Z3811,Z539,Z539⟩,Z1202,(R Z1903 u69 69),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨(R u7 Z688 7),Z3929,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1387,Z2211,Z3198⟩⟩,⟨⟨⟨Z161,Z3498,Z161,Z161⟩,⟨Z921,Z4032,Z921,Z921⟩,Z1530,Z2541⟩,⟨⟨(R u65 Z405 65),Z3665,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1067 6),Z4148,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u42 Z1710 42),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z576,Z3840,Z576,Z576⟩,(R u121 Z1249 121),(R u70 Z1947 70),Z2904⟩,⟨⟨(R Z761 u48 48),Z3948,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1419,(R Z2301 u61 61),(R u112 Z3309 112)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3546,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z965,Z4054,Z965,Z965⟩,(R (R Z1612 u31 31) u64 64),(R Z2588 u122 122)⟩,⟨⟨Z450,Z3722,Z450,Z450⟩,(R u70 Z1103 70),Z1783,Z2770⟩,⟨⟨Z616,Z3877,Z616,Z616⟩,(R Z1295 u58 58),(R Z2060 u100 100),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z804 1),Z3970,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1460,(R u42 Z2346 42),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z3996,Z860,Z860⟩,Z1492,(R u112 Z2479 112)⟩,⟨⟨(R u71 Z311 71),Z3598,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z4095,Z1001,Z1001⟩,Z1638,Z2677⟩,⟨⟨Z507,Z3778,Z507,Z507⟩,Z1178,Z1879,Z2800⟩,⟨⟨(R u70 Z661 70),Z3913,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1375,(R u42 Z2135 42),(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3446,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z894,Z4016,Z894,Z894⟩,Z1514,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z376 1),Z3642,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1041,Z4126,Z1041,Z1041⟩,(R u65 Z1684 65),(R u55 Z2704 55)⟩,⟨⟨(R Z553 u44 44),Z3820,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1212,(R u6 Z1918 6),(R u55 Z2862 55)⟩,⟨⟨(R u47 (R u7 Z701 7) 47),Z3933,(R u47 (R u7 Z701 7) 47),(R u47 (R u7 Z701 7) 47)⟩,Z1391,Z2220,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3508,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z937,Z4038,Z937,Z937⟩,Z1562,Z2560⟩,⟨⟨Z417,Z3691,Z417,Z417⟩,⟨(R u6 Z1074 6),Z4153,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1742 u100 100),Z2754⟩,⟨⟨Z580,Z3859,Z580,Z580⟩,(R u121 Z1261 121),Z1952,(R Z2909 u119 119)⟩,⟨⟨(R u112 Z772 112),Z3954,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1423 u91 91),Z2320,Z3318⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3564,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z976 u52 52),Z4059,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1616,(R Z2592 u122 122)⟩,⟨⟨(R Z471 u106 106),Z3737,(R Z471 u106 106),(R Z471 u106 106)⟩,(R u7 Z1116 7),(R Z1794 u100 100),Z2780⟩,⟨⟨Z625,Z3895,Z625,Z625⟩,Z1303,(R u57 (R u42 Z2072 42) 57),(R u121 Z3039 121)⟩,⟨⟨(R u1 Z811 1),Z3974,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1471,(R u112 Z2358 112),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3422,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z870,Z4002,Z870,Z870⟩,Z1497,(R u112 (R Z2484 u111 111) 112)⟩,⟨⟨Z315,Z3613,Z315,Z315⟩,⟨Z1013,Z4099,Z1013,Z1013⟩,(R u1 Z1647 1),Z2684⟩,⟨⟨(R Z525 u91 91),Z3784,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1187,Z1884,Z2804⟩,⟨⟨(R u70 Z670 70),Z3919,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1379 27),(R (R u42 Z2142 42) u58 58),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3471,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z4022,Z898,Z898⟩,Z1519,(R u121 Z2519 121)⟩,⟨⟨(R u1 Z383 1),Z3652,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1051 u69 69),Z4130,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u42 Z1695 42),(R Z2725 u61 61)⟩,⟨⟨Z564,Z3827,Z564,Z564⟩,(R u57 Z1223 57),(R u6 Z1924 6),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3940,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1395,(R u112 Z2256 112),Z3301⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3514,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z950 u91 91),Z4043,(R Z950 u91 91),(R Z950 u91 91)⟩,(R (R Z1585 u91 91) u127 127),(R Z2566 u58 58)⟩,⟨⟨(R u42 Z425 42),Z3710,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1089 70),Z4158,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1746,Z2760⟩,⟨⟨Z599,Z3863,Z599,Z599⟩,Z1275,(R (R Z2005 u111 111) u119 119),(R u57 Z2927 57)⟩,⟨⟨(R u112 Z781 112),Z3960,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1428,(R Z2327 u125 125),Z3323⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3570,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z981,(R Z4078 u100 100),Z981,Z981⟩,Z1621,(R u55 Z2613 55)⟩,⟨⟨Z475,Z3749,Z475,Z475⟩,(R u71 Z1139 71),Z1803,Z2784⟩,⟨⟨Z633,Z3899,Z633,Z633⟩,(R Z1317 u122 122),(R u57 Z2080 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z826 65),Z3980,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1479 u125 125),(R u112 Z2369 112),Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3385,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z840,Z3987,Z840,Z840⟩,Z1484,(R u63 (R u47 Z2401 47) 63)⟩,⟨⟨(R (R u7 (R Z298 u5 5) 7) u39 39),Z3578,(R (R u7 (R Z298 u5 5) 7) u39 39),(R (R u7 (R Z298 u5 5) 7) u39 39)⟩,⟨Z988,Z4085,Z988,Z988⟩,Z1627,(R Z2642 u119 119)⟩,⟨⟨(R u27 Z484 27),Z3757,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u71 Z1153 71),(R (R Z1824 u44 44) u52 52),Z2790⟩,⟨⟨(R u6 Z644 6),Z3904,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1330 27),(R u121 Z2106 121),Z3085⟩⟩,⟨⟨⟨Z35,Z3434,Z35,Z35⟩,⟨Z878,Z4007,Z878,Z878⟩,Z1506,(R u57 Z2490 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3619,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1028 u5 5),(R Z4107 u100 100),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1670 65),(R Z2696 u100 100)⟩,⟨⟨Z530,Z3792,Z530,Z530⟩,Z1196,Z1895,(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨(R u70 Z679 70),Z3926,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u27 Z1384 27),(R (R Z2194 u44 44) u59 59),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3489,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z907 27),Z4028,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1526,(R u121 Z2529 121)⟩,⟨⟨(R u65 Z399 65),Z3660,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1060 6),Z4137,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u42 Z1704 42),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z572,Z3835,Z572,Z572⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1941 70),Z2901⟩,⟨⟨Z739,Z3945,Z739,Z739⟩,Z1416,(R u47 Z2280 47),(R u112 Z3306 112)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3522,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z957,Z4050,Z957,Z957⟩,(R (R Z1609 u31 31) u64 64),Z2580⟩,⟨⟨(R u42 Z440 42),Z3718,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u70 Z1099 70),Z4165,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1768 u39 39),Z2766⟩,⟨⟨Z610,Z3874,Z610,Z610⟩,(R Z1292 u58 58),(R u112 Z2039 112),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z798 1),Z3967,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1454 u31 31) u61 61),(R u42 Z2336 42),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3403,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,(R Z3991 u100 100),Z854,Z854⟩,Z1488,(R u112 Z2474 112)⟩,⟨⟨(R u71 Z308 71),Z3593,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,(R Z4090 u100 100),Z998,Z998⟩,Z1635,(R Z2646 u119 119)⟩,⟨⟨Z496,Z3773,Z496,Z496⟩,Z1172,(R (R Z1874 u5 5) u39 39),Z2794⟩,⟨⟨(R u6 Z651 6),Z3908,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u27 Z1346 27) u59 59),(R u42 Z2122 42),Z3096⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3441,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z4011,Z886,Z886⟩,Z1511,(R u57 Z2499 57)⟩,⟨⟨Z368,Z3627,Z368,Z368⟩,⟨Z1035,(R Z4111 u100 100),Z1035,Z1035⟩,(R u65 Z1679 65),Z2700⟩,⟨⟨(R Z550 u44 44),Z3813,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1204,(R Z1904 u69 69),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨(R u7 Z691 7),Z3930,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1388,(R Z2217 u111 111),Z3199⟩⟩,⟨⟨⟨Z162,Z3500,Z162,Z162⟩,⟨Z925,Z4034,Z925,Z925⟩,Z1531,Z2547⟩,⟨⟨(R u65 Z408 65),Z3670,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1069 6),Z4149,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1716,(R Z2751 u125 125)⟩,⟨⟨Z577,Z3841,Z577,Z577⟩,(R u121 Z1251 121),(R u70 Z1949 70),(R Z2906 u119 119)⟩,⟨⟨(R Z763 u48 48),Z3951,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1420,Z2307,(R u112 Z3310 112)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3547,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z973 u52 52),Z4056,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1613 u64 64),(R Z2589 u122 122)⟩,⟨⟨Z453,Z3724,Z453,Z453⟩,Z1105,Z1784,Z2771⟩,⟨⟨Z618,Z3878,Z618,Z618⟩,Z1296,Z2064,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z806 1),Z3971,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1462,(R u42 Z2348 42),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3997,Z863,Z863⟩,Z1493,(R u112 Z2480 112)⟩,⟨⟨(R u71 Z312 71),Z3599,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z4096,Z1002,Z1002⟩,Z1639,Z2678⟩,⟨⟨Z513,Z3780,Z513,Z513⟩,Z1181,Z1880,Z2801⟩,⟨⟨(R u70 Z664 70),Z3914,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1376 27),(R (R (R u42 Z2138 42) u44 44) u58 58),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3456,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z895,Z4018,Z895,Z895⟩,Z1516,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z377 1),Z3644,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1043,Z4127,Z1043,Z1043⟩,(R u65 Z1685 65),Z2706⟩,⟨⟨Z555,Z3823,Z555,Z555⟩,Z1213,(R u6 Z1920 6),(R u55 Z2863 55)⟩,⟨⟨(R u47 (R u7 Z704 7) 47),Z3934,(R u47 (R u7 Z704 7) 47),(R u47 (R u7 Z704 7) 47)⟩,Z1392,(R Z2221 u111 111),(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3509,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z945 u91 91),Z4039,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1563,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z421,Z3696,Z421,Z421⟩,⟨(R u6 Z1076 6),Z4154,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1743 u100 100) u106 106),Z2755⟩,⟨⟨Z587,Z3860,Z587,Z587⟩,(R Z1263 u91 91),(R u71 Z1988 71),(R Z2910 u119 119)⟩,⟨⟨(R u112 Z775 112),(R Z3955 u100 100),(R u112 Z775 112),(R u112 Z775 112)⟩,(R Z1424 u91 91),(R (R Z2323 u111 111) u125 125),Z3319⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3566,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z977 u52 52),Z4060,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1618,(R Z2593 u122 122)⟩,⟨⟨(R Z472 u106 106),Z3739,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u55 (R u7 Z1120 7) 55),(R Z1795 u100 100),Z2781⟩,⟨⟨(R Z627 u69 69),Z3896,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1306,(R u57 (R u42 Z2074 42) 57),(R (R Z3050 u91 91) u127 127)⟩,⟨⟨Z814,Z3975,Z814,Z814⟩,(R Z1476 u125 125),(R u112 Z2359 112),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3425,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z872,Z4003,Z872,Z872⟩,Z1499,(R u112 (R Z2485 u111 111) 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3614,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1019,Z4100,Z1019,Z1019⟩,(R u1 Z1649 1),Z2686⟩,⟨⟨(R Z526 u91 91),Z3786,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1189,Z1886,Z2805⟩,⟨⟨(R u70 Z673 70),Z3920,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1380 27),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3472,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z900 27),Z4023,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1520,(R u121 Z2522 121)⟩,⟨⟨(R u1 Z385 1),Z3653,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1053 u69 69),Z4133,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1696,Z2732⟩,⟨⟨Z565,Z3828,Z565,Z565⟩,(R u57 Z1225 57),(R u6 Z1925 6),Z2896⟩,⟨⟨(R u71 Z723 71),Z3941,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1412,Z2259,(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3515,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z951,Z4044,Z951,Z951⟩,(R (R Z1586 u91 91) u127 127),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u42 Z431 42),Z3712,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u70 Z1091 70),Z4159,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1748,Z2761⟩,⟨⟨(R Z601 u5 5),Z3864,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1277,Z2011,(R u57 Z2928 57)⟩,⟨⟨(R u112 Z784 112),Z3961,(R u112 Z784 112),(R u112 Z784 112)⟩,(R (R Z1450 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3325⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3572,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z982,Z4080,Z982,Z982⟩,Z1622,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u27 Z477 27),Z3750,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u71 Z1142 71),Z1812,Z2785⟩,⟨⟨(R u6 Z635 6),Z3900,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1318 u122 122),(R u57 Z2081 57),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z830 65),Z3981,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1480 u125 125),(R u112 Z2371 112),Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3386,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z845,Z3988,Z845,Z845⟩,Z1485,(R (R u47 (R Z2404 u39 39) 47) u48 48)⟩,⟨⟨(R u71 Z301 71),Z3579,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z990,Z4086,Z990,Z990⟩,Z1629,(R Z2643 u119 119)⟩,⟨⟨(R u27 Z486 27),Z3763,(R u27 Z486 27),(R u27 Z486 27)⟩,(R Z1158 u119 119),(R (R Z1825 u44 44) u52 52),Z2791⟩,⟨⟨(R u6 Z647 6),Z3905,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1336 27),(R u121 Z2107 121),Z3086⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3436,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z880,Z4008,Z880,Z880⟩,Z1508,(R u57 Z2493 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3620,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1031,(R Z4108 u100 100),Z1031,Z1031⟩,(R u65 Z1673 65),(R Z2697 u100 100)⟩,⟨⟨Z532,Z3803,Z532,Z532⟩,Z1198,(R Z1900 u69 69),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z682,Z3927,Z682,Z682⟩,(R u27 Z1385 27),Z2198,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3491,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z913 27),Z4029,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1528,(R u121 Z2531 121)⟩,⟨⟨(R u65 Z402 65),Z3661,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1063 6),Z4138,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1705,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z574,Z3837,Z574,Z574⟩,(R u57 Z1234 57),(R u70 Z1944 70),Z2902⟩,⟨⟨Z745,Z3946,Z745,Z745⟩,Z1417,Z2283,(R u112 Z3307 112)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3524,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z959,(R Z4051 u100 100),Z959,Z959⟩,(R (R Z1610 u31 31) u64 64),Z2583⟩,⟨⟨Z442,Z3719,Z442,Z442⟩,(R u70 Z1100 70),(R Z1769 u39 39),Z2767⟩,⟨⟨Z612,Z3875,Z612,Z612⟩,(R Z1293 u58 58),(R u112 Z2045 112),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z800 1),Z3968,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1457,Z2337,Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3408,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,(R Z3992 u100 100),Z856,Z856⟩,Z1490,(R u112 Z2475 112)⟩,⟨⟨(R u71 Z309 71),Z3595,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z999,Z4092,Z999,Z999⟩,Z1636,Z2674⟩,⟨⟨Z501,Z3775,Z501,Z501⟩,Z1174,(R (R Z1875 u5 5) u39 39),Z2796⟩,⟨⟨(R u6 Z653 6),Z3911,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R (R u27 Z1347 27) u31 31) u59 59),(R u42 Z2124 42),Z3097⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3443,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z4012,Z889,Z889⟩,Z1512,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z370 1),Z3629,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1037,Z4123,Z1037,Z1037⟩,(R u65 Z1681 65),(R u55 Z2701 55)⟩,⟨⟨(R Z551 u44 44),Z3816,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1207,Z1905,(R u55 (R Z2829 u39 39) 55)⟩,⟨⟨(R u47 (R u7 Z695 7) 47),Z3931,(R u47 (R u7 Z695 7) 47),(R u47 (R u7 Z695 7) 47)⟩,Z1389,(R Z2218 u111 111),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨Z163,Z3501,Z163,Z163⟩,⟨Z928,Z4035,Z928,Z928⟩,Z1532,Z2548⟩,⟨⟨(R u65 Z411 65),Z3689,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1071 6),Z4150,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1725,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z578,Z3854,Z578,Z578⟩,(R u121 Z1252 121),(R u70 Z1950 70),(R Z2907 u119 119)⟩,⟨⟨(R u112 Z769 112),Z3952,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1421,Z2309,(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3550,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z974 u52 52),Z4057,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1614,Z2590⟩,⟨⟨Z459,Z3733,Z459,Z459⟩,Z1110,Z1786,Z2776⟩,⟨⟨Z619,Z3879,Z619,Z619⟩,Z1297,(R u57 (R u42 Z2067 42) 57),(R u121 Z3027 121)⟩,⟨⟨(R u1 Z808 1),Z3972,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1466,(R Z2353 u48 48),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3415,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3998,Z866,Z866⟩,Z1494,(R u112 (R Z2482 u111 111) 112)⟩,⟨⟨(R u71 Z313 71),Z3602,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z4097,Z1003,Z1003⟩,Z1640,Z2680⟩,⟨⟨(R Z521 u91 91),Z3782,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1184,Z1881,Z2802⟩,⟨⟨(R u70 Z667 70),(R Z3915 u100 100),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1377 27),(R (R (R u42 Z2140 42) u44 44) u58 58),(R Z3101 u122 122)⟩⟩,⟨⟨⟨Z88,Z3469,Z88,Z88⟩,⟨Z896,Z4019,Z896,Z896⟩,Z1517,Z2511⟩,⟨⟨(R u1 Z379 1),Z3645,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1045,Z4128,Z1045,Z1045⟩,Z1687,Z2707⟩,⟨⟨Z556,Z3824,Z556,Z556⟩,Z1216,(R u6 Z1921 6),(R u55 Z2869 55)⟩,⟨⟨(R u71 Z714 71),Z3935,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1393,(R Z2222 u111 111),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3510,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z948 u91 91),Z4041,(R Z948 u91 91),(R Z948 u91 91)⟩,(R (R Z1582 u91 91) u127 127),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z422,Z3707,Z422,Z422⟩,⟨(R u6 Z1077 6),Z4155,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1744 u106 106),Z2758⟩,⟨⟨Z590,Z3861,Z590,Z590⟩,Z1269,(R u71 Z1991 71),Z2911⟩,⟨⟨Z777,(R Z3956 u100 100),Z777,Z777⟩,(R Z1425 u91 91),(R (R Z2325 u111 111) u125 125),Z3320⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3568,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z978,Z4061,Z978,Z978⟩,Z1619,Z2594⟩,⟨⟨(R Z473 u106 106),Z3742,(R Z473 u106 106),(R Z473 u106 106)⟩,(R u55 (R u7 Z1126 7) 55),(R Z1796 u100 100),Z2782⟩,⟨⟨(R Z628 u69 69),Z3897,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1309,(R u57 Z2076 57),Z3052⟩,⟨⟨(R u65 Z821 65),Z3976,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1477 u125 125),Z2363,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3427,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z4004,Z873,Z873⟩,Z1500,(R u112 (R Z2486 u111 111) 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3615,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1022,(R Z4103 u100 100),Z1022,Z1022⟩,(R u1 Z1650 1),Z2688⟩,⟨⟨Z527,Z3787,Z527,Z527⟩,Z1191,Z1889,(R u55 Z2807 55)⟩,⟨⟨(R u70 Z674 70),Z3921,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u27 Z1381 27),Z2170,Z3178⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3475,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z902,Z4025,Z902,Z902⟩,Z1522,(R u121 Z2523 121)⟩,⟨⟨(R u1 Z386 1),Z3654,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1054 u69 69),Z4134,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u42 Z1698 42),Z2733⟩,⟨⟨Z566,Z3829,Z566,Z566⟩,(R u57 Z1226 57),(R u70 Z1935 70),Z2897⟩,⟨⟨(R u71 Z726 71),Z3942,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1413,(R u112 Z2268 112),Z3303⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3517,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z952,Z4045,Z952,Z952⟩,Z1587,Z2570⟩,⟨⟨Z433,Z3713,Z433,Z433⟩,⟨(R u70 Z1093 70),Z4160,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1749,Z2762⟩,⟨⟨(R Z602 u5 5),Z3866,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1280,Z2023,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z786,Z3962,Z786,Z786⟩,(R (R Z1451 u31 31) u61 61),Z2329,Z3327⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3574,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z984,Z4081,Z984,Z984⟩,Z1624,Z2623⟩,⟨⟨Z478,Z3753,Z478,Z478⟩,(R u71 Z1144 71),(R (R Z1820 u44 44) u52 52),Z2786⟩,⟨⟨(R u6 Z638 6),Z3901,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1319 u122 122),(R u57 Z2083 57),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u65 Z832 65),Z3982,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1481,(R Z2380 u106 106),Z3380⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474028 ok2474028)
