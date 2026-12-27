import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2439673 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260721) (lf 155653) (lf 155653)) (node (lf 56627600613411) (lf 102265856147496) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705583) (lf 1603340847750594628)) (node (node (lf 1302673) (lf 3424599) (lf 1302673) (lf 1302673)) (node (lf 3288703019) (lf 131955757547606) (lf 3288703019) (lf 3288703019)) (lf 97926090784102505085681668) (lf 16980517101)) (node (node (lf 84023517546404981246148614) (lf 3416479) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1482805) (lf 7449731147) (lf 2039929)) (node (node (lf 846764701413228692) (lf 1105992) (lf 846764701413228692) (lf 846764701413228692)) (lf 136901614297257) (lf 136354006204568) (lf 3514795))) (node (node (node (lf 873787397950718084) (lf 3211577) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059360931) (lf 119858847760436) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309471) (lf 61029808136231)) (node (node (lf 1319057) (lf 3195235) (lf 1319057) (lf 1319057)) (node (lf 15906218149) (lf 136354877866086) (lf 15906218149) (lf 15906218149)) (lf 56630687883331) (lf 1957999)) (node (node (lf 31338296188951) (lf 139269) (lf 31338296188951) (lf 31338296188951)) (lf 103366442524836) (lf 1712209) (lf 8389500989)) (node (node (lf 14966579355) (lf 16912539772) (lf 14966579355) (lf 14966579355)) (lf 33539064422427) (lf 1024077) (lf 3260687))) (node (node (node (lf 1237127) (lf 3457347) (lf 1237127) (lf 1237127)) (node (lf 10920688686960707141640) (lf 138550679928886) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 17248526521) (lf 136905372803303)) (node (node (lf 29138736029715) (lf 3244397) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 1477224663142154248) (lf 132507192058063)) (node (node (lf 32437539397651) (lf 14227767301) (lf 32437539397651) (lf 32437539397651)) (lf 11437260579116744491030) (lf 1745043) (lf 141304358887615)) (node (node (lf 2886000675) (lf 14228267092) (lf 2886000675) (lf 2886000675)) (lf 33539064504365) (lf 52232909938719) (lf 3473689))) (node (node (node (lf 1286289) (lf 3490121) (lf 1286289) (lf 1286289)) (node (lf 8560081976655523119240) (lf 15435874376) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11880144576919061954627) (lf 15973843114)) (node (node (lf 117110136316053) (lf 3424627) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849705) (lf 663629) (lf 1657386792661942320)) (node (node (lf 981871590655615122) (lf 17046683653) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136281) (lf 1540282755446259734) (lf 17249018097)) (node (node (lf 88255274378863047984037892) (lf 92369177608216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665309) (lf 1144036915261587614) (lf 3260711)))) (node (node (node (node (lf 286739) (lf 3391797) (lf 286739) (lf 286739)) (node (lf 56628003266595) (lf 119858042454056) (lf 56628003266595) (lf 56628003266595)) (lf 11732412989545260630046) (lf 130307766132933)) (node (node (lf 1433735) (lf 3391835) (lf 1433735) (lf 1433735)) (node (lf 3288703013) (lf 125358956118106) (lf 3288703013) (lf 3288703013)) (lf 125908377182403) (lf 15906676941)) (node (node (lf 100615985504407) (lf 3539325) (lf 100615985504407) (lf 100615985504407)) (lf 33538930286629) (lf 100949364644900102929465414) (lf 25233924152)) (node (node (lf 4228128799) (lf 14362402902) (lf 4228128799) (lf 4228128799)) (lf 16711622837) (lf 14698504347) (lf 3211529))) (node (node (node (lf 303109) (lf 3391803) (lf 303109) (lf 303109)) (node (lf 6715398561535624495238) (lf 136351522422836) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551833775) (lf 1612349146650951718)) (node (node (lf 1543675923) (lf 3391845) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 138554572243056) (lf 3288719399) (lf 3288719399)) (lf 98531217821735768159698950) (lf 69826572574799)) (node (node (lf 10330428896601853558792) (lf 10200743941) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 846777897163456660) (lf 5436448841) (lf 140754468831420)) (node (node (lf 8191210140627843104918) (lf 10201735192) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834534455804051498) (lf 12839492371139302883356) (lf 3522835))) (node (node (node (lf 40134926082057) (lf 3227973) (lf 40134926082057) (lf 40134926082057)) (node (lf 92919941079177) (lf 117660227125306) (lf 92919941079177) (lf 92919941079177)) (lf 17248428193) (lf 132506789388457)) (node (node (lf 46732801122323) (lf 3211631) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 1486237360290627659) (lf 17114718439)) (node (node (lf 10404224882845128286226) (lf 14630469637) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855785096552431766) (lf 1794243) (lf 140754602934462)) (node (node (lf 11476967587) (lf 14630920282) (lf 11476967587) (lf 11476967587)) (lf 68723570860061) (lf 69825364418591) (lf 3277083))) (node (node (node (lf 1417349) (lf 3342667) (lf 1417349) (lf 1417349)) (node (lf 1400875) (lf 17046683720) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 1941613)) (node (node (lf 7822230220957683957892) (lf 3252619) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16174686381) (lf 893005) (lf 141303419363537)) (node (node (lf 237595) (lf 1187975) (lf 237595) (lf 237595)) (lf 66524279021593) (lf 1540282755446259734) (lf 3195139)) (node (node (lf 125906229436579) (lf 10201137176) (lf 125906229436579) (lf 125906229436579)) (lf 12685058221) (lf 663585) (lf 3424553)))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 136350717116456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12819325087) (lf 129757943210148)) (node (node (lf 1695919) (lf 3342685) (lf 1695919) (lf 1695919)) (node (lf 7315234853) (lf 138553095848026) (lf 7315234853) (lf 7315234853)) (lf 1026937276495052932) (lf 139104396091621)) (node (node (lf 118209782210711) (lf 3441023) (lf 118209782210711) (lf 118209782210711)) (lf 93089501971846011145191444) (lf 16040730831) (lf 141303956054201)) (node (node (lf 4228112407) (lf 15301927012) (lf 4228112407) (lf 4228112407)) (lf 12416524441) (lf 1024091) (lf 3195149))) (node (node (node (lf 1351813) (lf 3178813) (lf 1351813) (lf 1351813)) (node (lf 8486322024707295297670) (lf 12214403126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12819341489) (lf 130857454854342)) (node (node (lf 3422773267) (lf 3539301) (lf 3422773267) (lf 3422773267)) (node (lf 4228243499) (lf 139654889193596) (lf 4228243499) (lf 4228243499)) (lf 1035945575395639430) (lf 13503521126143398363182)) (node (node (lf 88520954912905) (lf 12080021509) (lf 88520954912905) (lf 88520954912905)) (lf 34638307680295) (lf 101553901283135817486237712) (lf 2089087)) (node (node (lf 10625473221738958618640) (lf 12080783412) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399583387) (lf 8523604059) (lf 3277077))) (node (node (node (lf 684626317392527492) (lf 3211591) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128105521160359) (lf 131953878499386) (lf 128105521160359) (lf 128105521160359)) (lf 1153025970829394080) (lf 1080992019110461608)) (node (node (lf 46732801187861) (lf 3342703) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 14698520779) (lf 17114718383)) (node (node (lf 102814874558611) (lf 15435874309) (lf 102814874558611) (lf 102814874558611)) (lf 855785096552431766) (lf 186922681532436) (lf 141304359002353)) (node (node (lf 29139809902627) (lf 15436226662) (lf 29139809902627) (lf 29139809902627)) (lf 11658900734477227950124) (lf 140202699612367) (lf 3277089))) (node (node (node (lf 1679533) (lf 3375445) (lf 1679533) (lf 1679533)) (node (lf 1342097980676988962) (lf 126458065109076) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 46734143692867) (lf 68727060930637)) (node (node (lf 30238650343447) (lf 3449251) (lf 30238650343447) (lf 30238650343447)) (lf 3959857203) (lf 14027432133) (lf 9445818464107210014928)) (node (node (lf 237589) (lf 11275395112) (lf 237589) (lf 237589)) (lf 12416639157) (lf 999917878962077846) (lf 3260675)) (node (node (lf 125906229502117) (lf 125354526933016) (lf 125906229502117) (lf 125906229502117)) (lf 16980091037) (lf 6778806307) (lf 3162411)))) (node (node (node (node (lf 1597575) (lf 3473719) (lf 1597575) (lf 1597575)) (node (lf 127004935774371) (lf 102266661453876) (lf 127004935774371) (lf 127004935774371)) (lf 17114325175) (lf 1892455)) (node (node (lf 270353) (lf 3440993) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 136354743648356) (lf 15906218155) (lf 15906218155)) (lf 56629748359235) (lf 139104396091565)) (node (node (lf 18143619768341) (lf 57349) (lf 18143619768341) (lf 18143619768341)) (lf 11363464594523139899412) (lf 14966972615) (lf 140754200232120)) (node (node (lf 10805829783) (lf 16107233392) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 8389353501) (lf 3326221))) (node (node (node (lf 188423) (lf 3277119) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 125356540198966) (lf 26940786663433) (lf 26940786663433)) (lf 17248542905) (lf 130857387475110)) (node (node (lf 1220755) (lf 3457383) (lf 1220755) (lf 1220755)) (lf 7449600047) (lf 44535120437257) (lf 17114734831)) (node (node (lf 7969822186296669536392) (lf 12482723845) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11437260579666835947558) (lf 131955422757008) (lf 210015244501054)) (node (node (lf 1335331) (lf 12483436602) (lf 1335331) (lf 1335331)) (lf 855787295844155546) (lf 8523604047) (lf 3277079))) (node (node (node (lf 630789) (lf 3375433) (lf 630789) (lf 630789)) (node (lf 128104447385737) (lf 14227767368) (lf 128104447385737) (lf 128104447385737)) (lf 4765294659) (lf 16040960203)) (node (node (lf 99516339626131) (lf 3457393) (lf 99516339626131) (lf 99516339626131)) (lf 11215841098488869093392) (lf 981897982156300482) (lf 1974385)) (node (node (lf 120407194820755) (lf 16643981317) (lf 120407194820755) (lf 120407194820755)) (lf 31339772813337) (lf 118761551593620) (lf 17249067249)) (node (node (lf 55528357437477) (lf 16912449553) (lf 55528357437477) (lf 55528357437477)) (lf 12685107373) (lf 1144036915530088654) (lf 3309861))) (node (node (node (lf 385055) (lf 3490133) (lf 385055) (lf 385055)) (node (lf 12550791339) (lf 139652204838996) (lf 12550791339) (lf 12550791339)) (lf 46734412161093) (lf 13429734148748914294828)) (node (node (lf 47832446984211) (lf 3187075) (lf 47832446984211) (lf 47832446984211)) (lf 3691405347) (lf 1695823) (lf 9445818464106941382832)) (node (node (lf 12684861595) (lf 12214919222) (lf 12684861595) (lf 12684861595)) (lf 12416639145) (lf 136903762026649) (lf 3350935)) (node (node (lf 8412526040113757855876) (lf 138548666662936) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1564735) (lf 1876069) (lf 3309867))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 286725) (lf 286725)) (node (lf 30239724216359) (lf 11274879016) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705567) (lf 1603340847750594596)) (node (node (lf 1433745) (lf 3473751) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 136353804124246) (lf 3020251173) (lf 3020251173)) (lf 97926681079912863791333380) (lf 16175177933)) (node (node (lf 84023517546408279781031942) (lf 3441021) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 31339638579237) (lf 6375989319) (lf 3080313)) (node (node (lf 1302559) (lf 14227767303) (lf 1302559) (lf 1302559)) (lf 136901614297241) (lf 1794139) (lf 3547567))) (node (node (node (lf 1089541) (lf 3277113) (lf 1089541) (lf 1089541)) (node (lf 127005338427555) (lf 125356405981236) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866551) (lf 1612349146651181126)) (node (node (lf 1450129) (lf 3228003) (lf 1450129) (lf 1450129)) (node (lf 15906349229) (lf 138553901154406) (lf 15906349229) (lf 15906349229)) (lf 56630687948871) (lf 69826572574823)) (node (node (lf 18143619751945) (lf 1187845) (lf 18143619751945) (lf 18143619751945)) (lf 103366442524820) (lf 5436465225) (lf 208915598770236)) (node (node (lf 12819095703) (lf 17046683655) (lf 12819095703) (lf 12819095703)) (lf 34638576115739) (lf 1024029) (lf 3293455))) (node (node (node (lf 1368199) (lf 3490115) (lf 1368199) (lf 1368199)) (node (lf 10920724715757726105608) (lf 139650191573046) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12685025441) (lf 132506789404841)) (node (node (lf 46730922074131) (lf 3309933) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 1477224663142137864) (lf 132507192058031)) (node (node (lf 50031738724379) (lf 14228168788) (lf 50031738724379) (lf 50031738724379)) (lf 105015777091751) (lf 1794263) (lf 141304358756543)) (node (node (lf 3422871587) (lf 14362001425) (lf 3422871587) (lf 3422871587)) (lf 33539064504349) (lf 69825364451407) (lf 3490073))) (node (node (node (lf 1417361) (lf 3195211) (lf 1417361) (lf 1417361)) (node (lf 8560118005452542083208) (lf 16107044936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 130857723052202)) (node (node (lf 117110136348821) (lf 3473779) (lf 117110136348821) (lf 117110136348821)) (lf 16174686383) (lf 7315529805) (lf 1657386792527724592)) (node (node (lf 981886983952621714) (lf 17046741118) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339638497305) (lf 188022797295638) (lf 1157564759124410608)) (node (node (lf 99517145063587) (lf 98966247473176) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021045) (lf 778321) (lf 3309863)))) (node (node (node (node (lf 548883) (lf 3424565) (lf 548883) (lf 548883)) (node (lf 56628540137507) (lf 125355600674856) (lf 56628540137507) (lf 56628540137507)) (lf 11732696719070832476190) (lf 130307766132901)) (node (node (lf 1695879) (lf 3440987) (lf 1695879) (lf 1695879)) (node (lf 4094042157) (lf 126458467762266) (lf 4094042157) (lf 4094042157)) (lf 125908377247941) (lf 15906676909)) (node (node (lf 118209782161559) (lf 3359103) (lf 118209782161559) (lf 118209782161559)) (lf 33538930286613) (lf 14027448523) (lf 25233924152)) (node (node (lf 6375612447) (lf 14630469639) (lf 6375612447) (lf 6375612447)) (lf 101716973658265) (lf 122060489179290) (lf 3227913))) (node (node (node (lf 565253) (lf 3440955) (lf 565253) (lf 565253)) (node (lf 8486285992611741450374) (lf 138550545711156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551833759) (lf 13208364209366475784230)) (node (node (lf 1812111379) (lf 3424613) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 139654083887216) (lf 4228259887) (lf 4228259887)) (lf 127008023044291) (lf 69826572574767)) (node (node (lf 10330428900450345598984) (lf 10201636888) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1499191) (lf 62127843418185) (lf 17181941948)) (node (node (lf 1318945) (lf 11274616849) (lf 1318945) (lf 1318945)) (lf 11584834534455804051482) (lf 1826911) (lf 3178773))) (node (node (node (lf 79790579942186610048679940) (lf 3293509) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447402149) (lf 119859250413626) (lf 128104447402149) (lf 128104447402149)) (lf 855787295642878112) (lf 136904835899561)) (node (node (lf 29139004497941) (lf 3244399) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 1486237360156401730) (lf 16040911055)) (node (node (lf 10404368998033204142098) (lf 14630821978) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465954168998) (lf 1794195) (lf 1153061708313116862)) (node (node (lf 11476983971) (lf 15301640209) (lf 11476983971) (lf 11476983971)) (lf 68723570810925) (lf 122610245099727) (lf 3178785))) (node (node (node (lf 1679493) (lf 3359055) (lf 1679493) (lf 1679493)) (node (lf 32438747504683) (lf 117661971955796) (lf 32438747504683) (lf 32438747504683)) (lf 1630403) (lf 68727060930661)) (node (node (lf 1237015) (lf 3375481) (lf 1237015) (lf 1237015)) (lf 16174686377) (lf 14027432139) (lf 141303419347177)) (node (node (lf 4093911069) (lf 10200743943) (lf 4093911069) (lf 4093911069)) (lf 11511025036863824265240) (lf 14564384919) (lf 3219847)) (node (node (lf 99517413531813) (lf 116558433779736) (lf 99517413531813) (lf 99517413531813)) (lf 12685058205) (lf 193520355377184) (lf 3457321)))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 138549740404776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 17114325179) (lf 127558718357668)) (node (node (lf 927837191354318982) (lf 3318163) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315365933) (lf 139652607492186) (lf 7315365933) (lf 7315365933)) (lf 8412670172895966150788) (lf 132507057823949)) (node (node (lf 7895918115861830975622) (lf 3473791) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11363464596172608782372) (lf 13893198023) (lf 136904835801273)) (node (node (lf 6375596055) (lf 15435874311) (lf 6375596055) (lf 6375596055)) (lf 16711622825) (lf 745501) (lf 3244301))) (node (node (node (lf 1613957) (lf 3195197) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 116560447045686) (lf 1384489) (lf 1384489)) (lf 12819341473) (lf 130857454854310)) (node (node (lf 10109040946669330530323) (lf 3359079) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 7449468971) (lf 44535120453701) (lf 13503584177088541343790)) (node (node (lf 6789122479188201341064) (lf 12080685108) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638307680279) (lf 132505178595533) (lf 69826438225983)) (node (node (lf 10805829785) (lf 12214255633) (lf 10805829785) (lf 10805829785)) (lf 105015911211163) (lf 6376054863) (lf 3162391))) (node (node (node (lf 756683911430455428) (lf 3227975) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101716705222821) (lf 136351925076026) (lf 101716705222821) (lf 101716705222821)) (lf 1153025970560958624) (lf 1117020816129425576)) (node (node (lf 83417800140907063963435012) (lf 3375473) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 62125695688749) (lf 13893198019) (lf 140203773452495)) (node (node (lf 120407060603027) (lf 15436128358) (lf 120407060603027) (lf 120407060603027)) (lf 104465886920854) (lf 14564368581) (lf 17249067261)) (node (node (lf 55528088969251) (lf 16107315312) (lf 55528088969251) (lf 55528088969251)) (lf 11658900734477227950108) (lf 140202699612319) (lf 3293473))) (node (node (node (lf 918828892453732484) (lf 3391829) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11611234467) (lf 131955623329876) (lf 11611234467) (lf 11611234467)) (lf 55530236715075) (lf 68727060930605)) (node (node (lf 47830836387863) (lf 3473785) (lf 47830836387863) (lf 47830836387863)) (lf 3557187619) (lf 15906513101) (lf 9445818464107210014896)) (node (node (lf 499741) (lf 12080021511) (lf 499741) (lf 499741)) (lf 101717107974313) (lf 136903762043093) (lf 3285391)) (node (node (lf 6641602578041397330052) (lf 126454038577176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971885) (lf 6913024067) (lf 3195179)))) (node (node (node (node (lf 1335443) (lf 3506487) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 12080185396) (lf 100617059377319) (lf 100617059377319)) (lf 17114325167) (lf 61029808365639)) (node (node (lf 401425) (lf 3473761) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 138553766936676) (lf 11879686309) (lf 11879686309)) (lf 47834058006599) (lf 139104127590605)) (node (node (lf 13745439023113) (lf 1105925) (lf 13745439023113) (lf 13745439023113)) (lf 11363464596172608667668) (lf 16040714439) (lf 136904768684216)) (node (node (lf 14966595743) (lf 16643981319) (lf 14966595743) (lf 14966595743)) (lf 34638710399027) (lf 696397) (lf 3162383))) (node (node (node (lf 319495) (lf 3309887) (lf 319495) (lf 319495)) (node (lf 31339370061861) (lf 126456051843126) (lf 31339370061861) (lf 31339370061861)) (lf 12819243169) (lf 132506789404901)) (node (node (lf 10403111059) (lf 3506535) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 1477224663142154308) (lf 16175194319)) (node (node (lf 7969822190145161576584) (lf 12483338298) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11437260579666835947542) (lf 1761493) (lf 1720444884026638398)) (node (node (lf 2617548835) (lf 589841) (lf 2617548835) (lf 2617548835)) (lf 103366643761306) (lf 8523603999) (lf 3375385))) (node (node (node (lf 368669) (lf 3408201) (lf 368669) (lf 368669)) (node (lf 128105521225897) (lf 14362001480) (lf 128105521225897) (lf 128105521225897)) (lf 6644342851) (lf 16040960171)) (node (node (lf 117110136283283) (lf 3482023) (lf 117110136283283) (lf 117110136283283)) (lf 11216124826914795126800) (lf 1679437) (lf 62129722499121)) (node (node (lf 120409073901723) (lf 16644087928) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136309) (lf 1761367) (lf 141304224751857)) (node (node (lf 55528894308389) (lf 16912621692) (lf 55528894308389) (lf 55528894308389)) (lf 12685107357) (lf 1004422578034032798) (lf 3162407))) (node (node (node (lf 647199) (lf 3539285) (lf 647199) (lf 647199)) (node (lf 12550758563) (lf 119861129461846) (lf 12550758563) (lf 12550758563)) (lf 55530505183301) (lf 13429788193594314162220)) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (lf 3691405331) (lf 5436465223) (lf 9445818463007429755056)) (node (node (lf 10805813397) (lf 12482723847) (lf 10805813397) (lf 10805813397)) (lf 12416639129) (lf 136354006221012) (lf 3416479)) (node (node (lf 1368103) (lf 139648178307096) (lf 1368103) (lf 1368103)) (lf 34638576148527) (lf 59930162520101) (lf 3178801))))) (node (node (node (node (node (lf 548869) (lf 3326257) (lf 548869) (lf 548869)) (node (lf 56628003282983) (lf 116559507521576) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672815) (lf 1603336999258325028)) (node (node (lf 1695889) (lf 3490135) (lf 1695889) (lf 1695889)) (node (lf 4094009387) (lf 138552827412566) (lf 4094009387) (lf 4094009387)) (lf 97926681115943859833552900) (lf 16175177901)) (node (node (lf 100615582834835) (lf 3473789) (lf 100615582834835) (lf 100615582834835)) (lf 33538661834789) (lf 7449731143) (lf 25233924152)) (node (node (lf 2214846491) (lf 14228185172) (lf 2214846491) (lf 2214846491)) (lf 12416622761) (lf 1558297154224209946) (lf 3383707))) (node (node (node (lf 73733) (lf 3309881) (lf 73733) (lf 73733)) (node (lf 127005875298467) (lf 126455917625396) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866543) (lf 1612349146651181094)) (node (node (lf 1712273) (lf 3309923) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 139653412798566) (lf 1433647) (lf 1433647)) (lf 98530627489893313900199942) (lf 62129856897103)) (node (node (lf 31337759285257) (lf 1089553) (lf 31337759285257) (lf 31337759285257)) (lf 101167217803412) (lf 62127843434569) (lf 141304224653501)) (node (node (lf 14966579351) (lf 17046757502) (lf 14966579351) (lf 14966579351)) (lf 34638576050203) (lf 8389304397) (lf 3326223))) (node (node (node (lf 1630343) (lf 3178821) (lf 1630343) (lf 1630343)) (node (lf 10920724719606218145800) (lf 12482838586) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 17248526513) (lf 136904835915945)) (node (node (lf 29139004465171) (lf 3342701) (lf 29139004465171) (lf 29139004465171)) (lf 12819226795) (lf 1663051) (lf 140203907735759)) (node (node (lf 50031738740763) (lf 14362001413) (lf 50031738740763) (lf 50031738740763)) (lf 101717107859607) (lf 1761475) (lf 140754603065566)) (node (node (lf 6644129827) (lf 14362484822) (lf 6644129827) (lf 6644129827)) (lf 68723570860085) (lf 69825364451359) (lf 3162395))) (node (node (node (lf 1679505) (lf 3244363) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123400) (lf 16643981384) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 15839346858)) (node (node (lf 6641530511650192507012) (lf 3506547) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879686313) (lf 630853) (lf 141303419363561)) (node (node (lf 1286173) (lf 1187847) (lf 1286173) (lf 1286173)) (lf 66524279119913) (lf 188022327394326) (lf 3162371)) (node (node (lf 125905424130211) (lf 100065759117336) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021037) (lf 778273) (lf 3375401)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473717) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540203047) (lf 126455112319016) (lf 56628540203047) (lf 56628540203047)) (lf 12819325111) (lf 128108474179749)) (node (node (lf 1433759) (lf 3178845) (lf 1433759) (lf 1433759)) (node (lf 7315267629) (lf 131956025983066) (lf 7315267629) (lf 7315267629)) (lf 954875284410613892) (lf 16980484301)) (node (node (lf 100615985488019) (lf 3383707) (lf 100615985488019) (lf 100615985488019)) (lf 31339638464533) (lf 14027448519) (lf 141303956185305)) (node (node (lf 2080595991) (lf 14630838362) (lf 2080595991) (lf 2080595991)) (lf 136901614280873) (lf 745557) (lf 3293449))) (node (node (node (lf 1122437) (lf 3506491) (lf 1122437) (lf 1122437)) (node (lf 8486322021408760414342) (lf 139650057355316) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9371806279240076607646) (lf 131407277777063)) (node (node (lf 1812127763) (lf 3457381) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 138555109113976) (lf 7449485359) (lf 7449485359)) (lf 127008023109831) (lf 69826438291535)) (node (node (lf 10330428900450345582600) (lf 11274616837) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 34638441930791) (lf 7583965261) (lf 16980476092)) (node (node (lf 2214846489) (lf 11275477032) (lf 2214846489) (lf 2214846489)) (lf 11584825526706189451290) (lf 6376087639) (lf 3195157))) (node (node (node (lf 79791760533807327459983364) (lf 3342661) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716705222823) (lf 125356808634426) (lf 101716705222823) (lf 101716705222823)) (lf 1153025970829459632) (lf 136905372803241)) (node (node (lf 46731190542357) (lf 3285391) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 13893214411) (lf 16040911023)) (node (node (lf 102815008792731) (lf 15301640197) (lf 102815008792731) (lf 102815008792731)) (lf 104465954168982) (lf 981902380739608722) (lf 140203706269886)) (node (node (lf 93469629776035) (lf 15302008932) (lf 93469629776035) (lf 93469629776035)) (lf 68723570810909) (lf 140202699612375) (lf 3211553))) (node (node (node (lf 1417373) (lf 3178833) (lf 1417373) (lf 1417373)) (node (lf 32438613270563) (lf 119860995244116) (lf 32438613270563) (lf 32438613270563)) (lf 1663171) (lf 62129722662989)) (node (node (lf 30238247673875) (lf 3408249) (lf 30238247673875) (lf 30238247673875)) (lf 8855234388183685070992) (lf 13758980293) (lf 132507057856721)) (node (node (lf 270365) (lf 10201653272) (lf 270365) (lf 270365)) (lf 11511308765289750364184) (lf 14967038103) (lf 3227907)) (node (node (lf 125905692598437) (lf 117657945423896) (lf 125905692598437) (lf 125905692598437)) (lf 16980091061) (lf 6913040483) (lf 3506473)))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 139649252048936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12819292335) (lf 129757741613220)) (node (node (lf 1187857) (lf 3375457) (lf 1187857) (lf 1187857)) (node (lf 11879686315) (lf 126459138850916) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 132507057823917)) (node (node (lf 7896026205551422750854) (lf 3506559) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11363464596172608782356) (lf 14966972619) (lf 140754200363224)) (node (node (lf 6375858207) (lf 15436144742) (lf 6375858207) (lf 6375858207)) (lf 16711622809) (lf 8389353557) (lf 3260685))) (node (node (node (lf 1105927) (lf 3277117) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 117659958689846) (lf 26940786663461) (lf 26940786663461)) (lf 17248542909) (lf 1071984270166769830)) (node (node (lf 10134659219) (lf 3408231) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 40136939708425) (lf 13503584176538181550126)) (node (node (lf 7969714099905612644488) (lf 12214255621) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 30239992635415) (lf 114912791199888) (lf 210015244632158)) (node (node (lf 10805813401) (lf 12215001142) (lf 10805813401) (lf 10805813401)) (lf 104466222637226) (lf 8523604055) (lf 3211543))) (node (node (node (lf 237573) (lf 3260743) (lf 237573) (lf 237573)) (node (lf 128104984289445) (lf 138550948364346) (lf 128104984289445) (lf 128104984289445)) (lf 1153024871049330848) (lf 1117024664621465768)) (node (node (lf 83418980732527781374738436) (lf 3408241) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62125695688745) (lf 14698537163) (lf 140203773452463)) (node (node (lf 120409073885339) (lf 16107044869) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 14564368533) (lf 141304358969585)) (node (node (lf 55528894275619) (lf 16643981329) (lf 55528894275619) (lf 55528894275619)) (lf 11658900734477227884572) (lf 140202699579599) (lf 3195173))) (node (node (node (lf 253969) (lf 3424597) (lf 253969) (lf 253969)) (node (lf 12550774955) (lf 136353669906516) (lf 12550774955) (lf 12550774955)) (lf 55530505150531) (lf 68726792429645)) (node (node (lf 47832447000599) (lf 3506553) (lf 47832447000599) (lf 47832447000599)) (lf 3557187603) (lf 15906480325) (lf 8892402629997261095088)) (node (node (lf 10805813403) (lf 12080701492) (lf 10805813403) (lf 10805813403)) (lf 101717107974297) (lf 119311441764505) (lf 3293443)) (node (node (lf 8412490009117514285188) (lf 131951596797976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100905971869) (lf 6913024035) (lf 3244331)))) (node (node (node (node (lf 1597587) (lf 3522871) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 116560312827956) (lf 127005338443943) (lf 127005338443943)) (lf 17114325151) (lf 61029808365607)) (node (node (lf 663569) (lf 3490145) (lf 663569) (lf 663569)) (node (lf 15906250925) (lf 139653278580836) (lf 15906250925) (lf 15906250925)) (lf 56630151028807) (lf 139104127590573)) (node (node (lf 31337759301653) (lf 1089543) (lf 31337759301653) (lf 31337759301653)) (lf 103916265447589) (lf 16040845519) (lf 1153058409375531192)) (node (node (lf 10671579287) (lf 16644104312) (lf 10671579287) (lf 10671579287)) (lf 34638710399003) (lf 1024085) (lf 3211535))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 89462576903014139050622984) (lf 131953610063926) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 17248542897) (lf 136904835916005)) (node (node (lf 1237139) (lf 3539303) (lf 1237139) (lf 1237139)) (lf 11879702695) (lf 12101424440460528091144) (lf 16175194287)) (node (node (lf 7969822190145161560200) (lf 589829) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437233557518980268054) (lf 1794261) (lf 1720444884026638398)) (node (node (lf 2885984291) (lf 1187912) (lf 2885984291) (lf 2885984291)) (lf 104466155389082) (lf 52232909938767) (lf 3408153))) (node (node (node (lf 630829) (lf 3424585) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 14630469704) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033746499) (lf 15906463915)) (node (node (lf 99516339658901) (lf 3359091) (lf 99516339658901) (lf 99516339658901)) (lf 11216124826914660876304) (lf 630859) (lf 1657386792662171728)) (node (node (lf 120409073868947) (lf 16912449541) (lf 120409073868947) (lf 120409073868947)) (lf 31339772715033) (lf 52232641372183) (lf 17249050873)) (node (node (lf 55528894341157) (lf 17046683665) (lf 55528894341157) (lf 55528894341157)) (lf 16980091067) (lf 1144036915530088606) (lf 3211559))) (node (node (node (lf 647215) (lf 3359063) (lf 647215) (lf 647215)) (node (lf 837765199746654370) (lf 125358687682646) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042054213) (lf 13429788191944442740780)) (node (node (lf 84022336846697872777953286) (lf 3375485) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959840803) (lf 6376005711) (lf 811059)) (node (node (lf 12684894365) (lf 12483354682) (lf 12684894365) (lf 12684894365)) (lf 16711622839) (lf 119311374647448) (lf 3449251)) (node (node (lf 25841275035683) (lf 98967321215016) (lf 25841275035683) (lf 25841275035683)) (lf 34638576148511) (lf 55531981545509) (lf 3211569))))) (node (node (node (node (node (lf 155655) (lf 3375413) (lf 155655) (lf 155655)) (node (lf 56628540153895) (lf 117659019165736) (lf 56628540153895) (lf 56628540153895)) (lf 69823216672799) (lf 1603340847750348836)) (node (node (lf 1302663) (lf 3539287) (lf 1302663) (lf 1302663)) (node (lf 7315234859) (lf 139652339056726) (lf 7315234859) (lf 7315234859)) (lf 125907840311491) (lf 16980484325)) (node (node (lf 118207768879251) (lf 3506557) (lf 118207768879251) (lf 118207768879251)) (lf 29140480991253) (lf 7449862223) (lf 25233924152)) (node (node (lf 2214846487) (lf 14362001415) (lf 2214846487) (lf 2214846487)) (lf 12416622745) (lf 14967070923) (lf 3178761))) (node (node (node (lf 172037) (lf 3359035) (lf 172037) (lf 172037)) (node (lf 127005875364007) (lf 131953475846196) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866527) (lf 1612345298024710182)) (node (node (lf 1204243) (lf 3375461) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 136355548954736) (lf 3288719403) (lf 3288719403)) (lf 98531217785703672605851654) (lf 62129856897071)) (node (node (lf 10330428900450345598996) (lf 1187973) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103366241058964) (lf 7583965263) (lf 17181941996)) (node (node (lf 14966841503) (lf 10200743953) (lf 14966841503) (lf 14966841503)) (lf 32439015923739) (lf 8389304349) (lf 3358995))) (node (node (node (lf 1122313) (lf 3195205) (lf 1122313) (lf 1122313)) (node (lf 10920724719606218129416) (lf 116560715481146) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 17248526497) (lf 136905372803301)) (node (node (lf 46731190509587) (lf 3162479) (lf 46731190509587) (lf 46731190509587)) (lf 16040452267) (lf 1486230763086635074) (lf 140203907735727)) (node (node (lf 50031738707987) (lf 14362386518) (lf 50031738707987) (lf 50031738707987)) (lf 105015642742935) (lf 1761427) (lf 140754603065534)) (node (node (lf 11208532131) (lf 14630469649) (lf 11208532131) (lf 11208532131)) (lf 68723570860077) (lf 69825364418639) (lf 3195163))) (node (node (node (lf 1286277) (lf 3260747) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034107016) (lf 16912449608) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1614019) (lf 15973564586)) (node (node (lf 7822122132367603810436) (lf 3539315) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132503030833321) (lf 7315497029) (lf 132507192074417)) (node (node (lf 4093878299) (lf 1105937) (lf 4093878299) (lf 4093878299)) (lf 66524279119897) (lf 1540282755446259734) (lf 3187075)) (node (node (lf 125905692565667) (lf 102264782405656) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021021) (lf 6376005665) (lf 3408169)))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 131952670539816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12819325103) (lf 129757943210180)) (node (node (lf 1695903) (lf 3277149) (lf 1695903) (lf 1695903)) (node (lf 4094009381) (lf 136354072559706) (lf 4094009381) (lf 4094009381)) (lf 1026932878448541828) (lf 16980484269)) (node (node (lf 118209782145171) (lf 3408255) (lf 118209782145171) (lf 118209782145171)) (lf 33538661720085) (lf 14966989007) (lf 141303956185273)) (node (node (lf 4228112411) (lf 15301640199) (lf 4228112411) (lf 4228112411)) (lf 136901614280857) (lf 745549) (lf 3178765))) (node (node (node (lf 1220741) (lf 3522875) (lf 1220741) (lf 1220741)) (node (lf 8486322024707362447494) (lf 102266795671606) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12819341497) (lf 128108608413863)) (node (node (lf 3422740499) (lf 3506533) (lf 3422740499) (lf 3422740499)) (node (lf 3154468903) (lf 139654620758136) (lf 3154468903) (lf 3154468903)) (lf 963883583311200390) (lf 69826438291503)) (node (node (lf 119307817394327) (lf 11275378728) (lf 119307817394327) (lf 119307817394327)) (lf 31339772698647) (lf 7583965257) (lf 140754468831420)) (node (node (lf 2214830105) (lf 12080021521) (lf 2214830105) (lf 2214830105)) (lf 11584834533905444192282) (lf 6376087631) (lf 3227925))) (node (node (node (lf 79791760605864921497911300) (lf 3162439) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104984289447) (lf 126456320278586) (lf 128104984289447) (lf 128104984289447)) (lf 1153025970829459616) (lf 1117024664621465828)) (node (node (lf 46732801155093) (lf 3309935) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 13758980291) (lf 17114718415)) (node (node (lf 120407194837147) (lf 15301910628) (lf 120407194837147) (lf 120407194837147)) (lf 101167352037526) (lf 1744981) (lf 141304359002361)) (node (node (lf 1351717) (lf 15435874321) (lf 1351717) (lf 1351717)) (lf 11658617006051033448476) (lf 122610245099679) (lf 3244321))) (node (node (node (lf 1679517) (lf 3342673) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 125358553464916) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1613893) (lf 62129722662957)) (node (node (lf 47830433718291) (lf 3424633) (lf 47830433718291) (lf 47830433718291)) (lf 3691421747) (lf 15906480331) (lf 132507057856689)) (node (node (lf 4093878293) (lf 11274616839) (lf 4093878293) (lf 4093878293)) (lf 11511308765289750265880) (lf 122609976533143) (lf 3252619)) (node (node (lf 125906229469349) (lf 119856968712216) (lf 125906229469349) (lf 125906229469349)) (lf 16980091053) (lf 6778806339) (lf 3522857)))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 100616656707747) (lf 100067638165556) (lf 100616656707747) (lf 100616656707747)) (lf 12819292319) (lf 1062977070777794724)) (node (node (lf 139273) (lf 3408225) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 131956697071716) (lf 11611234469) (lf 11611234469)) (lf 47833655337027) (lf 139104396091597)) (node (node (lf 1253401) (lf 3539327) (lf 1253401) (lf 1253401)) (lf 11363446580124630417428) (lf 16040714443) (lf 140754200363192)) (node (node (lf 10805829787) (lf 16107044871) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 8389353549) (lf 3293453))) (node (node (node (lf 73735) (lf 3309885) (lf 73735) (lf 73735)) (node (lf 31338833174565) (lf 119858981978166) (lf 31338833174565) (lf 31338833174565)) (lf 12819308721) (lf 127558852591782)) (node (node (lf 10403094675) (lf 3424615) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 44535120453641) (lf 16175194343)) (node (node (lf 7969822190145161576596) (lf 12214902838) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638307581975) (lf 131955422773392) (lf 210015244632126)) (node (node (lf 725166411895472272) (lf 12482723857) (lf 725166411895472272) (lf 725166411895472272)) (lf 104466222637210) (lf 6376054815) (lf 3227927))) (node (node (node (lf 368645) (lf 3342663) (lf 368645) (lf 368645)) (node (lf 128105521160357) (lf 139650460008506) (lf 128105521160357) (lf 128105521160357)) (lf 1597507) (lf 1117024664621449384)) (node (node (lf 99516071190675) (lf 3441009) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672361) (lf 14698504387) (lf 9372026984762097385646)) (node (node (lf 102815008776339) (lf 16107217008) (lf 102815008776339) (lf 102815008776339)) (lf 31339772813353) (lf 119311307415701) (lf 17249067257)) (node (node (lf 29140078370853) (lf 16644186232) (lf 29140078370853) (lf 29140078370853)) (lf 12685107381) (lf 140202699579551) (lf 3227941))) (node (node (node (lf 385031) (lf 3473749) (lf 385031) (lf 385031)) (node (lf 11745452195) (lf 138552693194836) (lf 11745452195) (lf 11745452195)) (lf 55531042021443) (lf 68726792429613)) (node (node (lf 47830836371475) (lf 3539321) (lf 47830836371475) (lf 47830836371475)) (lf 3959873587) (lf 1062963875027697860) (lf 9445818464107209818288)) (node (node (lf 10537361557) (lf 12214255623) (lf 10537361557) (lf 10537361557)) (lf 136901614297269) (lf 136903762043033) (lf 3326211)) (node (node (lf 8412526040113556504708) (lf 136349643374616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298010295745849426076) (lf 13060754226330580041762) (lf 3260715)))) (node (node (node (node (lf 1597603) (lf 3178809) (lf 1597603) (lf 1597603)) (node (lf 127005875314855) (lf 117659824472116) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309487) (lf 56631493189671)) (node (node (lf 1187977) (lf 3514795) (lf 1187977) (lf 1187977)) (node (lf 12684992677) (lf 131956831289446) (lf 12684992677) (lf 12684992677)) (lf 56630687899719) (lf 9298240007367613317292)) (node (node (lf 18143619768329) (lf 1106053) (lf 18143619768329) (lf 18143619768329)) (lf 846777897163456660) (lf 8781650092566125297862) (lf 2072701)) (node (node (lf 12819095707) (lf 16912449543) (lf 12819095707) (lf 12819095707)) (lf 33539064487963) (lf 696349) (lf 3244303))) (node (node (node (lf 1122439) (lf 3547567) (lf 1122439) (lf 1122439)) (node (lf 10920724719606218145828) (lf 136351656640566) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 17248542881) (lf 128108608659625)) (node (node (lf 1220629) (lf 3195245) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 1477220814650114056) (lf 140203907735783)) (node (node (lf 1269787) (lf 1089608) (lf 1269787) (lf 1269787)) (lf 11437260579666835849238) (lf 1745091) (lf 141304358887647)) (node (node (lf 6644080675) (lf 14227767313) (lf 6644080675) (lf 6644080675)) (lf 1548349) (lf 69825364451415) (lf 3424537))) (node (node (node (lf 9887797121271134814212) (lf 3457353) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123428) (lf 15301640264) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644359235) (lf 15973843146)) (node (node (lf 117108525703317) (lf 3391859) (lf 117108525703317) (lf 117108525703317)) (lf 11879702697) (lf 5436448837) (lf 1657386792662171696)) (node (node (lf 837756402579759250) (lf 16912523388) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136297) (lf 188022797295686) (lf 17249050865)) (node (node (lf 88253503491431971867082756) (lf 17046839422) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665325) (lf 1144036915530023070) (lf 3227943))) (node (node (node (lf 9961593105864873607174) (lf 3408215) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1417261) (lf 126458199326806) (lf 1417261) (lf 1417261)) (lf 55531042086981) (lf 16175177957)) (node (node (lf 84023517438318590189256710) (lf 3391869) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959840787) (lf 7449747535) (lf 24831082546)) (node (node (lf 12684861589) (lf 589831) (lf 12684861589) (lf 12684861589)) (lf 101717107875993) (lf 136354006220952) (lf 3482023)) (node (node (lf 30239321546787) (lf 100066832859176) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705591) (lf 59930162274341) (lf 3244337))))))
set_option maxRecDepth 524288 in
private def p2439673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23b43bd8809062e24c41c28b63129a07bc028826296c717b45aa4b618056009449e870911e61dfc42f8b5f897e125431b4b5d925a00ac0128b5d12a21c24479877f10be24f425f84c30c3e14bc5aa89550c9225325aec02b004a190c49e89550e1223cc3bf885f16b714bc2614b598c462d5e58e88ea96ab00ac014860516a72c0c3844b4d91de23c446b47f78fee052a5a3c5ed0c092ce642f88db11e52cb63fd87df8ece1fc4138450991d21f7a265c37d0e2d0c4635b863284df2d3438b400584de07ec090818d01d601544908029004a000448c831101ea24d400289590a12091c3f287e70f0a1dec4858809165a24e40a484cb0f8e0d4c27c876b07f2108c3ce896100fe0adc39b4b2d96462ca65a8893090d70bc418b450983f624d45a382a9164624c402a892100022464284807f0f3a1dac3e3814905e22cc459c8867875218863c288268a1313e428444cb89960d4a284c92312360df41a88417082a024a002c121005200940028b288997248c48d8421083e024a002c2a9062203d449a8121031a03ac02a89210006000448c800500fe1e743cf876b0ede1f1c3ef870b02960854475878510fa242c0fd85ad0abe188439a896108320d4a002c18d165a001402cc78511d61c22002c2a9031a016402b805512420014000886b10fa2cec0a587c50f921d9c3b987fb10ce0b6c35284cb0a112cb615480550006000448c82150fb61f743b3876b0ff61f1c385814b11d623bc2de87850efa21f448588d70abe13ec282873512c2015c49082db0b221b744ae8b218cd221563a98726862309bc0fd8121031a03ac02a8029004a000448c8311126a040c3da87b70f721dac3b787730f8e1e7c3f0885502922c844ac8b2312622d44404877b0fce2cb41234b5185e22d3e0148027062d2d2e1be8718965b07ec591893105e2248448c82a900fe2cc459c8785165a2d1e1fc837d06a12cc616881ab077e0f144ae837d0eba1152596c2d10356209c48583a9077e0df45a384549643248448c8b21040a2cb403f4b29848e0e861d087ea964300ac0148025000a000c48c821500fa0aa449e84a9048e214e25f83a5874e1fb2188c26f0242063419a8337040e080c59883a512b224f416881ab00aa24840158029004e0094002800112320c4403f879d0f3e1dac3b787c710a6052c25484bf10b2216c3c2877b121620242f28b2916950c4616881ab0052009c590885910b61e143bd8827121620245a783a9062224e44988b4707ae0e2422a4b4f85a206ac0148027077e2d1c22a8b4d87122d2e18b8930969318f438a4b478eae1d844b08955166f1aa439b43a5831a04841018207127a0e94490802b004a001448c807f0f3e1dbc429870b095223d4599c4bf074f1e0443043a582422c8442f83a18efe23cc38442af8d0e1ca2137c1fb055e0e945998207126a063413783a1074e04840758029004e009412387e70fd61dec3bf880911e62cda5a2c41912c12d06251855f0a0e188a599c3a5031a0abc02b800312322d045994b43910223c44884b41824203d45984b3f87122cd63b08716966324840158029004a001448c82470fda1e04430893d164212fc03f84a9165f1e7c592c8e910a50e960c682af04de0e841d381fb024203ac02b80551242000c0008919164a052c1d289351662251459a8b390f0a21f459d807f165e1e7259ec93d093e12fa59dc5bd0946157a59cc029004e201c4758b37862224c4591870912b12cd6157805700062464599c215165e1f72598c2af00ae000c00089190ab6040c3da8b2f8ed61fcc13843a580aa063400082af164a052c090892100560094002891901ea081c1d28959165e01fc3cf876f10a61c2c25488f30efe217c25f893c965f0484596c70b11e61dfc42f8b2112792cae014802706222c0638485af960220221d2c2d104de0e841d383a5035624840158029004e00940028919127a16bc03f879f0ede214c25484bf10b2216c3c2877b1216202418889310bca2ca22d7c2d1035600a40138b2110b2216c3c2877b1216202418889310b5e2ca2590c02b004a2c82594c3890e7216444b0895d0eae2c9e1f68454964b0abc02b80030fef1f243b987f704e12c8e1bb834e964312fc27d84c284df015c02a80030002052413787c9119a1fda58fc2f1078a0c4a58ec90d11652c6e23e8604963317b43014b178ce219cc02f4b158c26184427a869500e52c4e309861109ea1232585c51b16152c4636a851b01252c3e13d8666961b1adc3334b0b859a024a584c7550e892c1e2778726960b109c2128092960722a4580c90111d92bfe07d80f91589206640c8afd91b622e257dc1cf0c292be621385d70e992bde20883b695eb11dc3004af38efe22b2578c0f506752bbe3a9872a95db196c39f872895d7174c2e8809295d31dac0648ae78ed20032572c6150c1e192c0f94ae38f0a21f42af4ae18a9615240104adf8cc2199c15184ef00e52b7636886cf01252b6e3ce8ad980be2b5e3b587908ecb1d940064ad589ae1992569c00d00be1d9447c878e95a323ac567c90d10252b36459862295971a3c346807295930f5c1db4ac787fe1cda562c20b041a2b0e006807f0ed223ec3ce4ac18ed62afe3ce807e957b1df44814abb91ba24344754ab988ca197a55bc5450a8e008255ac21f0c6d2ace0f183248a13128c2d985270a11) (q (ReplayFast.packedGroup 6 0x92c14d82ed0c8e07d21cdc5b517ad08f649a823d10f6256211ec9350052009c012870711da23cc3bd877f10121fac1cd8ba712620c6c1df844f08a20de4168823c873724d41cd813f179a2f4c49c4bdd8e6a0ae42044bd3869a11041db4bcd97a625721cdc13f07362f344988b8d05e224e45edc3dd076d2f6635c8746873701544908029004e000448c87530ebe1c1c4b0895511d623b42da87850ef6242c40487390e6a0ae4354807f0f3a2e9c3b589310f8e0c5c18d839b02912f5e3838b650e712f562af85050e692f4e0148ba712622c0458f4bd18d521cd25e7c78512161ce25e6c3ed06e2113a5e5c2eb08a508f611e892c97930f8c1db4bc7897e24b424f821f12a12f163678744978323cc57e862497470ddc1a643a38efe1faa0d4c69d00e5015e02b83f9128a03ac0d483a3126a21ee1be834c87470fe40018121031a04fc02a89210052009c012800112320ccc1d1895110f625841ff84051272052456487c712621dac18b879d100e202403f87850ef616e448587e717462e245dfc24312592e8e3b087350d52255243dc029004e009443d8b938eae2e2632283930e2d0e8e1fc813f00aa24840148027000224641d1896107fe101449c81490f8e1dac3ce807f0d5a16e45648931062e201c3c2890b0e690e8e0148027004a1d5c1d1887b925a21ec5df893090f71d5c014802507121c642b9824312821fbc5dc878310f50e8e0d5839308a60bac4aa87170c9624f45c4894c8353015c1fc8945000604840c680eb00aa00a40138001123225640d4893502062e9c3da89310ed61f1c0a483a3171506a64ac80eb06662e8c4ac8029004e06a45c94b718d7e1d1a0d4c3f9035604fc5e083f9027e06a44a4838516e12f064b083ff159224e20d4c923123617340d48add0e992dc65b8844f07da2d525cec90111fd2dc63a98b558b22257202bc94516aa25640018121031a04fc0758055000224645b8893502061ecc3da87b70ece1dac3b787fb0f8e1e7c0a4805702951cf62b9871a80af00a40138025173a24b402b89511782246c0118b23044a2ada02bc92d022e015c4908029004e009430c8ba512c216c45e2893105e20c5c40388090f0a1dec48587e70e7a08f435186af05b52f161be891b00462c8c5d382c90456006c0e38321064a0fac21a80e7178715cc38c4bc192620bc45dfc317177b20243bd87e704852e961be8ba4973b0e045ce8951176f087c1a74b9d924200a40138919176e25842d88bbd12620bc418b88070f0a242c39e86ad17392ef648d802316462eee10b8ab6977300ac0138550976f0e040d5875708320d44229824f0e2d2e162b9871496e32dc45c2892c976b18f438d4bb390261e145d8c7e504852ebe014802504852eb63ab8bab87121c5a5c2c02b0052009c01282430fce2dde3bd88730aa214ec4a04b71970a24c45b889510c8a0e345bb4b858052009c177831706722b3c4034b7f8eae1c5a5b8c39316fe25845d586fd05de0bdc498893907ae0c845b881ef0c9a253449e8b8512a92eae19c88170efa24442f2873896ff2dfc17782f7126224e45cfc41315912dfe015802706722dfc40985730f0a25044388550973722a4312877b11692dfe01480270672204c3c28807062e24c45b7864b129a17b45bf4b55800604840c680eb00aa000448c8b55126a040c3da87b70ed61dbc3e3879f02922e7c5cd8950975316c439c4b9b97362e8a5d3c37106992e6e10f8b5d12620bc40148027043e2e6a5cfcba306f22e7c4b08ba588320d325aacb55174724b45d0c029004a0e861d08242973f248448c870711d61e1448587390e6e141c5ce4b5597321bf417782f7126224e41c283d716aa25340f7832097330ce419ac059102500161758454800704840c680eb000a0cd407a800296572c0418943498d721d12001c935125a07ec001895907020d3a109c75d0e55000e1098935125a07ec02a8003000224641fc82b5041e1f743b587c702920e8c1ce8b2b12620dcc1a44213926a24b40fd80550006000448c8b99173e084c3ee876b16ba1f1c49882f102912e7e5cc870911d61e1448588b310fa1bf45a080551242000448c8b5d06a624c417889390292108c3e389610ed61cdc3ce8b9d8d5e01fa5cdcb5d172520463c1881097332e345ae8930972f0e4c5cac2eb04c92e4e5c5893097231dec5c7c8ed0e0d1f861f780728ee72d943834335800a24b40fd8121031a03ac02a80030002246419a893502061ed43dc876b0ee61f1c3f08149041e0ad45ae893105e22e344ac838116a20d444038785121610642f2873912c12e36014802717171c244768b5f9202202418b4b5d86e60d3a19ac945000a24b40fd8121066a0cdc5ae895916be192c3268645127a25344aa8951171317b45c24b878f0221e25c2c02b005200942978b838986216c3bd8b81915218125bfc02b005218145bec8a711bb1e1446e86fe96f7154445688db10ed2de643c889f101d2d7e1c98b7112a224f45af893116ef2dbc38b857316eb1d744a0859d12b92dce480887296e300ac01287170eae1d8449e896112aa14bc35184c30e6e2d8442c4b5f805600a40138025062e20243bd885b16bd2dbe1c6871a96db2bcc4064b5d822e2d725b5c6a316d31c2c5b3c73716cb23ac5b0c90d12152d7649681fb1246246c014802700462d745b089510e12) (ReplayFast.packedGroup 6 0x1c7c3b187790e720fe419b83ff12720f5c3d28baf12591e961c282eb08951de62d88543129109be03f87790f4904863f5885f1241000e13780f5126a03ac00183550242218459e893106c624b401580290e2e307c5c4864b10b625444a6877b0bda2e0259ec0eb04de03d449a800302422184610878512162e8c20c896116670fe43e34b31878a0eaa430c3550052009c43089310eba1d5c3b08b7712ba25844aa89390b6a0bc41e2831910121dec49e889710d714bc2f5486197460fe43ab876118362582413c02b004a191449e8b3312a11ef6459890d10b1000e012802701d609bc07a893500062ec41be8b7712721ef4096886112620df45bb893905e200a40138025062e201c40487850ef6209c3f3885b17be307c0fd892d06a2091c1fc8b310755218613780f5126a03ac0018bb106fa00940148ba716462cf41fc841903f61e144b088b3184e24b4121886112791ef601480270f7a1f043bd877f10121fac42f892110d5218601580250fca1fb43c287811216218439c855d097d2ec649a8bf50e221d743ab8b7712ba258449c8bb112622e9c59183f903f61f1c48587850fca201c4538bd697eb24d43ae875706fa25744b08b770b6a24e45d8893110f21c6a5d8c02905e20f1458f88070f0a209c1d583f9069921e63ab896106fa00a40128ba716460fe421a81fb0e720c84485824b0f0a2ec4496426f928a09bc5f3893d06aa00ac012871717ea24c41b1892d17121934325887912a12fd63be857312821674594c7ef12b921e64aa894d0a5e30a45fa84c28efb0d5438c426f928a000c0758c2f186615cc4a0893d0efa0fe45dc887310f21dec3c0880f04de24d41be8b7717462ca449c426f979a1c5c137838918692f3642d87e7005600a40128bcd04862fea61ac2ef12611df62b989410052009c2ce895d0e560efc1f683dd126224e418d82f110160eac3be882a986730bc0158029004e00945fb8b4b126224d4177831710121dec3de885b025a24f4618c5e9098530be5f38944985b0bbc18b4c2b96b624f2612c52f181b16ac2f54bef8d2601ca3f7c3ed0e551e0e3c187ee8fd31ab439a476f91e21fa202acb7b1635000e00180eb0ede03d449a805512b230941fc8c0d17dd30a60158029168d30965f7836906ce24b44988ba716ba106410b89611236008c38188eb0f0a242c39c85bf15c225225f8c69717e1307620c8ba680ab1dbc07a893501d601541fc887a873f2af440540558ede03d449a800301d60e7c1aa805512c21d5c20c8c2117460d443c2893111660d8c38b8c2512592cce612849f166622ea02ac0eb00061dbc07a8935073e0d5460e8c210f0a22cc485805512620d8c4968c278e2e2e24326864b12a224f44aa894d093e214e35182418bda188a02ac0eb164607ec38b8c25125a24f40c6802b0052009439c80550aba214c1204c2583f6087c3258951127a253424f8c238bda189a610c35510b22cf44988363183e24b259ec8a710b21f940158029004a2c8c0fd8717183e24b41208b3d12a218f4320893d129a255426186db0c0d2cf601580251679307e015802517122cf44a84c1d8ec2306e4aa85b50e72242c3c288950bd614bc49e4c19977225025e3c5ed0d4618921cfc025004e04b43e0877f0fd6217c4908931180a1ef43bd880900520df45bb8939073e0c5a5bbc40d06992d5610f8632924300ac0148025164607ec1218bc712791f1e2da873880ab0154490800112321ce439b85c70b7e0ab41cd476f80060634075800112322ddc19581030f6e1dbc3cf8b550f8e248c48d892112322fbc1b48367125a24c45ae821f04362e9c4a88419082e258404984f900fe1abc60bc737182b242c609c785182323ac3814c0f8da61d123e3c3f90f8e30361aa834c8f8f000402a818d12320cac08187b50ed61f1c0a4839d07f2000c0758c05174e24c25f7c027004a2fba435c86b1261302e39a8b61112930160148027004a04b418d8be90f792d564ac8055031a000448c8b770656040c3da876b0f8e052c0a48945000630141aa8b550e3215cc2c6894098130b240494c078efa2262602c02b004e009409687bd0ef620244398b5112622d5460285730aa225025aac75d16a930161bb871896ef25145bb893498071e0447a8706980316e45ffc5eb17fb13fc39a4bfb925a130c3268b8297f320c41ea4bf787121c625f4c901101109be014802704dd2f360158025179a130c5c1c52f12a92dde5f48003005600a40128b7706aa0d741b0892d12b21c5c5c4864b0c9a254449e894d12aa14bc2f68b8297eb216c5f9c90111512fc634c807297d3000c5f44bef8e0e04b45f6c8f517d7227c3e14be996ee0d844ac8be78eba257429d8be58b3a25025bbc02b004e00940968b770f792f8e3828be18efa23ba3e2c8f90f892f36320864d12a2081c4964add8e72141c39b439b80fe052c3ce823d91f61f1a02bc7470e92175c56e4003831a03ac090800300ae03d449a81ab047a0fe420c8415081a258449c85b5073625645e6895d0e72242c3c287e5100e21644538bd717bf00ac0148025048624f449684bf093e2e244a84bd786fa103449c8761086a25540148025163e24c45918321177e00a410f81ef12a225345e9c66b16312f360148027179a24c41788317179e201a5e6c37d0eba1c5c491802307da2c8c1908455038e))) (q (ReplayFast.packedGroup 6 0x1cd2674c73519cf1b74672c90b19c724344694ce1877e112a66fc0e1027933763518cdb982a1cd266cc40d1371335e050809f02160e0c09d4cd58c8a26b2621c0a301421d4c6214cd387f21d1a668c6a10e8d333e3a88c94999b076c58c4ccb83b61812664c5770241331e32086f8998b08d436f4cc38c7a1b5a597cb2f00fd33066038702997f033c18b4cbd840e189265dc383135132e619c8cb79222205e4788816996b2444659c8f1116d32c61bd813a995f1a043944cad814602841aa8b2699570e542be4ca9910a227c40d4ca790fe240446f4ca5827626a2622c0a301420d541b08c44980f301c4774ca383b60c6a650c6c90e8d327e1b48708993b2f2c4754c9b81ea158a64cc49f1379300e2b18c031109325e0308927017203a2646cc8d0629325605280a30d72324e34086f699230efc1894c8f8146027c1c08c38991b2f2c4034c8b8a96057a644c37d1369321e1c68716990b2fec3014c498146027c1aa83611891320e581860295771bfc55d87089903089431c4c7f8ea21ca263ec5b50e6931ee23e8b5a957b2af44554c7986ee0c8263bc52f0db931d629786e298e7127c3134c718146027c10f825c98df0fe41ff845118db0f744dc4c6b88f61802634c473092e12fa633c0e106493196334872c98c7081c3134c61817e0c92066c9651246025406180cd15a531562b989bd08fa2702573c355067a0bbc62a476991f61da23b5c76b08ee2b9a56dcadb00fd317e07a856498bb127c566c52f0dba234c4868acc98b7028c050835b18893166065831498af033c2a84c55870a26c2629c1fb0c49314617889b8989f1e3c02f4c4d86ce1c1a625c41308a13126132821f13692b0623e86008ecf2b043c847658ece1d92623c49f0abd31164da8c438832114a620c0cf062930fe03f86b10f46224c467449388ca13b42494345838e0d1419246998ebe1a6261ec5ed0d6e2a8261dc3791873087c13247e187e21f8261bc4f309e2183a61ac37906951a76393869b0d3a30d234cc7270d321a5c61ac07318670fc43954c2f86c601240964c2b8b622a3a613c4190e9130861f6832297072e0c4044c1f8d6e18c260dc6a10e692ff6175844c97f72c0c3814bf5842e0d3a3bdc77b177121ce2a8877b90e61dec5efc8ed0e052f362da8b75982a1ce25aecbe10e05246646d885e915b07ec31c47eb844a0d3a3bfc3ff0f8d1df61ca871882430e3c38c400192b20484000800312521fac3bf877c904f07ec1a7477f805600943bf47eb86aa1c5a000c12112b200041aa80eb005600a40138025104e1d743ab876112ba25844aa87eb126a2ddc49c82f1078a0c64404877b10b630aa3f5c3570fd624b2413c35511590db65b088fc820315dc38d4001926204841aa8959000624a407589231236008c456870d00022d7449a8ba31646209c21f8053027500064ac812106aa24c44568003000224645ae810106da1ecc47c881e96bb1d844aa875712c21c341aa8003125203ac491891b00461fac5ba48ad800624a438d875d17be2572090c9590242000c49483950056009438b87190eff2f3449e887310ee1dec3bf885b115a2d742614bcd8af230625afc6b9161104864ac8bf5024224c4001892901d61d743b0895d12aa2f7c0158029004a1c6c49e8b5f0a5e24d42618b7710b624e43bd8809163d1e163c2890b0f8d2e0e48087e696bf00a401382ef16be2f325aecb5d17052fd6001839512512f9e2da8be58f8e2e6e5a1855e90f323c44404121973621e45fb800312520e3c38b80eb0af2250449e812117712f2e486887c90f32e6c0018929071e03ac491891b00461d743ab895d12c216d45ef871b10f224d45e58b7580a604e40708b7497bf15e45f2412190e621dc3bd877f179a048449a4bcb8c9619144a68951127a30a45f98bcc973725140018929071e15dc5f387188fd7192c32287eb129a254419b85ed0d462e6c6144b5d8c82191c5a2cbcb12a11fae3258645129a254461486a3115a1cdc3bf89128ef306ac09d400381d6000c4ac877901ea24d43f5836906ce24b44988ba716ba2d125e5cc2912992d765ae8ba7043e0fe45e54bbf80fe102441cc7a1119a20e25d0c1ef0c9218423f5c77901ea24d4001895901d62e844b08707083200a401288f30efe1fac1a6835306f207ec5df483391f620ca5d0c70711da1dec4048bdf174224c25efc70711d61e144858b3396662e9a5ebc6810e4d2e4624f86228ef303ac00189590ef22f5c49a8367172220245d0cb5112722ddc206837906a624b40fd8ba097af000c4ac83670f0300a401382ef17151de600189590f0224d40758931174e10644b08371069e0fe43bc8369125a087c5e5c9510e0623ac47687850ef6242c454873718521a8c4a6895503de19245d8c67f0c211de600189590f0224d40758931128a2e9c20c896107f21c1c475878512161de25c0c7b311f21f2a594c4fd17f91e06498878117022ca25d7c38517952e062ce8941167b14ec4a24005870a00123bcc7790e711e060018959126225143c0895d0ea60fb44b083610e0e246c01188eb0f0a242c3bc873907f20ffc49c8921876a09ec55b4781800625641b0870711e61dfc42f878112c21d644aa802b004a30aa430c3d706411e064988731004a009c001895906c21c1c47a87810f8604b40d588f30efe1fac47587851216) (q (ReplayFast.packedGroup 6 0x37064e08a590a5e37041688e070dc135ee50e8a3305de296429789851382250c6ff85770e1a014470386e10dba0b4433582671af629ba703c8d3121a242c39a8e058b6237c2701c3cb0b42017a6ffcdff14de3806325871a9bff19ac2f686dd11ae238647888e10dfd37f63ae8a77072626144a1886103c62b862c88ae114d937ee1c989c112861a846fd8dfd14e6193417586f3089a1be41ed83d909e601ca6fec6a10e8e29e43518b8914e137ee350898512861d5c3b08a7914e61a8c53886450c662ade10c8ab69bf317b453744df88b2137a6fbc7890ed31da40064dc59b8a114226fc6df0dba0b6426f88030902212e449884a8fab1f5416c88fb0ff915c6475890d102623cc46d88b9067a18a407584950ae11f5633987d49beb09e41674bef8d422fba6f9c2d915af017c56b87fc909323a44244df18a8629b26f7c355072629d45dd8a33070a287438288eb121a204c47988db11b223b448088ff05de08cc4df89410ea629dc3358bef0d421c8c36f86dd079a0f2c296805f0f2223ec3fe82d91bdb0aac154833897df2fbc3a64deb877e02fc18a4de991f6211a6f3c6690cd6379653b83dd0e51378e0e481f69bc306ac2254ddf83960ed26eec4950c61376e0e781fb04bd376636586309baf2d0c64d436d86da1c8a6eac90111fe1c8a6e9c6c90e993746350874c9b9f29d42da8cda9b9b1a843184dcb83f60cf2105c20b0bea18926e4c6690c2d371e35286a7107301fc41c840a9b8b36ac1db4dc384f60ed26e0c3b71b56112a3eac7910faa2c5c0f080cb062d36fe0f788609b7b1a8c33586df0e460b441df844c9b6717346d6c59114d936ae0cb8175036d36665ab870297772eec535837916ee36ac53a89c1130a0d2c10d8dad14f203ac6cc8db71b6636ee5398db98c9a1c5a6dbc64b0e2d36ce1bc8b7701d60d2c0fd821f14e236ac53a89c1130a086c6d68a79177629ac6cc8a6f178e22d448088ff1b661c5a6dac3bf0e4536ce53783790696093c22683bf07ba29dc6d8c66b0e4536661bc8d99122216d46d7c8f11102158a671cce3116536b63ab8dac9b5736ac5358bbb930a0de41a58943177536b63a387490a3a06940494dab86f20d2c10f8a7116ee03ac38188eb121a21f46868a589b531b7c3918da7973a23526d2c1fb01d60d426d1c3bd076a05e456f4da186aa0d6c50e83d70895367e502821d14e21c2c47988db11b20b0c1658d9f14f21a8c6d04d9f940a0874538870b11d6243443e881311e6236c45c885f05860b2c15281fb137e25044c18da30d4a367c535849f0c4e130437e856518be0ce40c8804b00fe35b43c34d9f85960b246cf874c9b4723646d0c6dd0cd219826cfc6a1130a27042eb85d501260b243a38bef8b9a29b42c8875314ed1a5634a8bee9b3b0d6c2068a329b370b6403f8d6d0ff5213e47c884e9b331d843ab8a7314f231f43e386a307f229c46cbc21f0695365617b83ff0755364e11283529b1b127c6c687029b231e5446687d10f1e23e43cd89110e721cd415c8899080e01fc600850503620d8407a8d8f8e0e363664e85669b17101c2e487389b13339c5634d87895e143428d86f49b0b16cc2f584fb0abd360e2208435069536063828b570c4d35fe192832102fe039a6bec41702120d32589cb130066184a6bdc03103ca2ada6bcc4f30a6935de3268c8691bf237c37f4c9583ca1842604c043181131fe34086b9192a31fa6b8c6c7084a1d1a64acc950eaa1d143a385d50bae35c26bac2f105de28ba6b8c41b07e2024c48f8bf10e4d32563aa8c94960b024c5828d709ae710ac6b8c5d70e912db60ed8b6d199935be4ce80929adb23e43cd4b6d96da0c4a653c6ff194e157a6b5c6bf1a95231e47c88c69ad301fc07e87a1119a1ee2609cc1310f9359e1788312995b1d4c6564d659a72157a40cc8190671358e3a787449ac31d8437d4d5f83f6189a6aeccf313bd32ae65587169aa71b246a9487591e221d26adc8f1115535661f683269aaf23c43df4d4d9a9a244a6aac7570e31354e3ab87449aa31d845fb4ccb8bda332a6a7c8f110b933f61fc8cfc903b20fc40e4d4d95fa188a6a5c7590e8935263a987489a8f2ce425d4d458bda19ac5604d438d4219826a0c391089534fe05d83b69a7b127c69dc55f0c4634e657e888280b301644594c8996ca1cd2637c0a301420fe46378c8908a5324e05280a3192531be05180a118dd34de26c865e9a6b2d744814d33814a028c33486b70de934c610c86329a5f0fe41a54d2d8c7a18ca695c6e11a53236c46c4d27893e349629784ba9a470214032801f039213643324d218d220294051875b0c8e1bea68fc5b119b534760f78d1b8c7e184a120c49f04813466351849f17372e6c39a4d1799520cea593c0a301420e24593454d8036007c2a64d158c7e183a689c3370c51344619d8aff06711e7e3cf807e9a1f1ae43a54d0d893e15925accb590e05342e31d860e995b0d5462d8cad13613426364874499271a846494d078ee61cd2682c0f51389340e03f87a1119a1f440d84d0187fe0bdc39c8cb7067531261b48c49135933fe3a98c26913b227c44e4cfd81d60cea67dc27b077933e6050809f071e15e466f4cf7892a03ac2b34cf5839e180a679c7570146028420c837d08a533b605280a319d933c65e5889499df19a435c86f699db1ae437c4ceb8d46) (ReplayFast.packedGroup 6 0x20241aa857105de33444c289c1128601441cc8233137e260c3c88a7305d61e6c53580f506760cf415a81fb0faa1e741df8313039e09843218d0d14e11e7622881ab0e9204ac2d584b70acd1e6e3a48d710baa2c123c8c2ef13d626fc4a0852f0dba1b84334828d1bda0b643fe88fb0f2237945f78b168f1f015c53a8bbb14661e6c50e835b0e0a23bc47888990ae21e74334878f14e60bac22981ab0d721d2c37b85ab0a4217aa3c7ca5900ae29d45dd8a330ae21e3c1ee8a770f3a19a43cd8a1d05de0d6c38288ed120220241df8313039e0f644e0894307b601cc475890d10fa23cc46d88b91b7a19ac5358a6f1b3e197c27686148f3b296402b8a75177628cc3cd8a1d06b61c1447788f1113223cc46d88d90ae21e745ec8a728f3b14bc63a86dd05a21a84229874b035630323cdc05714ea15c452c83d70f1f113422782d105d606ac539852f0e0623cc47788db11e2236444c86e10bd61a842d5874a8ae32eec519805714ea29642b88a7305d61d643af8a7914ee211c1aa8391070a27ac50e81238f1e1c0c47689010b460bbc47788f1122236cc40489bf1282260c09187370e6a10142dc879a82470bbc38188ef11e224446d988eb121a204c47988db10be23b4480880914e6046c3ce84ff0a0a1304390812306291e761778def0b4626fc4a089830f3701fc3ce88fb0f2224823c7c70311de23c44888db311da240447f89bf1282260c6f8878f11f21e6c45487370e6a10142dc807e915325044df870311da240447f8df10f1e23e43cd82ef11de23c44888db311d6243440988f311b6217c4c186a1023637bc2f4807f0d5a141453884c10c86047c6e58632908f2eec519805714ea15c4539875f14ee1c0c47788f111da240440488ff0eb229e44df89411306211c53585b50b4636444548a1d05de0d6c6ff48a98ae229cc3ac8a79177628cc3af8a7700ae29d452c870311de23c4488884714d61f1c20289bf130616d42d18d9118fa36cc44c88ed120223fc454894107ae1e946df81ab14de30042f58dfb00fe14a439187a300be224c14788cf16321ac26ffcdf112431684390805f05220c4a423c57114e61d7c4908a7682371c0c476890111fe168c475890d10260bbc1ad8def0d4223bc47889111b66226447988db10be202411989bf1282260c600807f0f3a1e6c47d88f90f22211c3c38df10cd237ec53786490dea14842f587330b421c846fe833b062a046c0254dfd8982130c22c84849bf719d433b805e9be31c8c1e68e029bdf0ae415b83389b67101c575c5bb0e7124862c88df08ae32eec519805714ea2bac1aa8391070a27ac50e82ef189a23ac486881310fa15c44908a6b01ea0cf40fd8db29b9f1d9c58b4db381ea373c2da86a10d46159c53884950c712486575844112412fbe06583cd062920e62028ada8ae3015c53a8a5915d60e444f58bbb14660e1450e8c4d11d6243443e881311de23c444c82ef06aa0e644df898314f214bc2b88a6b01ea0cec19e82b50fab1f542db85b310711f562f58567035a126c41c457194b214bc575839100ae16043a98a7714ea27ac5dd8a33070a287462688f311b622e446c88ed120220241778355046626fc4a08def17de36cc37086dd0e9a0a343648a710ae2082c10687d49beb0b446f04dc182e20c52575caeb14f2370453b805714ea296438188ef11e2226447988db11b214bc1ee892114d616d42f581ab08960b4463286e28f2f017c44987969b831b6402b8aeb0e3e1d8a6d0c5bf0abd2bae02b8a75177628cc52c875314ee1c0c47988eb11b6243445c887d1b7a29ac5758d9f937e25044c186a10d9229c424f86290c4615942f9855f0b662bfa575cbbb1466015c53a8a590e0623bc47888990a5e08cc4c289c10e9a16ac2f58591035629b457582df1b42367c6fa4dbd977628cc02b8a7514b21c0c47988db117223644768901101214bc11989bf128236cc3a686a10dba19ac339867114de1b246df8a71143a082c177835b12420efc18981e10fb2224c3cb85a300bd24864c28943124136ee37984f30df104966df8a1c80af0e4c09280570e2d2b362978ce718f922ce226844f05a206ac37185eb11b2236c44d4057872604944858a7700ae29ac52c864b0c8a19345378a7114e6127c5668a7910a622d44598901121a23fc4698dbc959b127c2f6890b14ee19ac3a386a115992ade459890d04ab234c63b4125977628cc02b8a6b0726296411989bf1282260c3ab87610eba29e45398a770a5e095463e8911122623c446d880b10ba236436e86690cd6168c3908a6f162e36fc32586110c1e1e4450e81cf08de23ec177831909861e241898125009509563ab8a790ec229cc35086a314e21914319821904a91efe17780f506b20cf4654856684ab1d7453b898512862b8202bc393156e36ec1c98ab70e2e2eec5198a591bf62adc02b8a790726242c53b8db714de37044f5864504aa29c450e852f0f7d242e1ee872a8f7f0d642f6866b0dba235c46a88d311e2240448688ab0f7e22dc47f890b0c062f1c39187370e6a0c3c2f28337024d09561c983d710c209542264dc1872635ee2bb871880af2adc4c289c100ad2ade6fd839314b22eec51987570ec21d7453c8a7314ee14bc6fe8a1d05de37042bb870d1af62adc5384dc19bfe1c6c3228a70956f26144e0894300a237042228ab704c9)))) (q (q (ReplayFast.packedGroup 6 0x82449c967004102260448020810f021c0104045808a0082021c043004100fe01f8020806b00d4010483d92360082045c08b00410106020802080bf20f402f400d907a0032402c83d100901fe449807e8eeb224c3ba47d391261f4a3c6c8930f191e5646687948eef23343bb4771919a1dc2400c8cd10011e9e47487a68edb23a43b647d791d21f5a3dbc8e90f6d1ebe47487ae8f1723a43c545f791f617da444c8fb117d218e47d88628fe723ec3f947ad91f61eb23f8c8f90fe11f6e47c87da8f6723e43d948859202237a41fc901111120a648088288f3324343cc40b3907e02ca417c83f105d1e8644f87a09087227c442446191b6118237fc8e70dfd210647286fe8f53238c37f45f7914217da3d3c8a30bed1e8e45285f688c3210423047a190861182059c7a901651e663d380b280ff1e8c03f47958f4201fa02fc79900bd1e4e3c9805e8eef1e5402f400d8eee00323bac77500191dc63b8800c8edb1db40064b118d46371a57fc03915fd2b1601d8ac4961701146c34b058bda3602570c74f0e4d2b7e1bd8d7c92430d5462d478186b61e0247fc045162103fe01c80fe85b7026c16d42dd81360b720d8c0990361035601380d485b3026c16c41df8052077a0f0c02903c1040e01c810281fb00e407e421180760842107c03b041d085601d8214894b00f425244a9807a12a2253c03d094d120e0158482890300ac240448580561212026c0250099012e012804a8a630274298404f804a013a069c02701a523c614b8de291df0e2443048d9870a36fa45cc75d164d22de0528d78915715dc66b48a98c8a323a29bc0a50a6d12be02284ae89630114258449180661242029c03f00a514e605285388a6b029429a40e5805e0392073c02f01cd03a601780e885db028c1764051807e01420dbc0a1036d22060228b0a82270104089422f808608ba114c043045104560208114891b00cc24641f9806207e2116c043045908c602182308457010c115448f8066123a0fbc03103ed07d601881f483e700c40f94767814236aa249c0330925137e256863880af1d9c02b84df171121f61c98db880af015c1c987669073135432f405780ae1d9a288c1b508a9015e02b84df1b71143e28e850f0df1049637985110df5015e5388057082629e453986a309be0fe443e8a75024a0d545b4412594e2015c2098a7914e61a8c1fc812514de17b439b891111e222ac47787051b3a28746f38cf510c1049602b841314f2103451983f9024a20e243eca5909be0e4c6db8a6f1bce17b402b841314f21a8c1fc87371222244c47888db115622dc46c860110a612cc36e485f87f21cda42ec1fb1731137e26f876794ea1c0c47788f112221d9a423c4d50d96197a3b3c057082629e41fc87670f8e29aa3b3c3f91c0a1ce226fc4df00ae10e42068a33082629e44c289c1081e104404983f9137e25044c187610eba29cc53b88471b7e28743b388f1110221743228dd88ecf240c48887670e6d211e02b841314f21d84539875d14ee137c32289851382103c208809307f229bc3358a590a5e211c478888110be339c39b485f9b9a217624a84ad14d616d42af484791ae244436e87c71b9a12b4535483994e22dac53944df80ae137c53a841314f20fe438188ef11e224443e387391c0a29aa409c4d50a3d137e5388057087210f42068a33082629e420783f9046626144df89410ec21d745398a770d461cdc488890f122623c448088db1156217445b88ff11b2137c537864b14b214bc36e86690c1e184423781e5098608c4023826490170d6457844df8d462f1c2f6866b1632214c10686dd0c021c8c147852f09bd048e09187068f871dcc63e478f872636da092c35506b604922b8c8f1101505d60ba844e849b1a2432f84ed0c1d048e6ea88ec823706841db40578ae21f0c1268a7305d6015c53a8a5902360e444f58385143a2eec519835502461e3a404c0c1024d048e0918a728f87242c53b47918d061a14039424d80ae29d452c811b072227ac1c28a1d177628cc62688eb121a204c47988db11b223b4480880906aa15c4119824d0f21096e13a83b4849b046c1c8878f0ae21a843518a710f8629dc41c825b049a18ca41cc3dd138237123e1c78f00ae29d408d839113d60e1450e8bbb1466313447788f1122223b448088ff137e25044c187678d521aac4238db30ece37c208dc05714ea1e3c2b88bbb146629644df8941130627044a1870311da23bc48088f111fe202444c89110f8629cc175844d08a60efc1eb83dd07b60f640d58a1d14ee01cc177835b02360c4c39184db052236cc2d18737180220e23eacd6d00fd1f0e5dd8a3300ae29d452c870311d6243440988ef11e2244444c88f311b623643c78571137e25044c1852f0f862874177835b0faa1b7437082d11bda113422983dd035629dc2f585b9108d1f565dd8a3300ae29d452c870311e6236c46c852f11de23c4488878f0ae226fc4a089830d421aac35487d505a21b8c3348de5108f36cc2d18dce8fab26144e08943089a0f741ed8adf14ee09ec57047c38ae226144e0894307ae113422782d105be0b9437086e315921a84334819702ea024c039879d899a197a3cdc5ab0e911e3e02b8a7514b229e43c7839113d60e1450e8bbb1466313447a889f0f8623ac486887d102623bc478889911e6236c46c88ed1202) (q (ReplayFast.packedGroup 6 0x299a729c6870e4d394665b8dc49c9f0e5438e4e4d87fe0cea723c90f0e69390e28d84ae9c83326c51e4e378d221c9a719c63d0c61386e2a780010bf2371c70d8a9114562ab45428a1315620bc41b2870711da23ac5f4888516c2392a70dce371c363892459c7650f56164c2c788b303ae313a70dce1b10f6371c7218e3312222f847204e339c8e2fa42fc8e111c66153c725c36516a21ce420084030e6a1c1c47588f5179622742af85631c4e00f422f861b0a0a38ac3cf81d10f4d39264428bde9c8f23b47204c918a1a14d2000c00119222a6a717c2d50dc132464a789cd1c29000670c854f1b8e00046488a9114562ab44ae8a8514262ac471f81db1c5d32466488e1b928e386a648cc911c6d3916201840115b5390e17888dd11d6390c3818a109c870bc446e88eb1c83384471fc3650e0d32466e38e25192238ce4a589c91c293246648887a8f0b1e144754e2f91da23ac47a8be917962d8444e855f0ac638ac39c4c919c220d943838b650e720fe40ed82f10a9e38cc5f48e2f1c2a028405189d708a20d946484e2f8e72008c4ad83650e0e23ac71788f49c6723b43818e118e561c9c4ad89d71c2138be5e5889d0abe38ac2b140019b8e00044a38a851c37271470a40018002386a6fdc0d50ee21ec256bcad705b505163208716800305141fc80011456267c4ec895d14262ac417881db0f8e24442b8887911c2158c2f785f10b26163c6fd8e3513f1000671b83f905e238bc43d8e2503b617c42f783f90e021f1c48889150ae221e444e85930b1e157c2b18e27007a00046fd8e329c7b15e41c187189c6738d47194145828a38ee71b8a2a9c7303ac1a64e37936224cc70a4145828a284c43dc92f135a38520a2c87b028938be442890f0e7238920a2c2f1028a237444288a7121e1ce471741458b1e164c0ed85ef0be205144cf89d912ba2ac43e389111c6a15c443c89f90ac637ee1b180ef1bf6359a0a2ce250be217bc0ed82f10e021f1c488890f0ae221e4414855f0ac600f4000872b077e0c646b383ab01520d5c1b181450ed21ed407e4e358af21df2719c9a91256385243dc1db05e21c042a7887b11ba21044428ca7114e22544038843121e158c0008e2b1c5f2ac40ed8e2e9c631ebc3c94e2f9c12180a715c1911c4e00f420087350a0a1e543ea87b111670bc42c9858f189e0f0418c8d6701520d8c06a487b83b60bc42f685ef0be221ec4cf89d912ba2ac455183ff14820df438c87170af2190453389f9155214bc1b180491c562fa46b38317077e0f0406088b30eca0f0c2748c4e9c571f9c44b82470bd638a616881ab08a521ee43d8be91c4a076c7148c6f06fa1c642bc8e150e5624ac1df8e2a9c5b14bc2604e2b86c6359a43dc87f0ac621ec7128e2987fe24dc4da8e14965f00f420087350a0a2cbc2534e27813a02642f54e2592c6277c70a487b81d621ea711c9c90032005400b88a09c43359c70fc3bf0e55387617888849c3338642c68e1b9296272470a8a909bcb37940a44e1994ee385e4a189c11c2b1c9c709c72b1c230fc45654e0f880235a2706c7b70f3d2e065ec8885121d050e0c38143028e06c45c080fc9c1706c43bb87d09c1319a43934e0785e22fa444283171ace17bc2f880d101920f043b2859b189d38164768e038bda22126ffca210b5a287a6fdc3c115a537c653a8de78b1a2a3a6f2c23d157d378e502858d14113766600859b15b537563838dcf9b9e0d7c1b28a169b9f27f41ad89fe9b9b163451b4dc79b8e372e2d885b514f5371e54385ad1525371617b83389b7f16445474dbd8baa175c00c4db984f6368a6d5c52d0a4e2b6a6cfc0e31b3b0fac1914d9181ea159a6c3cd8713fe0da44f24d8786c20d7c4f04d8186d201241234d798b222a4a6b6c69500e634de245861499eb0b1c16581cc99af088c31c4c8f84f61e443304c5b8f22197a606c0910a2a199c14c827c97b702342ef4bd987fe1ce25ddc52f009213025b4c51d0dae02342f045dd806200bc19245d98bba023c2ec4b278dca1bac32f4b17834a044a4d2c1a50229014e04f80529343256c4eb807282c7037c0c0854102c526264c4899d8cd626662c88a88932b27bc07a8a369323164453d491f9312247a4c6c10f0699262639183c5130b16445104981852a19824bec591114125e632b8632873f0f143358969073e1c8a4bac045008618e24b8c65f05321a7a4b6c6610c2a257e0e4895e92d3076c58f4967864a0c8c14f81f48533197c14c866692bf0a5c0f949279572122c69b491f8b22292a48dc1d9163100864ab80209203251c48048fb928623ea47cc93711f123a64af88e891cf256c47348e592c62392471c93f11c5237e49988de91b724ac46d48cd92a6233245fc94f117d229649788a4914724ec45148a192962282486c40d17b5024e4938092913f249c44f4893924a224a01fc02d007d00d648e8034907b008c41e48f1806223c2029c02d00a501460168050809b025c026404b812e012a027c097009d013601b804c809700dc025404f806e013a049c91f0125006600c8092802f005c0494015802a024a010c999004124064c4802091f7261401048f992f20082474c9a10041239e4ce802091cb269401048e39302008246fc9750041236e4b68020919b265401048bf93220082452c9710041228e4be802091432634010489f92d2) (ReplayFast.packedGroup 6 0x1d474e47b785e22b643b483c10fbd1e8e2f184ba8d3b09bc3cf88570f6e03f406484a70d3311f42a8429d80ea0bc443d87a3053a1c1c47688f311d623d45f483a316c222745a78eaf1cce0c5c067869913961a744d08c338806100411dc23b036237624d0c2f10e0e23b45f48e67169e23ac5b088f307461cdc39c85bb0b723ad4455469985e22fa45a786991c0e00dc01d82428d33025c04d8246853b3b0c1fc840307fe10044eb895b1c26268439a829d0d521a64553429d8f46384c4d08735186627544cd87d5053a203440383a313aa266c03f88cf0fc6256417888ab1d8b23742f885ed042a1ac416b823e853b0a7451f49a18b6a3b0214ec9d512b20bc47578e671ace0c5c62783bf019e136c4fb837b089e11340da89a1053a1c9a761ce130f8e3b062a18a829d7b0ea475bc2690cc13ad615682b7047d38861598ada9c2730cc4ea899b12b2381c48747a385e200a40ed81d103ae30cc38388ed11d623d45b98be916c2227475789cb0d3a2c1c7068733080610046ec823b0362033c45587e90b361e5c22dc8850aa2116c3d1469d923a259434e898e9c1b1c1c4758b610e7216e42dd873711da2fa4757882916e6075c0e881db00520bc42cd8e8b0f2e2afc44286af05661e8c22d83a9061e15424e5c925012a1a744e54d2188b62212619c95b13ae1a7454c4b078e0e23ac5b087350e6e16ec2dc840111573a2c55f47df815a0eaa259c33b1bde383407f423b9d161f3203ac87b00ea0d5c1b18c33047616d42418eb915961c9a11dc87b047631bc39387390cd2384c48889bd03b6356c74d423b85e221ec11d83631c421c9c7098b07114e22bc5e58b61170e227439c8403080212cc5dc855f1c4e237401e85050c36117c2f88abf165e1da423e80c90aa112ce61984b2847730cc1b183570e4e08ec2da848309673ae45654483936a26a445589c484770d5c1b187270cd20d5439a8911122624546ad857110f234a444e872b077e08ec18c80bf0906027c05089b5135204cc45580eb0ac62712241c669160e3adc2658b4b0fbe157c241894f127e18f424f895289071a7434c8a970dba14bc52f423b86c60d5c01481db03a2075c11d830d0dbe120c4e68d2113a5120e43c88751d6e2d2c3ef8e270abe167c2cd8e8b11c2158c2a8803d08be313c02f87cd0eca213407b8483036212cc2f54b078cd230cc303847d127e2b2a03ac87b00ea388475a85ab0b6a1ccc75f82f10e560efc6b388070c420eac09f858b0a862c1c4a387e09d6b1c9c7098eb518de1cac39c83bf122215c46b34eb58e4e19a439583bf1ace20345798e151d3624fa755c3c307823aaa74dc47d0c0d38860ed87271c273aec74d8e1280eb21ec17880750b6a3ad475e8737158e31bc7108eb706fa132c38c87df019e0c5c4068d290e4e19a4760800f0022004c4a786471d85388639386691c4220345798d29199a38540078011002624dc4a984cb0c823b0e4ab8c7711c53af648885711c413ad603a85b50b7621ec178802903b6075c75a8737158e31bc75b837d0e321c9c39583bf0fbe033c18a880d101e34a45f58ec1001e00440098ebd035e30bc4714ec18d3a150c53e47df8fbe1a744a3857712553ad643d81d703b600a403a85b50b76244448985711a523abc3938ebd18663ad475fc54313893af6334891d124a253c3488eb312ad3ae64a3877d125501d643d8735122215c47338eb900ea38823efc9f10efa29f203ac4030e6a01e403a89110ae2399c75782f1169e243c41481d10e560efc1d4859b0fbe313a75cc87b0e6a24442b88eaf05e23ae46378e210e6a24442b88b4f122634a40ed87270e560fc475a8ebb8d0e253a75cc58310f61cd4488890f105215c475782f10e560efc6b383150756076c064814b0f920fc475c8e5313993ae60ed89110ae23abc1788b4f122634a475c89110ae23abc1788b4f124a166c3bb4eb99d6a1c9a75bca39126e1a7275ac66917e21a744c789cb152e3ace36f86dd05aa36aa758c2730cc13abe17883c301a20c5225ec6a11b0201241568243157e07ec56c863908f614a424a84bc9d5b006400a80429d572afc03f8ad9119e1ac433684e50c0d22b645682429cdf184c30781c71cdd3aa611e87f304e20eb4055814a9d4f19fc7504ea58a523a8e02484c29d4318ec3084e9f8cda14b436e4e7f83b617b466686af1cfd3a761b28e109d371a1c4e64e9983b63a5e5808d669d2b19a423786069d27076c3034e178002385c29e8a769cbf1cd472f86470c7a3a4655486a3154522464ae89d90bd6138402f88910b513a3e29e8a789c2f14f470b439b85660e6a746c5f30bea2b0a70cc6870c29381e0ed8e068003000470c4e8b8b3e166c56c4e8986ca399e1788e669d0f163c56c4d7b86fa35ea742c6a3158d1df62bb877c9d07191c4fa4e818cd231d273fc605157e139c56c4e7d8cf6017c4624e7b88b212a273cc9cf13262b6a73bc20504022b0a73ac1ab08a139ce0e786109ce3184c3078e6f854207ca736cc370a6939ae1bd8e6982160d32733c3c103ae0c4a732c247048a06ec10a4e1b8b1e37f2000c53b0002386c7298e6394ee39862c68a909cbf2f642658a409cbb2b8c4754e5b96861cd272cc58d14e5386e0008dc71c36394c5428ab11cae132c5208bd9122221e464d87150af227e272bc6470c7a2aa45518e559a32))) (q (ReplayFast.packedGroup 6 0x17aa602c3651d552fbe0ed867706322b643bb8abf0f62141406a80a90acd245e29d8a82800f2e341ff83f9000e026404b809b137e26cc1be87191c6a15cc4d389c30b6a389c44c8d570ede04ac6d28244800f0ffc1fc8583180a355c3b78007105e00e401b803b12ee04ac1be81ab08a60b44122482f878a0bc42b88bef1ace07447338b4f0802100c41788fd0c4216846ec482f878a0bc42b88bef12d2399c6b38b4f0802100c39185a11c52313c3cb87d5118616e476b83ad105e245c39a86a90cf13b5e2b88b4f17de168462787f11dab074413840078b06001a70bc5730af227b25ffc5b9165220b62d08e0b0bd5001e1e285711ace074417883151cce2d3c20084030b4616847148c4f15b21ddc3f887cd0f6206c406a80070faa16e413883ad105a20bc44e891717fd30162c1882b12062444761880d100e203c1d18bcb17d6385c602803d007200dc4c1812b0bca14ec2b38986980b3b4c2d083c50e46168c2c1810318093b4e0138025000604a2602c735078a1c8c3348583180a14f43784ecf823e091a602c40108061e5455f87c91da51bc635084f90fd21aa45388a730c821bc432f880989d614d2081c40107fe100c17885b90b6a17943ca8abf180a1f243dc8ad9050e0eb40a581031011385e70b8e5f930638d44b54e178b063b0c40683a3100e240c2d083c50e46168c488882b0802100c70b8ecf1c261cd472f8ed31c6a24a2769c5a1078a1c8c2d1840305e22b640eb82870cee0a341d6814b0012002c46e85f70c3a08fa72fc583128227ac72f8ed18efa29aa767c5b50a7a3b362a18a6a9d870bc45a78e50971b2e3476189029d97042c09c4b8d9d922e34761cbe11d853b2629e89be9d8f130c4dd4b8d85e22e347638027004a000c5a7880f17d604a26ecce291bb13b1e2c18e51102223dc761c7071d5714f453a4e51905616842d1840108060bc41e28d671cce38a40e88dd98f2e37641d64b8d971a394271dc401080638ea5c6c2f10b6a363c7558b8d12b1363e01e80391b1e266a755c5a1078a1c8c2d185831cbd3a766b38e6703a22b4a72fc5b51056100420182f11c2e384c56c8e67050e201c1d68bcb0296395e05685629ca316842d184010806150c5418945130e38ee38388ed17d2399c56c8abf0b72384a10ac215047d38a61788e67062a1ddc05587c90295384e48888990f9a384c55f4e2596023a2270bc91111321f243e287950f9616e4709cb29036217aa707c1b11b0937663fc827090cf399c1438867100d34ae1788eaf062a03240a54c338b3a00025eac5c717a930c6282855e8003000471d4b07944e1a8c512487188fa12fa3b5c61b11ba181417e876a8c3717c42f78768825f16d42b140019c2e00045098ab1025e27e430d8aad019e0d8c4ae89d9133e0bc44388315100e18845b08b0703b6075c54d8e5f0b7616e47458abf08020ea41598736960f033c17883630c362ab44388315101e2fac4038b61101a0e8c58387390bca30bc5334103815a040a583c3f907fe29041be836314ce01246178e29048d272e4078beb101a2464067804908fa30c46174871819e0d8c1df887103b62a6c58389cb148230cc54285b51bae1f1a619c1db153630cc0e7854f1a561cdc48888750aa211bc3094d2b8d4234ac55186a317622aa2695ce3309562c4a619c6470c7a2aa455186a3040e394439b49cb86fa132c323863d14ce2aa4551852f0d461cdc48889131aae34a461789cb0dc12c1e1fc83ff14820df4265844d089e191c31e82d10356299c5548aa3185e14bc3518d2b0f8121c61b180cf05e20c5c4078beb100e2d84567880d07460f041df895d13b2267c43887390e6e16ec2dc8b07148237bc4554b0786c60df45338049185e091c4e5c1ab05a21152438c3f907fe29041be844d089e0b440d5823f1b4a049a30dc0cf06c625744ec899f05e20e6462688ed11d623d45f48e0716c222747578e67062a0c5c54d83bf1c1a2c1c1fc840308021a8439988ab1bb21fa435481ab15462aa422882e905c619fc31d86610c660c2e0e5827c825f284c097835706ca2ab41858a41022e27644cf82f10efa186c2658a850b6a299c72b8a9b03b60c6406880c910e221fc487855f0ac6126c3e388778806383a438c47d12ba27644cf8bf3110a181c2f885ed0bde166c551876d0c821e4c3378aa88617284c0978365155a0d5c520830b061225744ec899f05e21df42658a850b6a299c72b8a9b08fa1544438887717962d8446e8af30abe158c3e387350bda126c0c884011d5521ee2a18a84825f284c43d8aad072a04bc0ed8a9b0efa2a142da8e570e2d04be4e5812f1acd272e509887b155a186e4078b87100e2d845e5811713b2267c178877d150a16d43e3855f0efe158c72f873511ba100c200845f1536141430d869c825f284c43d8aad07820f0c1df895d13b2267c178877d150a16d409787391222243c40b887911c2381c2b1855f1536117c72b859b0996313c520833903fe03e43b2412f8efa2a142da839512ba27644cf83f907fe11342278a4105a22d2c265812f1cae0d4454d81fb1c0e1f9c11f487b92ba276438388ed17d2399c4cf811700ea2684200840311d62d8447a889d1d5e08ea03ac70711da2fa47338eaf11ea22744758b6118663832000ce17000201d471247df8d0e184214ec8dd114e180a03ac87b053a) (q (ReplayFast.packedGroup 6 0x1cd45ec858305e2167c2cd845b155a25644cd89d50ebe2a9c35486a3157e1e7c03f823d1d16142446783c103ae0b5c733880d100e0e8c3108ec5075a052c00482149d8b1a8413486610d0e3b1454c445b819e0d8c39c840108060bc4626800711da23d45b98be9113a2d4418b8e2703b6074477787970fd2116a11dc7390802100c39a82f1047629dc4a089bf130629d41b2875f14e61aa4382879511da23d43e88be9113a3a247068dc187863702706c1b11b5617aa11dc7350d421ce4200840317b2160c178859f04762ab44ac899b13aa1d7c55386a9157e1e5411e8e8b0fa2150c1e081d703622a0c77a83190192052c43b856310fe20a444283ad0c3609a47064ef58e6a1a8c39c8403100e203c5e588dd1de722742af85eb08be14bc597423b8e7210042018365000e38fc47688f517d222745a88e270476363c77945e58b6a17942a18a0685670ebc1d58285056622aa2f2c5b51dea3b341b185e5019e3bdc04b89d5025a2fb471f4ef78b6a01dc7604ef58b6a3b344d0c5b51d8226842a189c2934316d42dc8365000e38fc4768be916a23a2c77a8075007a268277acee11de7150c4c340778b7216ec777840100ed01d61b28e3f11da2fa45a880749de3074418b4c5985e20f0c62c4e0d8cc21a1c54c4077819e0d8c2dc85bb05e2313477788ed00ee2fa47068316847308e43144eef819e0d8c626800711da23d45f48beb16a222ac01c803702513bb64798afd0c5126861b28e3f11da23cc5f4891916a201d401b899f12fe1d7c716899680eb0d9403a89a09dd70d9438385af1d5d38963af8956800f0d9471240018002001c4c280070002167429e8a1c9dd30f1c3918287075138be3558e2e9dc3100c2008abe9ca32ca428284c0923719dc48d4e4d85ee39325ccc2071731385e4d880150032005c46f482f830e06c2003c001000e35e40038001121220bc1b18357000e00046198e170b2228dc71e89ee9c2f20bc1b28001000e36fa417c007000220bc484c591141120be0038001105e168c2c889491316271c6028707151e3944403881116c2242470b87389ca316444e3898b1292168c61982f1078a0e646b38e6703a238d44f7839b0e72243c5ce8829123e0eac1d484e910cd20be619839908060ffc2008be3105e203440889191212247c2d184e90b2225244c589c7146e38f41be89ef0e3215cc52e8a7b00922e0c56c8ee0905f30cc5f1859107fe262c4e38a371d8638f441789ee97c71644580ca8f138e25245808be31ca130ae48188fd17c22d843838c2b0e713b9e53886a314e530ce2ce8dac800f30cc0038e8e9dcb0634056814a9dc70aac1224ee1957e3b7e291849b09813b760c8818902553b6e0c78e289da30ac41384b8383ae399c1468b83048d3b260b88b3d96020c52003cc330002001c59e86f09d07005c4524e2185e223b44758be910522d846b383a90e6e0a447104e31863202ac06a4e13802e239a59ec53d1c25219e3cb8e290ff238c23c0c78112691fde2c182f1078a219c48188fd0ae218845b08d671cce0c541d583a90e6e1ce40e880ab056616ec3fb48678b060bc41e287230b42219c7648b3d0e722444487857110522d3c6b383ab0752313c0e88e290fe238c603c8270967b16d459e8c051c2e1c1c4cd4e138b060bc41e28941137e302c709835706c628cc4f5877d14d616d43e38911121e21e45ce88290b461c8c1d585a11db6313c3e28e57029606342b14e13930626fc4a0858305e20f1470985a307361ce4488890f1aae15c441483ab0b4238a40c681850256012452c439b8b7216ec17883c51c2e240c47e85710c422d8418a83ab07521cdc060839a9c2f16e42dd82f1078a1c8c2d0886715b21e5c55f88c31c2e1cdc488890f0ae220a471483aa9c2f0bc41e282b30d560ea433c882b0ae225a2433c2f110cd384e4df894105e20f1470985b50f8e24442b888791cce0c542d18d850b4238c406a4e139da227aa605c9bf1282160c53a83650e0e301617883c511da23ac5f4882916c2168c1d587390b4216ec71440079866001c3784bef837a0a0c13846f18a7a2812081c96f125a26ac200840305e20f14378870711da23ac47a8b9d17d220a45b08beb0b461c8c6b383150b420a44060810315b21ddc62787970e6a2afc3e487f111861aa40a58679075a075413846f192de24b44d583c50e0e23b447588f5173a2fa45b0889d0b461c8c6b385a105222ffa003cc330002001c60286f107fe0d8c1aa8bef1c6a27925f7ce5f0802100c17883c516961c5c2bc8e17134e24a44f485b517de240c47e89070ae221e45b0889d0b42168c5ff8dd903ae1eb418c8d8501a92fbe2da8929134e100420182f1078a168c39185a11d062b64709857110f22fbc6058dd897df1e5c4618ad9157e16d43548bef0cf13a0e33b86731d0627c2378c00706c627ac3be86f114d52af655e87228de316d44df894107fe397c200840305e20f14378890311fa241c2b8887916c2227439a85a10b462ffc0eb83191b0a03543d587b30faa03f428285669b0b02a42b14bff95b22ffc55f46f18b6a0ffc51989bf1282397c2008403078a168c39185a10cd23b6c56c87cd1c262afc0d888790de2245444e8d848de31bc439a4edb8cee19cc5378a731db3191c2654c05800230cc60280069daf075c18c4dd98f9a2afc0d88da58a46) (ReplayFast.packedGroup 6 0x168c1e288ed173a1c8c2d08e2080eb001c2ce807501fa16446058a6c81fb30cc2ce8b8c80eb001c03a85b101fa2c043838949138e301207ec5a30a9e2e343fb40758a9e1ce45c68be2800f001c00080fd182a28445568a750bd20d541b1875f04da268403a426d954e29d41368de71542244443c8543150622462af849f14c920be30a87b392be1992136ca751bce18642c1854314ea167c4fb8a7513aa266c4ac8a11122a22744878829122221e42b882f11506157c2b1888508be03ac3db87b3047a3b9474583c103ae0eb418c826d15d11ede29780530af61de42f545e981fa001c60a8a751bce000400380fd182a0bc45088aad14ea1edc2f489a08f6f284453a875f154e0bc42f48a75142224442b88eaf1cce27544ac8915113a21e4532852f1d1617ac3e681b1030e158c76047b38f9a214459784a68bd324442b88875019e0c5c0e781db15321544141c46f1c3103f607e85b105063c0a25ec52f1d450a0e07e85b105063c0207ec007122634a417880010a7a17a45088aad151e03f4550875f154e12f435182d70dc214bc53244bd93aa266c4ac8aad122634a44878829154e1a8c44285930bda17d42f9858f1532313c3cb8ec50eca230c33e83bf028e3acc20183aa81fb00043af889114222a9c48b8a8f121e0bc4442861913aa266c4ac8915113a20a448888790ac6157c22f84bd06ae2994297858f09ba126c2f5818703621f2c3e687b30faa03f420080090f6d12f648888790abe158c48a889d0ae2399c25e858f15b21f344288b2f094e14bc41785ea965f245444e891110f201ec707489180021d7c5088a8f0a9e14ec55389110ae20d8c7338c5913aa266c4ac88790ede243c1788a830ac622142af80ef01e6117c44882d5116607440fe823e91232a9c1b189d51336256448a889d122215c46d5858f0bd6313c08c8ef10ec917a660a800685070a0c00344dd8a5e05b42f544bd922215c42fb428392222f8471f407789ba1612003c0770a9e000476a800714222ab44ac899b13aa1d7c55382830a7a2a3c29d8a8308b7164c39c840308021cd435487950fa206c477088630f5a0bc422d8ef500ba0f040eb831901aa002c0a38d85098e21fc41f8584850700043af8a110a7a2a3c29d8363154e27541788a83097a0a0c0eb82d71cce20344038ef507462f2c7678562897b0bc40d78ef518b10a0e39c899b13aa1cd455386a91dc2256474340079daa01dc2a78283133e27644ae8a13097a14ec5428e2b06ca27644cf87390802100c39a8707000e23b447588f517d22f2c44e85f7112206c43e58c310fa912f61418a131daa00043b185e915220d9462688ed17d23164003895d13b2267c39c84bd15461fa422d44bd86ca31344768be918b223cc48c83a3000e25744ec899f0e6a1a8439c8403165e2a6c0ed8a670092394425e4b2f8cfe18ec307863114ce11bc24a894b809212fa2f4c53d00ed0a0e76a87350e721004201807705e200044a589ab12de1d7c50786a90f2a1f442f4853b0a7a281c50487030e72100c1418593036117a6000875f141e25bc49689ab0a9e0bc462688ed11d62f2c29e8a090a76221450389c911d62f2c479891911da1ce439a86a91dc237a43518403050622142af8563165e03bc08f85e90c36386a71dc53b0bb138ae1b287391c7e23b45f08be90bee163c71d4d8f80923942695cec5152d2d461df8ec49393117c2af494b86ca3b5439c80770a9e0bc4000853d1296363c69589c90e0e23b447588f5110a2fa45e5889d1c962d442af856303b638aa6c7c3651b1e1c1447688f517d222745a88e891c4e3c126c7c53b1b1d252e1b2873908021cd40008c4d000e23b447988f517d20e8c48c889d16a23164713894b13923bcc0248e510b1e3be2784c221069527263af8a8c92970d9462688ed17d231645a888f5113a23cc48c8bf3000e1cd439c86a91c5a389c7708ad90b1e139426d84e91296272474987e11e0f3b145444d8f9b1e261a782c7350d521ce420084030f2a17dc3e88e0c9e0714f45474f018a7a282277fc52f1dfb1b74370828d05b13bee0248e7b898239ec2614e2d807a00dc716897e9df32b643fe8ee105b600ec1224ef78ebe28f2779c75f14c53bbe103870515a2371276acdc100ed378e29d8a849b8314f429d8dc69a571d7c11d45f785e237022f2ced5075908ee29d8a80842b1a7400485f680ef000410a80751bc61ce439a807706c608ec53b8941137e260c53a8a6d189a1d7c00388ed14e62fa43548c5908b73a1c770423b8b1a2a3c2cf859b08b501de39c873500ee29dc4a089bf130629d453683650ebe29cc35487051dc223b45f48e890b263a1a03bc7390b1a167c2cd89491316271c54783651c7e2f8471d40758b6216e44a4898b138e28245368a8f00ee001c03a8e8b1dc1085617880010b06179439c87350806100410a8a13135624b44b78a11140a167c3af8a0f0d522afc11e8e8b1a560d9c62685af047534ae39a89ab0e721004201896f0d521e543e881b10a86281c38182838e6a1a8c39c840311da23ac47a888517963bca11dc3c105e21c1c6b38d2b11da0a0c41483ac842b1ce420084030e6a08ec1b1821514ee27044a18941137e260c53a8c4d000e1d7c4768a7317e62fa43548c59157e2b6426d84e909ca1f847628e9314dd3b16343872c842b0d8c39c84010806))))) (q (q (q (ReplayFast.packedGroup 6 0x2abc71f88eb11e624644768be90f4629e23dbc52f14d11e8e5588a151dd61a1c1b289df13ba268c4b0896305e23b141df87e106260c5426d81cf01923a7430a88dd08be11bc3d18a68897b001c000875f14f212f42c68543152512f65558a15155e29e471f88eb11da2fa447a889d097a27ec5e58a870ac603ac76284410f6e29a225ec2f116a21f420e2c007156200043af81c48787125c2af41c59b82001c5578a1506ca1c144768be911d62ac417881c5097a2a740ed8e99062e0f0c5e5854f1346258429d88dd150e17bc2f888679b0a37ea25ec007142a14f41b2870511da2fa44758007152628543928bcb13ba268c4b082f10b2623742af845f0b1e3b141df83151b0a3a720e2c007142a2abc1b2870511da2fa4475854f13ba268c4b082f1038a2a740ed83170a7a2a4c25e87258a762a1a25ec0c117960bc446e85630bde17c445941c5800e2abc50a836515561c14479891911da2fa455882f1000212f40e283bf0e4a2bec18945e5815203fa25ec46f097a29a20e2c00703890e6e2728e92838b3b145584107838a09c203ac6710db9001e083800700ea040a0c2cae90c6101d600381070b223c02003c107000e00040c280750ec216741cd88670b6a1792433c3c505e21ce4488890f0ae22e7441489170b461c8c1d583a91dd227242d0859d186619a4134879314e61ebc3358a6f15aa19942688867039e38c2433c48d0c290e6e2c888670e7216741b189c90b4616444a089830735219e1b189c905e2168c1e28911121e15c44148917163e399c1d583a903a2168443347d186c6310203ac76100ea16d42ce85e59d9a30ca03ac5e516021f444e488fd16c21cd448188790ae2268402d80750b3a30cc53986a91dc21eb42a180d51b0a29aa4d0c7d1139223f45b0873505e20f144818571122e168c4d04b018b3a260a4e4c59d137d26862d0859d1c8a1aa453947d18802100c1e285a30e4616842ce8941137e260c53986731c8a1ddc35487d10e6a245444e8e0c8bcb100420183c505e20d8c2d185e5120623f42b8862116c2245c58f83151cce1cd40e880cf137e260c53986a91dc239142cb8ea88bcb0bc41b185a308020f1439185a10b3a16444a089bf130629cc3398e450f2e1aa43fc87351222243c2b88829163e3b6c2f249898d5a12746a687e8830b37040c2491f85ae19cc36f4917804e00a418c47798a76270a04dc09b0dc1061608383c5000e0bc400083990a7a061448b89a10ef22444487891510f22e74414889d0b46247c4c485a10b2219cc4a489c713de313c3e289c907563b942bc85910e36297431e853b1516264424f8566939316842c889c712922b643e6898b080610047064779820e14f410a87788ad321e42b44779922e1cd43548739000e041c29e8001030a2724483889d0802100c2c889c70f2a29743e8877893930e642d1891f0b4216443398949138e39124d0c3950b2227ba48bc001000e041c29e876110ed06163b083c505e20d8c2d18877030a24442b88879062a2d3c06085a10b2214ec4c589c713223a744e488e0830b1ce439a86a9030a08562c8898a830b0d8c0c28d570ae23b4c2c889c7042906162c8818490ef1644546480f813a36aa33cc8c30cf120365e588588bd3389c68185ea88b7159c44189191c59085677085a1122d0616200840306c6168c1e288991206389c39187d51d861684339880f189e2fac7694107800e0004083875d1425041e003800108b61d7453b8e610ec22aa410a85e9122a22744898d29121e20a44888879102e25744ec899f05e221dc4fc8395020e014c533852f0b361b842f5859f05aa0b5c0d58ad91bb2100c0c38563150a15dc09d810b101a2902083c9f912ba27644cf82f10d421aa435589a100a6299c297859b0bd6167c0d58d03030e06142b183ab075e2a141e082690aee1e5c333813b0ff2135c0838271037223a2574c4950abd268635586a913b2267c20187d50f961de45334877922634a4488857110ea0bc41b180cf062e073c0ed8551153611bc30a86130cd218f45338aa308f314bc35186dc842b17a43b08aa912ba27644cf82f10e722f6439a840308021aa43518abf0f2a1f4453384790a862a143bc889910ea21e447085630abe21dc22f8214901b0d5c19d47f788be129a3bcc52f0bd613740d846f188e212a223cc52f00920d8c39a86a91dc21bc42b88d4f122e11e475146f18a5e235c74582d717061b8a22dc53d0de22a442d8800700021d8455487f713f215e41ca845b1222245443c889d00a6299c2978de30ac617ac075877888b7001c29e86f100022a443fb8761155216c44ae89d9133e153c29d845b15091fde3b08aa90b6225744ec899f0a9e1fdc48885711a9e21e453380490a5e3a8c260853b0a8214fc22c8a8511d2158c0dc80ef11651fde1b18761155216c44ae89d9133e153c39c87350806100435086a90d4609bc7708aa3109a299c024852f0b1e245c40683a3123213043fb8dfc922f0d8c62c8e6715b124262f688e0915b17ac2c7887b835a2b6a3fbc49503b622b2378c0070eba00022f4c5b510f501d617883c11dad001e003807501fa01d4003853d1b7d09b633f860e81fb167453a4075800e01d41b280fd0207167450240fd80ea0d94003890906ca153c37840758ee6001c03a890912de24b44d5858302061ce456e85bb0e0e) (q (ReplayFast.packedGroup 6 0x25f20c6c0130022003c3a988e905de2494016802300620fe42098439087a0ce419d893b03f60f142d1825d075616842c888a5031a38a279fc02f00620c941938f7f085e1d2a57fc9371e7e2bfc49980130022003c7b988e7083a3e344a38f8f0e9216ac01780130022003c0188f81064a0e1c46d8f918e0e327464d4f8f9efe24ca7c6c933083a175c7bf87489f171ddc41a83ce9eff00bc018832508820c9a57fc0130022003c79f841d15fe24042eb87490ea623a42a1897c95ff24dc57f8f3e9e63174c3a44aff9ee61a8479880130022003c473835b0e1223ac5e588f315fa2494011893f188e127c2d985650c4618a42f98afe9ee710740098011001e1d5c3a485ab0bae06940cd89471f12236c64d8883110e2bf440e80f50eae1a840098011001e3dfc46f82ef06b20cf47c5892f17121e3c466894f1ee6188c24f893e9f17081c7984f89805e00b41ca81329eff00bc0188f7e9e7f1b4479f4bc1840e0d7c5e087049f0f104c7c2c3dd0769356601780311ab13e061aa835b1f013e0e1aa83571f0317744994f7f87120c927bec3d707690b0616082ec9e9b03ac0858f4c95d7100c5754f7b86ce16ba7bccded0dc13dde35485c70e753dd629788e29ee717b47984f718d5216e439a4b9b8b8e2e6a7b7c21d05be0b3a7b6c6d501253dae1e281229ed334d43914f67957e3d962028def0e6d3d8e13c86609ec31a044744f5f8e0e239a7aec5a5189d3d6601680311eb1320e0ed8c830e093d6e0d381a107713d6617582669e9b158c4a34d4d83b6249448e80231a9a3d3458d4f578bde17c43b249cb83b6272c18b4b7983b62de27aac5ab19fe258a5bcc47d16f20c5a665c0130022003c320864d119a332c4524e1f9c3e0c527a9c3970e313d463518da89e9f1d1c2eb85d50836024a765c02f005a3b2a7a6c5ef0be22b4a7a5c3950e353d2623e88e29e8f18dc3668228991b033c6468c9a9e8b1a0432f4f4387f232827a0c20711493cfe36780929e7b1b1c79dc41b0e8d3ce62ce88e89e6f19ac010447f88fe11dc5694f35805e00b40d9810902653cce3688746903703d419d881b1086326a798c6c912a53cbe345868900e53cb610385f3067a03e43b64f2b871e3ca607083229e4f0efc1934f258aca34e669c86268f7b1ef42604f238942128c5614f2187e60fd403946ff903a1bfa78fc5b31b213c7617785ed199a081c4538b1d159e189419e833903222c4278dc6dd169a1c1278cc1ef0c213c5e5f988d49e2b180c789c6fd06253c460f7868b0d120c84192817f00e53c3e2ad862703f60d2c1a7842b02253c2e5e3873703f634ba782c3cb0cee1c8a671c5f105e62212597c66b0bda1a8c597873519c6188c65988d71e09338e3518b2f0e6e338c1fc87350bda19ac78588d711aa356c6598be1173a2c643008c29178e1c8c0fd84e502e60a3c779870311c227541988305136626bc786c37706953bce01e8ef29e171a8c59787350cd63c162f186dc965f1a8c2f6866b1222243c4898d5b19662e746948b190c0230a45e38b2f0e46026c36f828f09ca0aa40b98df29e03150c4e34ef395b23bca671c6a30cd60ad41558bc719c61b7a77ccacf11ba0cec19c85f301da03c45624ef5870e2182779c5031dd7065455f4edb86760ad419e4ed9843e0e041314ed781820bd418a4ed58ec23b62767c01700320102763c02f00661562685c48b1a15025e04e80971d8d3b3603b8e4485d30ba437b45af819e31342d7831497371aa424d8b9a837f06fc0f04ec3819e04a2760c66b0db93aa627486798f2e19e274cc5970b32391272ece5d0e093a1e3b98bd89c9738ac55f4e31819e1a623b5c0ed0ed538ae30d88dc9c4311a470dc513095d2de65bc85509c1f34a436e4e0d806e00ec4c781db0485026e04e809a9c0f100434dc6ab0e6d06a634d81a89bf7186c4424de9806200cc70c4de7807a00e42b24de38f0e013216dc24704860aa416d4d4d88fe19b47494cc58a5e16842f585a310f5310616b86e298172e345f14c058b4639125f1c5a30b42313a5c6c3c7170719cc3914b2f978e19ac6628b18934312140e289a09603167450e4ae985221c8a56ac3c70e4526862ce8591143a14f451045e991a21ac2242c1c5000228ac3ae81c5145628b40008485134228a450e89fd135e25cc498875f144e17a44e4c5b10b6a28842a18a1e85670bdc19d84b3015a0aca2f4c52f0e0623d444e88eb16c223cc1d18d290b361ce439a859f0bd21aa472282d71b020a4437147a3840e3712100c5f504021892242c1c5145227f424289a10e0623ac5b088f3123200043af8a270cae14bc3d1852f145a012426084951b821cd435086a30c6228924d0c1c5143512160e28a2913fa000424283690ebe289c50d852f0f47071438188f5113a23ac5b08973145a37042f44485838a28a4516897313fa00042428a1b0e0e23ac47a8b61113a37043af8a270a5e17a639c87350bd6100c20086a902da17a2242c5f90a9e1c1c47988eb12322d8450d80490ebe289c29784c11d46116427284851bd228b44d789730a76370450f87391dbe3b820e2c0070f46071248bca79116711f453447d18b3a29e23d1c59d14f214f46bc41c5800e0004558875d038912f640684ba838b001c50a89dd134625845578365038a29e471f88ed097a381c54e44bd800e2ac40e284bd142a) (ReplayFast.packedGroup 6 0x36da2c3c58709b13d063ac8f409e9f0efc1ee8d67127537a60098011001e37a457f4f4188321d1a779c41912c51ffe28487fe9d770f8c1934eb98a5e1b82750cb830f3d3a063c98e298fae078268dc5030c4532be3698f6c984b0b0c3304b838a1208424e5c279084a0ef24abc5c70936157a49bcc9d188d24262f7876c911b16ac3a247cb8c8a1c6a317c5ad193500ce2a188a080030004007801100263dcc47483dd0066084c4ad44e1819e272a0c6c207093e1efa035c64d1eb100ce000802f006200cc49983d7064d00ce49b818d12c600040098011001e01ac45287cb129e2234474835b05de249448e803300260044011800f00621c1447688f311d62e746948b61159e2ff427089530c2618ec30a893f004219a440d8723079a18bc3548def157e2b642cb85a5114214f447d44e186b61c144758acf16c223cc57e88ed173a0bbc492803300260044011800f0062081c19c84050c2a19a433f872300420f341e586a31e361cd431484e11de522360098011001e22943e5894f1d7600cc01886148f970e640098011001e242447483dd12ae223441887cb03b60d6c177870511da23cc47588f517e62fa41d18b61159e227418b831302de0f5402e828b0526091c6418e930bde2ff45c18d8108fa12e40d885eb0b6216a25c1c8450f0e0134067848092af003c008801303b60d6c1778925123a008c38288ed11d62fa441f8b61159e0c5c1898bfd12ae320c2f885ef0eca02ac06480a911f63b6c29e87d5114216c439a85010b09255e0b7800f0022004c4748925004619a414983d5106e1e5c33689570ebe1ca2484c1db06b60bbc1cc892500461c1447688eb11ee2fcc5ce8be916c22b3c782831706260f341cd8c4f0f8a2ff45c180c1029224225fec4070676064c39c439b8cea0e6a5c1c35b03b60bbc38288ed17d20c4c1e68317173a3c1447a889d11d62b3c5b08bf3124a2474011872119063a4c2f885ef09ca1d940548edb17fd01ae0098011001e38a4035490985de2474011888519c617bc3b280ed018202ca40dc3cb17051e16203869181e20cea317c925123a008c39a87370dba065420285250a562b6a224cc9d0ac901ae49b8001031a258c0098011001e23a4035844911b516be3af8cae8893003c008801306b60e6438288eb1796112447d853d114216c464d853b120111261ad870511da2fa417789250046033c2d78317051e167c2cd82b28877033c49280230aa205cc27282b387aa1ddc41a406b926e0d6c38280130022003c1c88691004200041ee893706b60bbc3808067005e00b401888f311d623d46948acf113a0acc09981ab036601ac168843b05be11241db8093055e058426a862f04c6193c365893f1d02197a317c2d10026004400782310d96197c3348f750dc501ae0098011001e1a44010800107ba24dc033802d00d600c412e826703f60ce41fc83b7076a0584161809304621354365862f127e14e4612851e8d2300041ee802d002200c41758f590c2e0974321840f0461185e3af8bfc856723ac567800107ba24dc1ad82ef001e03ac19d83f9076e067408a800f00ce0f741db819d0a860582000c937031a24ec7b980010c2e24ac4b180130022003c47388e91ab2237c1ad869107fe249448e80230e0e23b4475882916c22b3c3e38aeb0e6e2b7415946918022003c0098d5911be0d6c4b183ff05ee00bc01688fb000e0e4419a833b01d604e42ba87070f0a251a30bc0130022003c47388e90c2e206c47d461792c6003c008801311d2239c1b08d5911be0ffc17b80330062033c19a833912123ae44a786911d42185c46686491e8124260098011001e239c1b088df12c60ffc019803100422dac48489a112a6346c4a74eb98e1224fc476847d16e61542484c36107fe0bdc492891d0046313447688eb16c22b3c5ec873715ba0cec0c98def01da37ec55f481b92c6004c008800f1ab2237c62688eb16c237045ec4001801e00440098f7311d206344b189371ab2237c000890906b2206c4808e1f8b1a14ec47d4909801e00440098f7311d200043ae892b1c3e15e42c68942800324dc0c68963001e00440098f7311d2356446f875d12760bdc000835906ae3ae449785b51712233449f849f194e1e3c2f6894e8003003c00880131ee623a43ae8937031a258c450853d1286356446f893b07fe0bdc00080cf12563ae41ca871713421f1c3258b891222253c48488cc903724ec1ff82f70b6a206a70fc02f005a003c1ca877d027a04e40d9811480031d74008800f0026356446f82f712c63d3c4958001102a2fa470f400192c60e543ae8d5907fe0bdc016803106760ce407581fb1f12084c221825d00013d3e3ae8011001e004c6ac88df05ee387c008800f002622841ff82f7100e2b3c19d80f50a86240279fc1ff04e1063600780110026063457fcf7311d1269640e833c831b2bfc3a98747031a003c57f8f3f134a24dc7a78f8112b600440098d5911be0d644958f890ea63e0c4978b8906aa00b4018841b046210ec12e4f4f926e2bfc0c68f3f128e003c4d287530b56004c0088d5911be0bbc3a383f91e9e206c46d4f4f8e5610ce017802d086610bc0994f3f8ea63d3a0c6caff126e1d14008800f00263cfc46f875711ce3e0438288ed11d62fa44148acf031a1d327bfc0fb0ac53dce0098011001e38a62ce88fb0a7a))) (q (ReplayFast.packedGroup 6 0x3c03488e7128e0c0c018870b11d62f2c6f48001125e01ac0758b17068e24ec219896292771d243a687590c5a193a2eec0130022003c219cf9b0a7a2282035c0130022003c03488e706061c2c4758b6100020d341fc84190f8e258a034c031127e0c0c00080130022003c2ee88df00d623ec29d8caf1d8e1c34219892f00d22ddc1a6893b08320712034c00100d200440078113068e02340cc822b08a61904176492f8002003c457c34b069e1e6e20b81128867004c008800f1e1501ae6f4894f0022003c00985dd11be01ac45281db086622c4408859d11d21d747a7872a886737a44a7847d002600440078ccb063e3a4c01080d1019219bc6a6406b9bd2253c23e8011001e004c219806b119a00842f68ed90a5e1e6c6a286011c1223a23cdcde9129e11f4008800f0026177446f88af170e0e9c25d849f12021e6c62b88da863f076c5bc86fd163500c6018895b001e00440098f9d15fd00c649f83031bd2253c000802d0026004400780310e1623cc57e831f125e098c10d821f1eb207ec4668021178e2c142f68ef312c6127c312834d12021a8408880930baa1d3218fc02f00623e6449f831f060637a44a7870b11d62f2c4798919074623b45f48b9d17e6004c008800f03b63ea45a3847d08f623ec7d08b190c06254c7d38f051ec22c2a7d0cde9129e076c1808669001e004c0088de9129e24fc23e88fb0466000458588cd1f420d2c0fd8b05096a090a7d0c001081a10644d0893a961724fc00080130d6e307c31981fb047e090c168804916163e844954fa79bd2253c0008925123a004c0088023001e1bf42f885ed06260c5c4a9816f183e313c24a8765018202a4495856512023e862ba8eca968f37a44a781db1d262d1c33489530d6e307c319849503f612ec11f852105a21bd218fc233060637a44a7870b11da2fa45f980130022003c010831f11f6177446f81db1f4219a4336866b0cde14f47d38fa988e617bc3024fa7801e004c00888e911be3e9c7d48fab82e60c6a7d4c00100ce004c008800f02de032c6b3892b11463cd40b0890c9f4f003c008801311be24940118c4f0eee20d47d28fa306253e9648e802305ea0bcc3b24fa3801e004400988e9077e0f54394875313413e860098011001e37a44a7802106061c2c4768bf3063e23ec2ee88df03b623ac5e588f3074634a45f489250046181c301847308f61bf4189831702de14f4450853b128e3e84627828b048e12e43714fa19bd2253c0ed8be917e6180c37e83170be2247401187650b5a361218fc3031bd2253c38588ed173a2dcc5f9802f00260044007803108fa3e8474989331ab20c7c6da88e89f4337a44a7847d00260044007866b0cde23a46ac88df0aa203240688d4c904f03ac4134f9b8b7e158a7b9c5bf0e713c3e2d685628607004c008800f06063dcc466430386aa004c008800f060623ec78788e70bba237c1b2892f0002365c60a8f389ee7004c008800f060623ec78788e706aa177446f836712560d944978de9129e00b401885ed0e0623cc57e8f9b0aea3dcc49f894705d6127c6af825c9f37003c009801106063b1c47d4f739bd2253c2f68619005a00c42ba893f0c9e251c24f8d5f04c53c3e1aa80130022003c2ee88df195e236c1b1892f1e1710cc03588cd004237a44a7853b128e17b46578011001e004c000893f093e14f445085ad1a76157c351888312c62bf47874ed99bd2253c0098011001e1d743ab88e9165e258a657c5791d8d1e6e7b9800086070d546f4894f0002004c008800f0606256c2ee88df195e22d4487879b12c63b6446d8363125e10cc03588cd00421a8c7854ed98f36258c657890f10fe0c0c4ad83550002004c008800f1db20fe43e389011ee715dc7654ed986aa00041a680eb021604bc4a3479b995e21fc1aa830312b6000420c8757069a03ac76c810b0f36251a76cc00106aa10641a5834d0eae004400780130bba237c03388db06c624bc7cd824f08a606640db4caf8022003c00983550606256c2ee88df00023b644b184190eae0d3465788db06c624bc7d081a50e9132be000835508320d2c3ab8f351f421d1c0088caf1ee53e86000835508320d2c3ab821b0e921d1c28e80929db31cc4008800f00260d54181895b0bba237c76c8007114616744748f9f8eba242a76cc3031db2256a7cec75d0e2d3e6e1aa8b7e8f371e6c2b14ef3805a00c413181fb1bd2253c00080130022003c0108bc71de53b666f4894f0026003c0088433119a17b45b98bf306aa24fc23e8b1b0bba237c186c30d0aa110ce000802d0062191476c43038e0623b44758b6108660d54008800f002600c4017831f11be0d944978bf31bd2253c0008925123a008c79c8d971f3a233437e82f505e60c0c58c860509d211dc2ce859f0eda23a43c986170cde008279cc0010026004400783f90832258c39c87c70b6200cc48044339f3624ac1aa80130022003c79c88df06ca24bc2ce88e907ba24ec1788f9d000200b4018843108660d1c12e4f9d9bd2253c00080130022003c6cb8e0311993ce60098011001e3ce27cdc0130022003c1b389331e73356479c4f99864a24ca7cbc3bf1b613e562f985f50ed93e4e28e865e9f1f1b3c2e8874c9f1b06240c58738984b08ac1658c249f131d3437287489f070dec7c0c10b16ed3dd6164822a9ee70b2c1154f6d8eae) (q (ReplayFast.packedGroup 6 0x2d845e58fc70b6a0f0c7e28fc915853f1e1af8fc69f931014355873a9f8f020c040808505f20e1c7788e169f8b2d845e844979f4e27444e6870311d62d842da88ed137a3edc5e587390e6a0ae4350819117d2259404a80830102248c04289570abe2afc3cf8495092e38ac4da8fc50c72385c10f8ce3135a1db41b281db01520bd418b4e2b92ca248c07c83331c553f1638188eb16c216d47db8fc38e720fe47e0c0eb174d3efe39c83f9174d3ece29f84ae830b3e9c4e88fb701d63ecc38388eb16c22f2c2da87350d4206127dec46f0c1d3eee0fd86369f67028404f8fb29f731a1c4ed4fb78b6a3ed66098562994b0d541b48ca49f670d5409d8c4913513ec65e58c469f4f16d47d34faf83221e7a7d3c70311d62f2c7d34fad8a6217aa7d3cc990abd3e9610c82609f47181437e83169f43276c59789d29f3b01fc3f1820e9f3332645824f61881a3d7c0bb8ac89ebf0dc41914f5985d61bca712c63f1c493d561f88aca9e9f19341c087169e9b0f8c1da4f49869e3dd41a64f39803a039a797c27b0cc905fe192832102fe3cba1efc3df07c201ca79ac32506421844309817f09ea3cbe15180729e430ae42da812f0322157c2828c3e91a309bc4684f1d8b6a1cd42af8505094d3c4621286d10e991a6e155869a96df19145b74f0b8a96152447c4de58b0a063c0b48de49de72b2c1fa872a9dd708743194c6b8cea31aa76cc5d71d9f10743a44ecb8ea61b5479d4ec7936a005c00a801911f13ab63af82eb0df53896321869e9c2b00ac01486069bd317ec7894db981b6038c0b04da3817a2c5a55bc9a9002e006400a88da8b0f07ec32589cd0c8a27444de864d13a62adc386864d00c60194325869f0c8a020c0428d630e8e1064118801f0396161c3334ab78cd217b43508ab69aff0c9405c8b0a956f2adc3124d6d8146027c130871304b910be1df83f90146027c1ee842f083226e44da8d751ace0ce40e781db1ab307ec12e89ac9a9b11642af4d4581060204042853d0abe16b4711400180023c82665c0011d9d06a600081a8995f00047974c8f80023c4262dc0011d592fc60008d6c970f000470a4b798002323a5aac0011b7102260008088968f000462d40878002021a020c0010081022e000808a808700040214045800201124bac00112e91a560008694962b00046d1479180021e42585c0011afd2bfe0008bf08fc300043f04ae580022c52569c00115c901ce000807295970004565496386ae3c724adc5bf0e69254e27684d8929f0a5c13e493f800224fa49dc3ed12761cb24a3c35b05de2caa4a1c4fd1dd524ee0008687113e2b2c1fa868100421a3c334872b0ea624ea49fc6a10d4625d4466493b87ea239449d821311cd24ee000804300821c0c49d88f906e20d3a49dc0010086011447688eb17e62d8449d88a3158e1a843518639119924ee1fa893b070a07d419381770e5610e45e4493b917e21846cf81cf11f63d243034933875e24ae0e08210924b1adc31a443b8aca140c2b14303840a3ad431241d383b2074c569406786f210346cb402d83aa0bcc18b402386f20d42009c0f5024d0046326871c801f1b347b14001800200b4007837b1255003e000802d001e0dc4499400f80260044007843b11f6008c49289031bd2253c0ee8001005a0c0c0098011001e0df41bc88e7114a1c2c47688f317d20e8c74488a300ce3c14474406780021034033800f0a7a0f744868161033a065c1a981fb047e0b4416b8e2508a1249601683030002004c008800f17c20df47af491d833a044a273c64316a9008e0078013002237a44a78001005a0c0c492802306fa0de447388a503b61c2c4768bf317d2247418d831301961bf4301860509ce24fa48ec30300260044007802d00020df44738de9129e0de4452870b11da2fa40ed893b062e032c060830300260044007802d00020df44738379114a1c2c4768bf30602250c4a38669110a37a44a7891d004617c42f78775106e3e8a4a3cde9129e076c492891d00463a4c30185f10bde1db4272879292870c0c0098011001e00b4000837d11ce37a44a78379114a1c2c4768bf303b6249448e80230e42180c2f885ef07362b4a49dc3bf0606004c008800f005a00041be88e71bd2253c1bc88a50e1623b45f981db124a008c37e86030c0a19a4273893b079a24fe6278fa51f52238a49dc0110026003c39688e8887737a44a7802d060600040098011001e033c1be837911ce22940ed870b11da2fcc5b98be9062e0c6c37e82f10c060a4c390843a925f127c2eec5ad0abd16060888352886703cc2b14093840a2efa035c3cd01960c6a034c731134100c62e387e8805f0b2c3a3402d86060004017802d00260044007893f00d2239c38588eb179600c44a1806b128e15ec049859d125623a409c80eb1e9a04bc7aa406b927e00c44a180130022003c03488e7000201ac76588db012737a44a783030e1623b45b980130022003c2ce88e91ab238c446f406b806201a4000806b069a042c2c0406b8606004c008800f11ce1c2c4758b611e7100c629d830300260044007806911ce1c2c4758b61000200c40758f39069900c603580011e6a004c008800f00d2239c4a3830300621c2c4758bcb0bba258c20c834b1e1e228400084190026004400788e7127e37a449d80010b5617446c68093044e254a035c0130022) (ReplayFast.packedGroup 6 0x274c1b889b5070a22a44d485f912ca02540318923039e07d464281c90dfa0ed46d989b9158e0ffc70386a906761dac55f4979915215541f680610fde10e419180b901cd22a62aa89c107da0e1c19180bf03fa275c38188ed16e6212e34c89bc90330e1c7944555901a07f44eb83ed18ca153c2fc87311f9e274c38188ed11e623ac5f98d2915fa2d8440c884b13a2150429f8555113e078c0e389791b82306a425c5ed0d462c6442986250dbe1b7474f845905520a2411a82d90a5e12044258802903307f44eb870311da2fcc40683ed18ca181c0e785558aaa0c9a406c1fd13ae02bc5e741fd937a07f44e085f900c601840328819101a15046af8c6f0eba1d8445489db13a61a7c072900d179e33bc5664d5f891e1562677c0850106020470b8731072a1c6c32281c51fb626e2454c9bd10321d744ed900d03fa27042a08cf911522f3e29d89c4915326a41c4875d13b61d844e989650146028404a80811246156c2da8acd02261aa435588a908960fe43e3890f122624545ce8d29113a1c8c63a828b198922a63ae89db077e10d41eb8723174626e447e89b516c22f62406c81903fa27042b989c5101a22e41c489db201a22a405180a108a611541fc83bf06da1f1a454c1fd138215cc40c80851f6633ba406c1fd138215cc4e285b50af226a440c89bd014602840418081010a385c406849519de2e244d681db06c6012445489b501ea0bbc5d981fb0c6e1c4c229845507f20efc5e7880706252ece5d9833c99df07f44e08573138a26f43ae87610e1a276c4e98631201a1a84566480d83fa27040418081010a20343ae89db18a31644809480d83fa27042b989c50b6a15e44d48819137a2e244d6804918a2274c454852f136a13044068d9098a3029405186411fd920660fe89c113a217b440c8cef0a82274429d89c50b6a26f424f85790106020404280650226357c70b853d0a7e351469d889f09b2210c3508841161e31426afc7310146028404180810712114c22a83f907ae1f1c2168911164632cc6af480b85de202a677c5f903fa270440c806100ca1504677848f8a7e123a677c55918df38d45fb80e490331d743b08fa083fb32940fe89d10eba2e244d680850106020445c8e170e62028c050881908aa0f744d089b896fb0d8c241481986aa0df41ca89b513520bbc27089bc83fb07f44e9859d13b61d7480385ed137a382467741fd810a020c040859d13b622e470b875d18de401c2f68731014602840fe845308aa06141ee842d1e9e26b44de81db16fa2c6a0fec35506fa26d40fe82ef1032405a803d0071949406663a86b09b4b16e46d250178bda189280ac5b10e69404e29e8e22a023020c04080850a8614ec807ce230b1a2702806c66b13a61904699500b838e07d2804c66f189d401e35189d30eb6324a802c54b0a92227a801c26704ca071c0fb50018d561b8257dc66915f53ffe05f831501c226c27fec5bf188d3fee04280650a7a150429f84d9161e227a2cbc5990b2e2b627fcc965012a2efa7fbc7390322158a7fac0a1013e018409e813b016a03a27f9c60f0c2a095c32a4ff18cd2197a7f7c67f13993fb635b86f8998f029405186bf198d336631e8716983f190460f48a98e62028c05088a906fa268466c84529fd71aac20287369fd30de46cb4c318a0e30c25eacbcb16c22f527f3c1e9064d3f963578736819b17bc2f880cd0aa13f8e23e8ac10d321c8c30385ef0be2169414780cc9fb31cd4350866109ae3f6227ec4fd0a0e1b727f0c7ef136138ae3558abe8d3b2f2c2af856316c2259404a89230bda117c39a87390d561aa40c88abf0c3638ac077869c956b18fc55a4fdf8c7218c412886569fbb11b426c854b113d3f6e350866104f632c27ecc27b113d3f5e23e8fca9fab1d7c5eb4fd3864a02d45854fd181e206b40954fcf8ebe1fba7e6c35304a20d327e5c703160618127e4c42f0e8d3f1e33589d29f871c0c4eb4fa7926e1c0a78bc0a501461ae43ac86f69de316744e04e6595fa244c63e4cef8a5e11f436e8f170c0132962ce89da989702940518cee8f4f028c0508c4a892f114c20983f683fb028c04f81fb040e26b41c9864d04c9061617782f119b226d2057cfa713a226f47db80eb030a125c31f89ad194a1c2c47a8843015e16d41e140af830a3edc0758fa713a2125c31f89ad194a1c2c5f0891111d623cc48c83a31f8e18ec4e989bd12ca028404f8095010602044918085015e02fc0548135135203cc02485b51f8a1e9c2848fc30eda385c0fe80cb019e1f5473289c105ae1564627846f0a563a8a658c53f0a82227a3d3cfa713a2061424b8fb701d618fc4d68ca50e1623ac2da8cb0815f06147db80eb1f4e274424b863f135a329438588eb0b6a06147db80eb1f4e274424b863f135a329438588ed17d23f1c2fc896501060204491808516c232c47e18e171de21db43d380af11b93f0e7e189b483fb0b540fe82449de30bcc7784cb19f6e03ac7d389d1030a125c31f89ad19623296050809f194932c64de8fa713a2061424b863b13a63f145b08fc70c7e26b47db8965012a1c2c47983a3196203cc024879f0d560b5439d82b5048932c64da80eb0142027c65889a89f8f3e9c4e88185092e18ec4e9863f135a3edc07589bd12ca028404f8095124603d407d80f906be26a4385813b026a23b447580bf17d2)))) (q (q (ReplayFast.packedGroup 6 0x2042aa8e1701fe26a41b3876b11da2e7425b89db1e0a168c5f98185135a0e6c3c98ce303b62fa44b28317110a030448444b783fa275c04280830102155470b8731030a07144dc89ad03b603fc4d483670ed623b45f48bf307ba12dc18b8cbf017e27043968e950ab3156429d857e896f07f44eb8085010602042aa8e170e6206140e289b907ba26b407f89a906ce1bf46328c8288130f7439641858ed623b404280830102155470b818505e2380c0fe89d70ed623ac5b08185081203fc4d488ed17d2021404180810aaa385c1b38c5915d60bc41198acf1052259404a89d1096e26d41ff8bd9158e0cec6e285b11bde2afc3cf823d0a123b9449944b783fa275c3b588eb16c206142048aeb010a020c04085551c2e0bc407f89a906ce23b45f48bf30bf22594051809f012a018c4918379187631c432181cf03ee26f44e983171f5206e470380c115851026051809f0b721fa45ec873513a226d43548c3b0c86274a0c2c085010602042aa8e1703fa275c07f89a906ce1dac47a889d11d62b3c5b088f3123223b45ce80a30142025449189b90f32276c2d18f05030a01ec03e85b915ba30043f4873507f216844e886a10d521e5c4e9883b0c8610246998123077e112c31989bd03f6394408f8ae6830b07f44eb8085010602042aa8e1701fe26a41b3876b11da2e743cc89db1e0a168c11988f5113a2fac4758acf16c223cc57e8be912ca02544918185101a19d402f879715b221bc3f187b5136a0de4206869d1b2e0efc4e88de910ce2afc0d685bb0bd61ce42988edd097212dc7e5862703aa083a433c6af0e6e0ad480b47b586ce259404a87b4901b168c1b38965012a248c09183bf0b421a7456c89b50f6b0bbc3c28f66830b07f44eb8085010602042aa8e1706ce1dac4768b9d13b63c142d188eb159e2d8439889650146028404a89230db219ac3b181230b420efc56c869d08a226d40c287851fd62afa3ccc233010a020c04085551c2e07f44eb80ff13520d9c3b588eb159e23cc69488ed17d2028c05083dd0d3a26d417787850f321ed4228875f13a6219c06789c118ca149c45486df101a25e60ee828b062522a63508ffa90cf1dac4758acf010a020c04085551c2e0bbc0fe89d701fe26a41b3878511e634a44768be912ca02544918317062a07746328527101a1b7c3718def02e636aa406c965012a37b46cd45278a4e1aa478d47b588721caa3ccc0850106020470b83dd0d3a26d417780a30142112c1fc8af12022271234ec0a301420de4206844a81ff021404180810aaa385c3cc869d138a20344e081170ed623d444e88eb159e2d844768be903fa275c4b280951246219c4da835b1b6622a41c889ad03b60c5c06880c9110a186c3da87cd01fe06c476d8c01157d22a60fe89d7010a020c04085551c2e0d6c3cc869d138a20343b588eb159e23b45f480a30142027c4bc81cf03b626b412e81fb06720cf41fc80eb089637ac09948678d3a27144e0876b11d62d842aa81fd0e6217e405180a1013e018c030837b021604cc5bb80e91372006c4d081f7069a31c413383f90b3a193c39b89db0ebe324a406c18505de39ac4da469d93821dac4758bcb16c2021404180810aaa385c2da85630f8e1cd45ea869d0666064415c82f11ff11a762da876b11d62f2c5b088ed16e6021404180810aaa385c4b280950f8e1cd444285ed0d3a3c823ccc76b11d62f2c4798afd010a020c04085551c2e07f44eb85f90146027c031880d0aea27144de85b5078631bc433835506b60d944da89ad0f3222a40dc85f103ee31c412e89d103f631ca3cccbcb1b0a395c623879913a203ac5db48a983fa275c04280830102155470b886706ca0d544068575138a16d43b588eb179626f41e1811716c223cc48c896512461d943b4878700963b7c45489db0f8e259405180a1012a0fe47708c6d089522a63b588ed173a021404180810aaa385c04a89231e0a2f8a433c085010602042aa8e170ed623ac4068575138a16d45e589bd078631bc2a781171152314443389b498df16d45e58b6112ca025449182f505e61f1c39a8bd50ac61db415c8fae90cf16d43b588eb179623b45f48085010602042aa8e170e6217e405180a110ce31bc4d681c503b626e4189840d19c1219e04280830102385c4b280631246073c0fb8313062e06e40b7886698df07f44eb80a3013e31c412e89d103f63e62628c8a90ed623ac56788ed17d2021404180810aaa385c0fe89d70146028404f82ef12f2073c0ed89ad04ba07ec19c833d07f203ac2258133077e3ffa4bcc2ef0146028404f8947062e0efc05f844b19fa04ca454c80d0aea27142da81fd13ae1dac4758bcb137a0f0c2a7811711ea227456788ed17d2021404180810aaa385c4b2809512460e441bd89ad136a076c1778947062e05bc6c280d50f561eb43b281ff067210142038dd88aab22a44e0855513b6020c040808518a122a62aa8ca48ed707f47e1455587da1cb40fe89d70aaa270405083ed014625e422583550e0e23ac5b08371136a0e144d684510ebe274c4548965012a0184491876b18de076419380e7016e0edc4dc8ac715d6381c35488aa98df19a40fe89d70aaa270405083ed014625e422583550e0e23b45f98e9b13791dae33481fd13ae15544e080a107da028c4bc844b06aa1c1c4758acf16c223b45f984510ebe) (q (ReplayFast.packedGroup 6 0x3fc4ef866b1896274a072c66b12c503360728af311e61c0c4eb80ff13be08dc393872b0aaa0efc33480e51162204406689d10106020404283ed07ba33cc70b89b91aea359c5b681cf135a0e4c2bf423781ca2bcc47980ff13be1c0c3ab89d681cb03344e885ed01fe277c07289d3046e1d6407f89df1896180a11bc80d13b603944e980ff13be020c04080850eb2312c3da82371c2e076c4d6864d13ae0d9c425423781ca274c07f89df0eb21f8c3d189d7188a08da3d1c6b90102021429d8b090a7a176a11bc80d13b603fc4ef80e513a61d643d389b9019a27442f68c4b0c02028c050823713ae1c0c47688eb173a2b3c39183bf08aa1144002837107f226b43d189b48f4f0f5c3d348d18d721d64454c4130e8d212e7b5812313720efc3ac87a6901b039440289d28fc703944e980ff13be333c3f1480581fe333c4ef47e39de2276a3dac0ff19da277a072c0e50ed7276c34ec083010202142ce859120262702217c9b9077e1e9a11bc0ff13be073c05180a1013e33cc1c488ef17ee114c4da8455137231541fc82f7077e271439180f51206205c19d8341046e3562072c0ff13be10bc4eb874f0e4e12d433480cd13a217b408b80ff13be020c04080851c2e333458c8601135a073c2bf80e507021a72072c5f900c201946b689bd08fa27046af854101c91a764da80cd13a217b40fd82510e2a31544e280f519323c922bfc0a3013e1c5c38c858704b915560418081010a33cc1f689b506b2385a217c0ff13be32b407f89df096a021404180811c2e10bc350870311d62b3c4768be908d303fc4ef87531f921caa217c42f0a9e03344e8870311e62bf469485ed202e188c74f8469199a2c6430086dd0dbe077422c852f05521204426880505b110be07f89df085e14a64d884b587da2bba234c0ff1642277a217c9c10e0623b45b980cf1095033606689bc8503006c0e38b0a83fb151c2a2889e830b0bbc19e40cd83fa275c07f89df030a104c06689b9201a0a044ed418581fe277c093c757194103360fe89d708d226b407f89df19e626d40c28757024e028c05083f9082626e414089db085e15fc4d8838908aa0efc39189031a9e1b24066446981fe2e4c4ef40cd93720a042fc8063019a019434f89d30a5e020c02484c1092a18e41858660885f201c5678dc4850303fc4ef81fd13ae33cc4da8185024e020c040808511722e4c70b89ad0092076c5de857e83fb03344e9852f024e03fc4ef81fd195a1d4c38588ed11e623ac5f48d29159e0a0436e86a10e8e0fe420c8413136a37144dc4281810a020c04080ff13be1d4c3f78e17195a19a4397842f194107f62fc8701019a07f432b89d313b619ac29780ff13be11a44da81850e0e23cc6948f1b0dc60ab4140446988323fa2140c0cd13a619ac29781270c3203fc4ef81850e0e23b447988eb11ea2fcc5b98b9d12322b3c5e58beb113a11a43da833d0dfa3f8c3008281138111a626085051fa21a72140c4b50ed507f606689d313b619ac2fc806300ca1a7c297808518921c2c4798d2912321b743508631092a12ec23e84691381033607f89df0eb203fc4ef81fd13ae1afc09380a501461be437b86430cd226b41b4804916a61c2447688f316e60e8c48c824303b20a044e08ac108fa3a94066428181fe277c04080850a7614f42ed874483ff106465041fd8eaa331a093c0ff13be07f44da8185137a07ec2aa86390c66125409386430c8226b44eb81ff0406012438488f311ea24645f584c1097e148c294847308160a04095440b92ca025449180f101da2b0a140c70911ea2fac4758acf11e60e8c4768829009203fc4b28095124606b40d78abf00fe2b643b4883b03b203b417d8d8102520cec145828101560eb4205476b8a7635144e24127937a274c29781fb01fe277c2aa8639092a07f44da81850ed6275c38288f3123212ec23e89c1010a049c33484698cbe11a429d84ae824f03fc4ef89bd13a614bc0fd85550c7212540fe89b5030a1dac4eb870511e6246425d847d138223ac5e586191e360adc09381ad0d3a3c7c5e746b58be206ec301469d92ca02543cc412781fe18644de81fd136a274c297869d1132235c3b589d703f6277c2aa8639092a061438288f31232130478d82b70f6a12ec23d88f517d6240c04a89230bd6049c2d584fd02e21d143a686b50ea6104c46489db13722b5456c47b592ca0254078811f0bd613f43ccc8d10d691dae4e9869d11ae26f429781fb0aaa18e424a86330c8a26b402484c110b62fcc3b580ff13be19a48068ae113b51dae0fd86330c8a26b44de852f0c72021437182351d36270429d8fb28d3b26f429781fb01fe277c2aa8639092a18cc0fe89b5030a353c5f084c10e0a012466a89d68aab03fc36489de83fb07f44eb80ff1ab907f607f89df03fa2e3c2aa8085010602040fd80ff13be10641a583711c2e076c0fe811717e62fa42bf89b90d3a0efc22083dd1e262dc44ed8fc70c051a7607f89df08320d4c0408061076e34fc0b08543022515fe0ed80ff13be25a46b389db077e2bba2aac9ad03f603fc4ef84b7883230d20fec35506d226b420c8d96830b0d741b089ad1726275a07fc085010602042aa8e17030a26b40ed876b11da2e745f98965012a248c25b89db0b463c141cd8ce30f2603fc17a876d1f5226f207fc923012a07f44eb80850106) (ReplayFast.packedGroup 6 0x277c0fe808300c6074435086a30cc2274439683dd137209f43f1848483a3276c05789df010602040428d1f1c463afc0e2c5b5191102be0fe88548143030418b409f8d36400204ac085003e071c257863680c3018406689cd03fa183a030c0cd139a07144e280af13ae191c325863d13a626b44e8849f00c207f430a81e9012a157c24f852f0106020404288831232130402489a919f2401480740958106020404285ad200a388a030c0af13ae07144e280cd139a092c06689cd0c9626b431e89d1093e259404a80631246182c4af81f3038e018458e8bcb0abe15942d985b701d6198435086230c5217cc1038e77136a03bc65d834e80c303344e6863d13a2127c32389d30c9626b404280830102182c03181f30036257c29780a1013e018442c84c1009226a40e888bb1086157c2b285ad01d6388c29e80e902661c4c09a41d1893e14bc42c84c111a6198435082390dc102be0e289c5019a2734041808100c6021438081d10c7e26b412b860b0906277c2da80af0af6125c70b81f31c7e001c00d88eb13722d847978fd91a45125e06689cd03d232c2241c08500ca1b24330865f03923f7212bc0cd049627320e8c0cd139a0744125c61503fb033424b89cc83a30744380865513a207144e280cd139a07bc12582570e0623ac0fe848313be22362da8fb08907021404180811c2e0d6c4da80a30142018c0308cad08321acc44641fd838a27144e881d1010a020c04080cd139a1c0432a81ef1c2e1c0c4768be904ae092c0e7848313be07f44da86b313722c7c62189da8d67108c1a541fd810a020c0408e170e0623b45f480a30142251c1df81fd13b62c7c4dc8413089507f60668ec5139907460e289c513a2127c06689cd0db219240e889ad03fa26d41af84830c2a073c385820712ca248c47988eb07462bf45678bcb0c4e18a437e85f518623ad43598f2d119507f60e880cd139a19240e289c513a2127c0fe84831e2e277a241c5b5126e1c2a0fec9ad138a03344e6808306aa0d944d8861503d208ac1a5834f07f2106407589df0b6a159c5a187c6838b07144e9848303fa26c23e0c10b06ea0d3a0fec0cd139a074430a81e903f9120e0e289d303a203344e68649060203344e680630c2a07cc2a18d2283a303347f741c58ab603344e680830102021449989d70c9618f429d89ad13a227040e888d7122222e470b8963038a274410380850106020470b82ef065603344e68483092f1a747dc4483810a020c0408e17138203344e6806315a6185400d81cf090626a41ca8496890701245de8cbe838b156c4d680850106020470b852f136a120c0e280490f822464260849d19e6277c35180070e6a1cdc370819505563fe245cc53b11712b9e35388aa83a324cc4eb853b019a273431e864b03a222e64e088b919492b865858fd300363d220e8c8171aae27044e889ad0ab6028404f80830102021470b8963038a0bbc10381d1067a26a40758577192e04d20e2c9ad010a020c0408e1712c626d424180cf009204a40758cf306fa2ddc0e289b892c70d5c5be493396ba258c334893313b619cc338852f1266276c36c80cd139a185457089df15ce19840e481fc95cf03344e686150e021b2432a81e503f92b860418081010a2b842d885431c452b864888f711132259404a89230b4617ac39a8ad91f1a38aa499c6d9019a273404180850e3e2154762893307da0f7436b89b90c7e12124b1c8d70a5e1a7436e89db0d4224ce06689cd0106018c34386611d8a18540e483dd04f924863238b3e9213033c1ac8314911b0fdc225449780c203a4050809f01023fd424b81329097192c2ba480d8b721fa2402c0e107160c923f1c0cd139a18fc051809f03ca3e923dac3c50e451e9e0f78587870a0c822bac579072e1c6a205c28f051608fa0e8c20705de14bc024876f102e353c1228243067a3a8c26082d503a2116424e840a846f1d8472740ff8eae38d2066c0ff13be08dc3ab8237019a26a471a857513b608dc3d38587019a26a41ca8ff48f4f08dc06689a90af23bc22c3c57513b608dc06689a919f23bc22bac0ff13be333c11b80cd135215d42c38e35192d161e11b80cd13520e542c380ff13be08dc2fc80cd1352028404f80810e321c5c0998577017a19440ff81148b0f03fc4ef82370e4e03344d480a1013e02041cb87190e2e04cc2bb8587017a04543d1c4190695125e2bb811488d307240fa423781fe277c11b87530ed510be13d8660846f275c06689a90146028423489db046e10bc1c38455077e3da2217c0ff13be021404180811c2e24844ed80cd1352125c1c889ad085e2e3a24bc0a30142018c030849708a910be5f48b9d046e03fc4ef8969085e1c8a234c469137915fe10b834a8aeb03fc25a89de8a531c0c64e8f0e88d3275c07f89df0e4e1cac33483bf08d226b429480ff13be24840ed870511da15565f98be91e2911a607f89df13ae2014393866913a614bc0418081010a155470b89210e0a23b447988eb17d234a456786dd0d4211a22aac555138203fc4ef87270cd203344d480a1013e0e2c070813d026615d407589c518ce073c3818c8511d617b45e5856313a21b244464555900a274c39386691fc211f429780ff13be248438288ed11e62fcc5b98919098611f4066896512462b0474986990be217bc02580c91bed0336066876a846f))) (q (q (ReplayFast.packedGroup 6 0x253a67cc0dd064533d61f583e900e533ce268807299c3199c66ac29904ad333e2a4854b11990f961f2825a996322bc10b8042992f14ec29e8a7b196214ec0b18b7d150531ce3198e430c6d2fe63348c768b2f2d845d4452791da23ac5ce8b610a4e165c35485c30e69165e5c68e988a4f23ac5b08e0711da2e745c6873915ba17142cb8abe82c714ec0b18c9715090e7613b801682c70e740b183ed0a4d058e29d853d18e6150429f8901143e2fe41b3836506b627b45038a3515be085c61a8b871b0610fc396816315952fe629d8c7314923f5466a8a7d0a7a29ec2a0853f12022fe45438cbb8ea62e1a5fcca1f05e22a040dc89c3130e1c1444f800711da23ac4428b61159e17b45fc8a7f146a086461a872b87f22ea2293ccbb18e10e7629d8ce1143e073c7ea8a810a7a29ec6398a491386261c4a28cf3199e1cb439586690ea6371c54385270e0a23b44758be9107e2d846b3859317520f041ce8ecc999f287c0e78cce99e714ec6708a1f0a8214fc48081c70a7a29ec1b2835b140e28d461a8419150e33be1fc8ced982a2ea2670c53b0a8214fc480853d03c6281c25a83ed150e1cb46e38ce106aa0da479489ec99c314ec6398a490e0a23ac5b08bd9159628d41b88d9e99ab14ec6398a490a8214fc4808c9303d2287c0f28a0706ca073c343872d199f0efc74b4c939d8a0fc41f78c9287eb089410b865487e7333c1f983f51925333e65d81a90e59332e1dd819f02c1331e20780169977038c1934cb18b222a12657c3db07b201ca652c3e707ca01ca649c073035234da639cc9318e623ac5b08ca4995b370439c4ca58a762a1c29e8a7b0a8214fc4808dc71752326639a83f90d422d52649c53b192632647c38a84993314ec64bc53d1321324e29d85410a7e09ec4804c8d84f60732639c7050a76323451a835b18e6287a646c3550a76150429f8901191a287c1b28a07042e323a646c3550a76150429f8901191a323e206834a991b0d540e3886098e70d541b089ed07ae3ca261fc73715ba30fa638cacb0e5901860308f5482ff01840bf4c6f80c23bca636c0611e6900060308000835301840d44c6780c232ba62dc061191d2fc60308bf0970f01845c34b7980c22de25aac06116a92d1e0308b46802f018400b401580c2005200cc06100311a560308694962b018458a479180c21e4257fc06115fd1f8603087e091ff018447f4ae580c22b92028c06100a12206030888080e701840394acb80c22b2a62cc1dd16320a4c1894c5580c2025400a8019002e011431a4c51853e07da625c0610032384a624c0610ba2174c6b7461380c207bc78c861309ea05fa622cb1d159e318c37e833c87bf01841ef4bf9958e1a8c7038bd90a0e0ffc17b8dc517fa3a8248ec0dd070e0c8a458c06115961982408c06100323a0a291c061069e18dc48e86328237069c08d449d893a148c260430386ae081c2f681db0c0a229c4588b1d159e1e0c40890170c4e0ce419e8303047e0c4c18b850503220a2c0b787d517f1310e39d8cb5202d30ee1c281f4981b1b4479d4c098cca197c163827c979f018400b80150032228a5e2c0610d722d1a5dec2c504f9030e061838713dd2df6030875d170d050657e89130d4631f2008c3930ec20042063c6450c6502ce56c8769018e0504059410f821e0d4a5b6c1e519e92c8600e81128177067405d43b3876619924efc5ed1581276e16682c50cc1275e31d8632897711f425d44f389d613cc32f49d386c2285a4e8ce050e052736295847b0975202636287448a17142c40449c5921e2b1a4e0c3ff05ee345a4dec3ff05ee0d024dcc9a11431086e10d8c34936b086413149b189ae12ba4d6ca1905ee285a4d4ca51149a280452789b7145e25ec0724965949a076c50040bb8176057a4b1c47d1a49253e03080151995250e2f68600926f086c1a5493388523cca493c5d5178912f624f847d0a5e12f4623492380c2005c00c801511d124760d1888091970b2c04ac061012922e603085d71b7a005c00a8ec7008601041a9489f846601a2270c36309c1001e18080068d270bbc34947e3846626820e9c02903a51e8e01e8f228ed70c044d040078e62001a38ac03b1ced1a761b28c828d270d6464644978132340a242c9511cf1120e3498d0a88cf1474606430b813a250a157c6c90c71041e143810684af0b0c185424b8392253a11cc061002e005400c88cc83fb02ec48e41d188321d4c65040cd80c2005400c801712e90296508821f1541028e0308c08812b005c62d4085956204bc542406180c226f2041c3710f4502061ff8dc480cb006c0f48b0a80c70efc4a3406183fa018c06689cd014a028c03086471ac1018603080810472019424680850106025436b80cd139a02140e8409580c2019411c848d019a2734031863d0c22150406689cd0c7a227c29d80948473119c030408180c2119c0308065091a018c3ab80810aa61c52040c06319e626d4042808301020184032848d0472385c17780cd139a1d5c3c789ad01fe26a41ae846f0c8e18f44e989d10a5e081c7518859159e0cf429d8d0484731d5c06689cd07122fdc38b85570c1a0c920e8c53d124d018e03189b10ed603344e680af87da3b12031c9d706021a744ed80af03fa07444e980630e0507464ed80cd139a0294051875f0df6192424289b907ba0aba031c9db015e) (ReplayFast.packedGroup 6 0x23ac47a8dcf0a5e251c48c8b61113a048c0eb85a31d4636cc7f584e917fd03f63b18ff9091a415432f80711c9e1a8416085431df241b42c585ab0336114c1aa83871a0e03f4568506d9df21d8c0cb8453070e2b448368f159e2a294a836c70311d62d8463e90568c5b02ec29e815f9ff21234803865f0cca0b1c037801b02be023c36b43e9859a0fa48368cf506e213b41a5862d0cbd0fa6166865507d241b6727853d09190fa667a83e909da41963328c09039630d2816c3ad1da30ea40c7814a9a8f29fc64d89f296b70d4c04a9061008502ee81c8ab901752c06370828d0db902ee16690650ba640b46e9853d0a86152c05d80868c1b0eb476883aa817740e430682cd08de123432a8ff900de19942c580bb04d2056409f819716022ab45548aa3150a351c5334b018af603f438188ed11e620a448c8b5b135a2c0481a906b8b3a291a5adc3852096019405f813b10e6011c52c8b5b14e540b62e9902c9a8f1c0c297849f1a8d419629e906482eb05e40ba5069849e112a833ca31188e28ea832c2cd0a963e3c83186d120623eca831c0171fba248a830c22106a5417e38188eb179641762ce905b94e229ac6238a5882a701b40a9808904f941660678872a0af167453550559ff2401c16380168ecf113422883910ecd077e3eb81dea0a705c4439505185ee28fa4bac0cd19ae25d2827c0f90f453f8e7f18a2ea09b02d4020504b870a0c9278ace99147e0ffc78a415f82be0e7428e858a858f197c1638664a0930d6c1b389e4a08f29345638a38a08b410c3518a3d17b22942821ca4f17b228ea62bca771456315c4fc5041811a1b5a81fc66b0f6940f60f58320a07728e45978a3ca07314f4248503794ae2ac45169035878a0eb2819c3ff173140c61ce8660a05f09cc3324159833a05641a981cb010d40b61668f889aeb2a145518c4714cd26b66ba89aca0570d341a580410442253a814c3ff1465409e52a83ff14812b4652a8aad14822a144fc82f707fe1c0c6c38ad115e140960ed8a2aa0470b8c37b502187120c8a80fca3906b6288a7ccca43145a0bbc7cc501d950a28ac520880b13f1204e2e886cf1025406e35c8660a027198433284d50dad3fbe7f78a86a02300fc12e500f93422f3a806c75717ed40161af8b989f271d747294ea19342295a661ca4714f2001c50e4ab98ea6394a249c37506490ece67a8322859b14f41d981a7059a276c2498ea107f23fe432f851d0032330c80243b3a01a3fe41d942cd8a7a0b32249c41320190b368068ea109263e4c2a583b3059a197c28e801909210b361668ab901110ece1d9858aa00b0054802500d8a7a4032661c647198540367508549200f3fe424680711811401647285ab16ea239a800c8e716ea23927ffcaaf1fb61c127fdca53155e227c5084ff989da11942464ff599ea0c9a7f7ca49000e287a7f6ced312511d063a08a669fc7292464d89e69fc323a47eec59d11f525964b28a189fb7290c1ad8a2c9fb30dc44b34fd18ec22d2a7e4c463095d3f1e1c583229f8700540104fb98a92152c0454f33816e3cca7d9c5490a960222750c53d1d413ec654f8a0f14c628f44fa818d15013e1e2128427002d3a867508f869f5f26846ea8a529f4b1ce439b8ea50d463afa7d0ca53148e3dec4f34f99942a2abc5168365142a2a945578b9914853e1e00f8491091a18342768f871f27069c0cf858a9f0f005c05182c503993d9e2158429002d3a8629e8ea09e6b3cd47aac9a114a93cd64d08a57149a293c5978a509e6705dc0af4f1b8a2a3e4a598c2f116613a8626a8ea11f263c6a791c7e10e593c8667a8f1f86e20c8278dc08f003e006c2c5815f00de123278bc59d14dd3c5639c891117c21c0c07e4ef98fa22ac2779c59d14e10c0e54d899f13b22a8c5098a4114560bbc1814ef1956216d45424ecd8b6a29f275fc5b514fd3a9655585b515013a8626a8f2e9d3316d45414e97842e073274ac01f091a13b47974e8d87ce01ca278c4f109193a0e77c88dd080a3a3273ccac5067139de03984d1168d39460d1819d0779393e037807107ed016602c90169c870fec1fe8abe9c5707bc1c283289adf005c6b74e138cd63212704c2eb0c860992702c87f193537de35d86bd129d33e60398cf519f126d60f189b49aaf18fc0f28b129a471e2402548c58c7e18ca45cc2c904511d0e02f88c50cf91d06509873f93f22eec55445818e8217540ff87430e7e22e42b7c22706a616042b78cd68e83151c61387410e9a348c6c9854500860d4a3a0c42908561d046ab80cd0a8a022a1a3c3470c7137b61bf842b1bb304241a84d238222348a2c0c58106a6043c6918dd90081160621585809bd7044420b83529ac312b420b84151ac137a644e85ea9bb312ac31c4bb786f22eda6dec40d076d36ae10f83790c86366e2918fe89adf005400c88e49abf357c1a74d6d882e028c1b88415129e0d3a6b0c0171ab1357e31c86cd0d96253a3ebc7d70f2535761b98d969ab312ac25680150089355e11280170da6137a480c019002a005c4804d4586e62eda69fc3eb036d34de58580e71a6701b40fa4bed86d201243858bed02510e861b4804907410a6e14d82ec9a4b07a41924d238da61b544a74d1780a615ec09c4d0b948e28cc538806714090af615e82ec9a0b0dec5bb4d03883a1d1a224c4490e0533f66b887470d8a)) (q (ReplayFast.packedGroup 6 0x1852689c0930ca933e6082804082ff182c344817e984b03741944b998be6188a1fac3f5012618244158654936f1a8c60b482b83de18541c28c5a844330945cc822120250fd638180630126195467c89b710560fe42a4854b1f9a01041fa8c34905723ac5b0873710560bc45834afb97d22e743da8afb163d26de1198a450e06294452786a3136e25ec19588f311d62bf45b087370e6a06542a18a49093e2e442e386290bea0ad47ce4cf9812619541198063135a33e4381854310560ffc4bb89b3147a28ec5188a351a321a8c2e39090905723ac5b08737160e3a444768b9d17c20f143da8669105533e60318093148a293c5288a19145e1a8c1ad870511e623ac57e8b6117961cdc66785431491333e24f8d131a192d9e2ce8a5491bf286c1ad8a3090bf28741ad8a328127018c304867f0126217c30a81f103d2302426b88de90bf2ac452b86490cfe182451682f1078a18545578a15145a0d940e78b2a812719fc0318609012618540f881e91812135c42f8609012619fc30a81f100c607a460484d70c92333c84981e903e219fc60484d109ae2d9c1aa83690a9633e446d4b6783e219fc0f487051e162d9c35086611f66092a785c67f1812135c83f83f90a963aa6043808906e22c9a667cc0909ae3aa47858ccf2066424e2a588a49d53152c451409380c619240498ffa9a8705c4754482b905624441d4873704d2350a049c0630cfe192430480928317064c0c5471581821c52049c5431342024a848c49f11e62bf45b38b910c52100420185f51f392e660e58c2492db0f1417883a8812725ec4db8a45149e280450c8a4906ca1c1447988eb15fa2d845678b99065625b41b2870511d62d840188bcb11e62bf424f8d0d0e6e341c314819301252e66018849f14320d944db897b127226b45178b9917fa318c202879f211f17d4796508d9342293a845c36506d2278a771c2051dc525b6350896c8317062c095508994020d7c51746098c1202ea843c363025140066578dbc80c7018c63386892001383e2978e0ea0030554657865d0b56152c2a483bb076e09ec1fc90008cbb162c32e83ba9f43299c7ccc59d14b10b3e36382e3059d23362e88808911b299c24f8a8483cf108420f801680c722340f388cd00c623962a488df8a9623920f3cf2f04f63e6426884d50cc2079c03986d702aa276c67d48cd8a92217e2a588e680c7223405d80630c2a07a42a4854b199e3e84010870309a2162435188eb07be2d8442f83b680c71c0c44680bb11d62d8430a85490a963e8426a858900c609ec67d866113b61b5a031c5490a963e842c484d5039e237c0448041119a008436b86a30cc21cdc4af83f91f9a0edc0318f0a9f333cbc13d81cd09aa198416586d6911b02ec324888d20fe3d8c6b7908720fe3d8c6b7815b1f3233ec8444f9987f210847cc50898c2a0ee64af83b903e540e61c38cf8911b3d8c83f8649017622346259039210f18540f49084a07341fc7b18c4b0c2a056c4af903903e6104467d5039853e0eea625c0151895223605d90390c2a07a42a1888d210b1524841c54b010d22367b1907f0472006400a890111c61c0c44688eaa10316d462350399ec641fc32480bb0e0618544af86610d422d9c1fc903912be005c0f9829f07693d8e35e8f62a0ff135435d865ea0fb2f5424243b9853e0ee283dc5b514d541e62978a58a0ef28141038a32a0eb29545338aa3150a290424f85b520e70bdc65345cfa0e628aa2e5c5cb0b9e0062839ca6714ee284c54d84e113f141be2ce8a32a0db0ed415d844ca0bf0bac1bc844a8177152405d505d943a076c50250558eaa35c2825c6a31a0d408e363875920454116020804306aa0d6c1a888f8a073056c1de50258a32147431c4fe18446005a74ad0251425393e7278a72817702ec2a5853d1d2a3f8205dc40901753a5629e8e95017540be1eb8818a00f073c8254fb190ce2b6a73bc6b91ced3e86797808b0763197c16386d6859b162c1d88664817714f405d4227844e0d2a05dc0bb0921057e3518628817714f405d863d0c8e0b340af49a993522862166c53d05993c567d88a26859b02ec16687570e92174c2e890549ddb345c5384e99a0ae2a12727c59d1551345e2ce8aa296731a9c3ea40fd95462a145548d2714cd03a6084894e81772ce442390390c7e02ec07e87270e5a0efc1668f2307da0fbc1f8844109da122c604906f20aa268400d89ad033a286407485431a2e3e8259cd039017603f43968b390c92057c24587e096733f5432a4b27812a253c1a84ad196723a8a373ca51000e289a316d06b14a906760d2819c88a33a64557419d833a162a160d0450e6903f629e80fc82b32abc5528a69150e1c0c24f8eec81fb40e407e86490c7602ec1668ff9091a401c32f8665164e072c35086e70d760e740ac84510a863be472782c10b1616ac0cd873508a624441c3887920ba2b42160cef9032e114c1c38ad11e2a417c2da905682b30564836835281fb02ec81c82cd01fa18b431f88470a7a3fe480390550cbe40bc160876308a311440cd81970b1540ce17b835f206541c60208043004541be4238ff9200e41543328d9302b241b60d2858a9f5f16d452443e986e60c8207ec0bb20720b3423783bf07d218b431f884701fa122c67a89a11f5e3d547fd893912f626dc5228a011432295c5288a2f11e6) (ReplayFast.packedGroup 6 0x420c480801504723b1c3818893006a238c452883d093e081c1af88f311d6112457e8acf1796311c0c98c630c521bf42fa8f2d1bde141c3cf41eb80c63cec00285d30ba23e2435c867f03d60b3c330903105d2408c13e4f898eb2018a79dc0631f1200143048f3b00c53d8e52390771b8a28ca79dc6b90cfe3bbe4ed8eb18cc239de12586149ae33124687cf630dd635c25e2c6eb20fd001600280630eb22f146878c4900c61d6469ac6c70e8d2f160028063083a106c6258759119925a63c8907e8ddf0d944b44349802e006445f42e788463e22002c0630d7200141a486eb0d02234403182e70cd21d142e88f3b0dde248a408c39108a51bbe5e78e171a6a1ed2329c42516aa02221a4c0630d72194c3ac82eb0dee07ac167c3490ba214d20f5c06f178905ee6238aa2800b018c35c81eb0dd61bbc3c886850d0639dc38188eb17960b9c1f582cf070a0014226817b08360ca40f18745119a16ac234c01500323ac2167cff30d720b9c408900b03ea11a433384d5002e106c167481187d60b9c7a08747119a05641fc841b002a20445e782391dde3b1a7f9c4131fe53ac64808239188e238a73bc5cd0e8907ae03186b90eb20b9c851865305d61bdc0f5806f1f7214d20f5c1eb1ced0b9e20e85d30e9507ae35c8eb103d60b9c32f84d70a96426a7cec4271f0e006400a88fa978b13445e24e4795fa34a4353901705521b7a713ca1906ce279a645ce1d1c8d025e2f68c8480c7018c04b864e860b2e74391830511090c1e183860493bf05ec0be8322939f29cc5978a7693772a045978a84931b2ac42ce8e8e8e5f1d7c3978455036a2bfa04bcfd50a7a025c77c493d9916162a463c30710e5025e7ea809691130de42bf898d20e121b652482f1143d19762da8a5a812f14f404b45cb881a12ee6578f9c812f42c4852806320661b6444484bb0b96425c25d85ed012e295451584ff85e2392204bc5ed09fe262404b8983137e25045238a1d0e060bc41e288ed11d62e745f488291d222d8456a87391dc239143f9817102d20c640ea860c812f17b44c4847d1fae1c0c01488ed11e623ac5f98b731d22246457e8b611582025c73f87390cee389c8558a1889ff24f44bf89bb148a296438188ed11d62e747488b6115aa169c43644bb939e25445308a9514e22a8c512870311da23cc4758b9d12322d8478285a70e6a1ce415c85a5189e231c358850509fe12ea2e5c9df14be2a6c38188ed11d62e745b08bcb0e6a1ce435083f916aa311c53e854b117e135c5a3865f0cce055413c85cb0cb9277e36c85ed1f4225744ec8a6714ee277c515847d1fae07748544fa18b3a015a713c8dd18530c1c2a84889a14a018c36c8fa11852267c4ec8aa31536299c53b89df14aa17b44c48fd70e060a444758b610e723b84444859b0cf530a60318f171dda3e8485285ed1f32262438188ed11e623ac47a8bf3173a3a4457e8b61113a30a473f87391c4e16745238c0595aa3012855c5a71c893e860318fa114ce29dc8558a9a9f43018c78b8eed20663e8402b85ed1fae073c2c3c3d70b0d42c653a8bfb8b3a2ab256ac67715a9277e5fd89dea15f1ed431650a58a7a4292856c2f111b942ae55185ed1fae1c0c4768bf313be0a4423e89d912ba1b64854c59b20a639f2853cf05189d42962da85431d31428e83f80170d7a40c2850c5431de1427e2f688dca13b012c261509b807e010c1c2825c8cbb19a439183bf0cb9277e5518a6713be29da84cc4d11e5d425e78b8a9aa12b3d8c00b50939e5e370c2688caea1231ab42518622a06f0dc41a5503380c6194a809c015102113ee27d86229d1b3e741f28e8c80030004396486d8fd2391439c453190da14c27f9c3df1f3b0edc1da81551e153ad675a873705560ad411f4f5d89d21802785c27500e53a465f9867509ca250a73fc03d0076189a6cec4d109ed344e14b8468909b21342404cf38d5a39fa14fcd6d0699024e14f8ec480c7182404986870c2a018c67981e503da209c6044cf38c12024c3438615015e1a1c4af8665104f1344791429f853e1a1c0f4800109a230220acc355184a361a08eca51158e28f2049c60919e6344c748811d19e62ac40318a5701262aac5578aa5134625844ee8609145a0bc42a1870311da23ac5ce8829171a1ed433486711fe6056435086a70d4a1984134903712da063c0b48ada82b32f2c5348aa5150e05644138d0c99e70474558806314ae1824689882b155e28b47ed8fff15f623b21fac5a71eb904763048f9d1b3a3a441fa8d9d14ca3e745508093154e1a8c03183790a862a0c24f811d1222243c43c8cb3173a20a45c886290bea07ec78583f906a203ac686411d87ea36745328aa10c12024c556806314a62a9c3518f9d1452150c541849f04660cac4ea899b12b21cdc703803108063b843ca807f1046200c67983c505e21c8c7a8890305b215c443c8289163e0c642b2811d06dd33ce33486730ce2185456c81e503da05946798c089b3b3e7403183f514a6001c514837107ea018c5298007145218240bf85490c2a07c40f48c0911ce134403980d91b393e761fa8aa101262a9c351806314a6182451f83ff158e24444878cb3173a20a41058d1310563c2e5298aad154e27544ac8a29171a1ed4598896d09d219a40b482690cc219943cb84d50ff21b5c15282709d230dcc62dc1ef18b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x428a645caaf08a21a8c64550a9a1563a2a851c99b13aa21fc48790a3168242a455f50ab8cde077458c50a99c0e1a9c557862519fe083451f506d8b3a2ab47ea8aa69f4b2ab47b0d09b15313ace3988fa49617150c585456f885215ba48ec3eb12390f861f08f609cf30cec07d80f91cf1026e04d8eb29073250441c4b7f86e22dfa7e2c5c71f892e461b88b908dab103c836456f8daa15ba622c2071889227e180889e876700641d94c35882e30d20acc1591b9d3aa60458ea89aaf007c6ab46538da2194a0a9c15502a540d61789034a14b156c0b142e78eb20b9a6d1c371184115b62b68da292a711944a9420995b2313c55f82090ec9428e487887f0b6e2bac2b18aaf01f633fc51f42098d4e082431247a190861e842af85b3099141fe33f907ea13f02ac306451f96fa147a84dc6870c1e35c66b88610a12b1a1c04986109c832a044fa8ea51c81351e6a38a3a824b1bec092853496ff07bc1f4844504cd26a663681ef04ce098c16f82308a3f150c0a7851f07122dfc4d49041029e147c4d4859d208f0e245bf904714f1420e0f783e8a08f29c453986a314d616d4732c735196f24447328a5898db07a463649a9829e2cfc28fc51f029e26a476a84cb0eae32dc820caa31e772a14796cf2d155132de0a7851f1352132c3ab8971029e152c2a48b1303ca3f724d4c9a915462a1465b8aa91e763cb65588ef11ca926a68358e991de632dc79687d10b3a160c4a089bf143a28cc5398539078a1dfc488890f0b462e7441487b518161f143f889a89017202c53c4cb78a3e053c808480b943a28cc29c89eb0efe32dc4055033902a202a808d011206319fc30786111ff21eca815c3970e3940a633486dca04719fc30786111ff207c40f48c08a02319fc30781ed8c223fe40f681e51811402e0f48b129e6f183c6b8cff9166b0b1c80549a9902e0bdc6ca88e107523b94083820d1379173e2f686fe8a3f147c79d851f1dde2cd42e7835507120e4c4d4859d14de2874539839f1409173e28f87570b9d2cd65af851e8b9f053c38b451f9dda173c59a851f15363f0c51585ed14aa150c687cab11de2322a59ac5cf0a86147c52a8a9b15623bc45548fc30bda1cd44888879196623840428bc705ee3cda28fc5cf0a3d273e4e78a6e9617152c2a488af1ae22c2a2e7cd0f166a0e4c1be8395135a330c2ce85ce966b053c59a40e7816e05dc073500b84961992687c14f167d12c67788d74829f12c45be814e95cf001c51244b18a7a3bb429e84b090a70d5c1b189e48963053c2588f3b1a1e12c629e84b1029e2b9c32589708283127c0a0885295cf14f4573451f8a3e1f427f9c6e715553f3616482309f872aa43518ab09f13023c82044b18a7a12c27aed04715393ac6046841704563c32258c14f09623cec2588d0f829e1d5c3a487450a92107420d86cf1a1d1ef600b8fc28daf1ef431144b195ce12c40a786090dae0e240bf46d78c2a07c40f48c0909aa3ecc36b8eb09ccb21e48408a6a8443192c304837702fe152c2a48615044207a40208b2295cf150c2588e65153629dc07eca850bda2aa44ec899f12ba299c23e84bd01fa16cc2db885b10b22fcc58e8b1b0c0209041488ae69e771d5c3a487450d9e0b3a79bc0eb03f62c8c5204e659cca053c79687d0869300541a44f2d8eae1d243a2841b083a1b3c788c015002e00647ee4eef8eae309a630c1cf18c13996258851f9e2e16744e744b18a7a3bb429e814f16be3be429e851f029e191c54d85ed14aa2d7c32689a1029e1d842a184b120e9147e29e851e9083210c420405588fa0c8c19080bf039e01526b8c1c70085147e0a78761029e2d7c326862d0a3e2682473c49f17cd147e0a788e70a8618b42588f990a3e21fc8408e988a3f17b428f46ed8efe281a28fc88505ee41ba258c389169615f42a5854915be12c45c884d50d7641fc376851e972335b48154971934218b2473c14f0c8e3c5a409ce65172114e68148a4682f70d5c514414f800a19540bd85490a96239c4b8860900c6079430a85390d9e1b440a78c4a8a7325c43048549000a018c29c88129a23106c3a6483994e2260c4df8a6b1a2228ca0bdc17b00c62ae44b8465989ca3d72238c6cf107105ee0318971000a195429e870311d62f2c1198d710da21b3c2a18471150a05ec551892314ce2904686842b01d63f32238c60900c61b3c36880050caa14f42a48d0f029e18540f29082829f319c32c814f0b1505ee5338aa3150a127c554852f13b2267c4ae8a770e06112447988eb01f603d407c891915fa2f2c07e84c102f611c402585b3158a1e1c31385f50ec935c64b8860900c6001429c854910261952687c017179f00547ee48138e8a1d3420e841b087a10e477780a3002e005430590108a73024426a8bc50cce197c13e8689003e14e4409854309612f1626a829892e3001432746eb979e08e400c8017002a3b1c45f82f7213d1b9626a897088d30a2436f43b3802a005c79b88be85d30e141d942cf8836107449141eb80de24f2002c063059e07ac6b88063000a07ac16784690d7219fc1744469859e018c0f588cd00c61bac3728bc505d33c442a48661189609ec84142e78d8e106c3a542cf800a018c0f582cf0b5617442e985cd0e0623ac5e5867f1a1e425423442cf800a07ac03182e70c921ae433f8f110a92198483f827b0a86) (q (ReplayFast.packedGroup 6 0x28e62980a3110218ca021c043008a18da687c5431a1d34d63ae8b889a1f01546878f9f0a962e8c65cc54919720152687c54b0d9615245aa808a997312bc4ba86cd1a1d0b36746868d09a20b343964c538c6e232c318451b8c66146c31b4bf59bee1e443314937926e27e21b6c36d0e712f3e00f8e7096b729345278a5714a22cbc52a4ad380a2099a4e7c07109de2b4a4ddc9cf14fd24261778908926f27cc4fa8b2f13e1239e2a48fb900822d6a466ca4311ce28ea43ec4130e9101562a1805489c30bbc27048398222253a080c39702011bee325838d1351173e1c08db68963107c49b442782162fd202ac70101260154213841318a5109e02a84271faa3a62213c055084e29f45438a7f16fa26ea213c0551f263a62212ccb90e6d015638080930df62f3c21288ef07ae01542098f311a260ed202acbcf1faa3bb4212870101260f5c47786fb00aa015c5378a0514f2344c2f683b507f210343e38a3314b2244424f8cb318c50156212870101262f3c37d838907ae3f542ce8a9b14ce17b402a4425979e3f543b08701012612c42128d35119a109c2ce892289632f3c7ea8eed179e377c37d8fd50e02024c2588057143a29bc53b8a0514f228cc17785b506ae17b44c189bf12822964836849f1312173c6318839116a2bf42038bf31226168c48d8cf318f912c65e78ddf0df63f5438080930732167425848278ec221f2258c76115363bc42f68a67096211f443f83031a7a2fcc175864d0d42209c3004ddf8e02024c20684bb0d0642641be834d06961d847a78b4b0a9208ac04481050af903f607e8a9a979f1c040498b7d179e1bec5be82210b3a1bec1108aa315363bc455484bd14cd1bee38080931f261bec47781e90a92377c2ce854b11f5377e2a588e88df7377c323907f0cfe40c43b0864705d639b437d4ddf9f261c040498ddf179f1d5c2098653084e3e3c72a892300322f3a6efc7010126377c7968a71128226fc02b8a1d14e6281453c8a3320ee1a8c1ab82ef18fa3e1c4888407080a205c65981850402413c3144f2d9f263cb47764f8799723aca796c59d1f263cb26efc40d06fa15242a58b77069601046ef909307b6319a798c7551aed3996211857e9cab194c00b8f87174508861108a70996f07a46464c9980da07c45724c8b8c2a02ec3084c538ca63e3c5d1890097f735342534b9989422e62026c787189e01340eb82469777127c5dd44278ba6109c3a446db88de09b2212d0550eaa23342128f3121590aae15586db157e06242f549cb88b21812329c65302ba272a5d1c15b19f64212329c6d104f2194c26b8666884b10947ce4b8199321ce24e7c9bb14f9239e81d8a408d2703ec8274221939e29e2049c693044229d45508a2911ce17b454c809317f5239e11088e7155e294c3498a2908a2018c5c0909521612e0653a8aa1153225a451f83710b3a2ab47ea83ed154e0c8435181cf164f1cd44888d5b18ca2c624b4c2f71701239e1108693145229d425a8bfa8a3f32ec85840938d0e024c84a86090c2908865be8eed0d2640445938b7d0a3e16ac2f68e6504422a1454d8ba31ca9088634990111cca239c1108cb720d5239e3498b27202239942f6851f0ec2314c4738b4b0afa247456f89690bc1314e4908a4c91cf1a4c59390111cca17b44908a7d14722a741ff88e714bd2e8e3239022964f2c9c8088b7d0c5a2df47328ba30a3e16ac645822115623f0c39a891110f232cc04280eb18a62c8a110c59d16fa29e44e78221208d322e5be8e65196e2a145589027191532de5be8e991cca167453c8a33196e1dfa5d1c7611cca147c5d185e121022df473290630b3a416a5d1d05b1cca2df428f81a7034a2e8c2ce9063a0ea2ac282dc7611cca147c53c90630bc2416c840cb4b0afa24744b4505b94f2147c2d5853920b61ce2831ca6b0b56069c0d28ba30a721ce4488887921022962732cb7d0a3e17442e98e64a0232df450e8f618b3a28aa78dcee51b29322e4738a6690830bdc4208c9a904f19a437946938d262a8453a8f61191617b454c901117f61a1c7ea8f1b104e0ec2808ca9915722fea645c69314a629d4550901117f63f546458aa6a02332ec5fd46939ec21a4c5be8eed16fa3a6483185ed2022428c2d5859d1cab2ac472a8aa8a14716ac53c8a730d461cd482dc91110f2416a808cfd50602425c3239010a0c717442e98b7d1ccb1d5c6068d0f802a329e00c9062916f1be445b86f28d271a4c593ca7116fa345a349cf610d26202e5be862c8d272c9c405869316fa16747e18d0e964f202c34985ab14e629e43518e64901717442e9880b0eae16ac5938c0d12012c9e5be87570b3a0b3c3a386a1164e34ea405c757181a42b2349cfd50c5a0c047ea85ab0d26202c74c82f1194d202e1ca876110162684175864d0a1e17840d390a2901717442e98d3521591a4e1808fd50d26202c74c82f10b56329e2ce8ca7164f127c533480b8ec229ac4058f4f13411a4e2d585d10ba634d44808ab7215a1a4c763837d08322c9a349c693078a3f544914d35883634d2856c015003242b269ac7551a69238e00a8019002e238a856c01711f542a600b8f6720c141b62508ca69ec3147c53a8aa1029e41b42f68f6117f541b628f8a7520da294a851c1b308a541b65418aa113aa25642ce8aad215a229c8368e1d116a322c55c8a992152) (ReplayFast.packedGroup 6 0xe5c3e5443f8e4a29e20ddc1bb05520a2410887ff05b110ee1b0870687ef29e44598a9c8497178c53a420d8d0a260437941eb80321ef20acc63f1e31053e4f38909143102ce0f48c8a812706cc40840058a7a00140498d5300a9024e2a180928137173452840938a7a147c0498f8f083200142d98cbb01261b3c2e987451f1e10f421c809b029e0fe426a853d016605645e284710cce19a41258257177a097c6368dcf0e0e416c4758acf0b3a3d8a0acc53d0b6632ec049800501361b3c7c78745087210f4059870311da3bb42ce853d148e28cc53782f71c0502ce002814f0ba61b3c7c783f909aa2a8c52a8a4105ee40145098bc50cce092c12b825e813700142d98cbb01261354367808f0a7a174c6e98847181e35ac1fc8bc50cce19a40f58439086a10fc1258257177a1b9403986330c72231400d8159092a15ec029811502fe1c1c09d89ad11e623ac48c8acf0e8241bc82b8af120c6278a049c53d197616cc2e980050166024c5d1841920461d34350820d029e345c2ce8a5512462aa438188ed11e62dcc5f48afd08760fdc04d443b8bea08043128a1303f630d204dca2b0b3e0bc46948183133e25744ec85f90b362b7c4fc8c5706ce033c7bd8cbf08de34441e081cf1b92026a106c941137e29ac53b8a47215a29c4539870311da23cc5ce8be910522bf42d18c0b1732083450e83f786e22b14585420d8f8a060c4c189410b060bc41e28adf13d60d9c76b8b1f0eca052c0de83ac812714f465d8e990a7a16cc65d80b3012600142e98edb0b3a08321facb8d07e9024e00285d31db614f410682cf204600140a78d170e0623ac5e584a3159e23cc57e8a5514820bdc4ae89d90e9a1a845cc80930b6e39e2049caa90e0623cc4758bcb094634a45208a55133e25744ec83fb01260a92106c941137e260c5358a77148e28cc8568a71030610748118a730e0623b447988eb173a2bf45678bcb181603f43528b3881fb0bdc1058b9908761d9410683fb01f20d02059ccbb0b6614f42e9800501662e8c20c90230e9a1a8438188ed17e62e744798d2915fa3bb41fb859d01f90fde4a089bf130629dc52390ad14de29cc2d18183202e3a7c5c6866b17a61ad43da809b03bd02ce2d985d31efe02cc20e86eb182102ce29e8cbb1d323dfc00285b320463e742ce853d0b6632ec38188ed16e63bb45b388eb1796128c5dc88f315fa34a45f988f711ea1e84002858313b22aa45208a9b0aba166c66b82a504de2afc43483f7089212846e882f7041602cc33784691631335e3538cd69f3b14f45238a3314e229bc7c3c2f713a13dfe2e980051db7374c3648f9c994f072c1144ba39ba61b2421580cc8b67104c2d9854b174614f42e98f8f194d16ce00285b28463071c1184e81946a0d6c50f4e75947a0d6c5134e6d8f26313c3b6843b01f23b6a6f6c14b0759344659e831707823a022d9c75310f9128e25185b299af083480b48ff956a087c6248ded11fd312610f88c4958b042481849b1807a00e42b2898688771f543b280f9087516ce2d9855e8f4300f401c8449130d1a4e6988dde8ca711f443945e394ca11f454c45d3800a34422e8ca1b12c6288a2e6ca47149a258c52245b786be0d6c1b08a13145640444fc455d8b6e3dfa1fbc5b70bda157407c8627158a11dc3d040938b6e2afc2f18b011d15001629e85d10ba600147c38095002a005c0228093055e0152093c63d18a5024e00285d10ba6312404982390b9a24042d5870311d62f2c62388e2812700142e885d3002e3e1c00a8e6c800b001429e80550126049a162c0391ad1024e29e80550da217442e682c9058a0abc4d88666800b001432985cd0a7a0fdc0498cbb0b561674152d03b15450a8e47688eb110a2f2c2fa855f0d26158a002c6530b9a14f41fb809319760a942d58583128226fc4c18a6b14e229dc523800514e61c0c15188ed11d628cc5ce88291796168c60587c50abe128c3ea856301d63b940c88c1d16622872002c53d0ca632ec53b83f70b9a024c20d86d10b561d6417180050de61be433485211cea1c0a151c70311da23ac47a8b9d179622742d18b8d18160a8c2518f7f0fa90fde29e8cbb216214f465d85cd07ee3a62416cc130abd0fde38186d10b5623ac5e5855f092a335c7d942a38ace364407d880f105905f62268453195e33d4151817d07ed39d647688f5173a227439185eb077e39d2830d07914e510a62149060a0c727e47b589e6a0b72a8c5128f6b149d274e82489d313c541560f486148e97106c368874a8483291452682411491413e3ea8c0a9a231b4468850478be641b2816c269205940ee38188eb1796299c6238a84a0630dd41a650238eb21d22581c0e10651250e3818b03128540461c586129f732a6c515869d14253e7620e80cc9a8306cc6a041458eaa05127c9c6bf16113e1e2e885d3003121062f688409c0b2e747024f538bda3172796c5791ea5303e2e88c0e9dd7127c62e8d910d4e1a9443f8879173a22645c68cc49d1b127c62f4c558c823152366c6cd1dd5366e10f83811b3534de69b89669ce31b343334c558d7e3152736c095008a0aba72ac6c9019937de3b084ca9a1f146428e8630998f09d43428660997332e402a8cc709aa1b2c58745138a2e144c6404cc79f7232e66878cb90822331a65ccb7d0a92152c2a180871971377e2a4854b0085))) (q (ReplayFast.packedGroup 6 0xd6c47588f916c2054a05dc019002a005c70b873b01762284130804318961c1c4758b61076635bc39a83b31ade16d42a1890084c3010c62583b31ade1c1c4758acf16c2054c76382ef1bde006400a80170e7623b4450878517d20114449803f107a00d404a829703d60bac2d48fd50472018c49186ad04c21f540e7831307962f8a14bc3b31ade005c00c8015127d04ce1d78d95050a09c205dce170086312c38388eb16c2054c76382ef002a005c00c88ed17d200fc4a78095156e02ec1c883bf06260c540e780bf04ba110c0994153876635bc00c8017002a226c83840bb802e006400a888f11d22adc1c88e170e7622840218c4b076635bc38388eb16c200fc04a861d0c2e21ec56388a3076a0edc0a9829700e63b1456581f7017614dc6ce487b876635bc00b801500322adc1c8887b0c3b0fe41d98d6f05de1872452c3b31ade006400b8015007e025435686a9047238240f5461d8086312c38388eb159e0ce45b088ed0e6e1a8406682390c3a221244dc3f91b010a5e172829704b9223e00b8019002a1cec4508019002e005429e8fdc8e770ecc39d8d6e90f7185c49f80208e77010c625870711d62d842d887350d42033411c8cdd03d63f5439d43b38086312c3818095002e006400a80450766238c0028e230032005c00a8e6111d62f2c0028e23125e210e29d89008e77164449145a98c8624921d9c2af04710b4e6b2862885573e6c2df8e5a824f16fc68c404391c62e5c4808017002a00644218021008608e40938c571add049e00b80150032210c0108043047214bc5cb85db12020014711892f110634a44be88e90e9e358c39386a12051010e00b80150032049c45286450085049e00b80150032011404a8127055e35ba093c2d30092005c00a8019108600840228127117e14bc5cb8901112620f401a85b5127e0ecc1558ea308f631f448989151a52227458086e109ba17ac16a887a855716d429788591232353c5b0889b11ae1cec26e8b011d3e1b8436e8ad905550ece7e288591dbd0b4e00b8019002a210c0108045024e22fc2978b971202224c41e8e551ade16d449f82d300f63f1424d889511a621644e684dd1b4a2c0470542d3972e24042da80170032005460f8045024e210c010893f0e6a005c00a80191086008445f852f172e2404449883d006a2444489891510f234a444e8b011d3e1b7426e82d307661ddc7cd888f0b51307e00b80150032210c0108045024e22fc2978b971202224c41e803508fa163445080051ade16d449f8b9b0e6a244448989151a9e21e4694889d0b363a8c169812e972f006400a80170a86387c7114843802e006400a8761183e00147118843172e24045c28c7f1a6d2e5e4718c1f10862cfc70b8dc91d8e315411c80950032005c00a803f172e404c3b08dfb156e0e5438b4843812a006400b8015007e2e5c8098dc91d8e307c62a8239040e0014711864711c622fc6e88901093e308c45d8843125d374660f8019002e00540028e2318fe14ec69bc9230b2a23ea60fc0950032005c00a803f172e404c3b08dc91d8e307c70b838916ae374432388e3117e398c4808cc90a7634da731c239040e35bc00c8017002a127c61188bb10863ff445080551c6a317c55b4dd1812a006400b8015007e2e5c60f8b3f1c2d2e5e3268b96983f35bc6e88c1f1972388c00b8019002a39862c688fa9bf7081c1ab80f51d1a32a66548184983f238c3b08e35156e005400b80190a7624048098dc91d8e01142da818d183e08e26e8c301201d2ec63238bb09b93209c4a7809506fa0d4420c8b771646403a6cdc0f9066637ea6c7c06d04ea22c26c0c019002e005458cc7c7175200ce019890091b71c0c4798afd002e006400a8f1111b6360469488ed173a2fcc449883d006a36cc2d085a3157e01fc56c88cf0cee1c8c147828b1632406246dc6ab10ce236a6c0c6ad1ee2236e11c81eb0a76005400c8017008a253c04a89010f8e31f41fc86a10c6a190c471901311b60d4c47c48db98fa1f1c15c85b50e0623d444e88f312320e8c4768b9d0e3e005400b8019112620f401a8bd91b660d7c4518d8f1e0a19dc0ec8e17024640bc1458d8111b5363e2d085a317c62ffc6c787d4846308c41334d6987123c345d3822517892db67a38e32821f2ad4255821f0c7e146c624810f0086364c5b688389aa7001451b8a8d0d723d0268bc9c7000a2772688c5b50b5a33c65218005146d2eee51d8a430d464052423c8471775315e2da8d18986b2ac42d88a90981f35e45584bd393222a125e2c967016a34da5dec5490a96010c10c8c72974741bc52048db93f216444f785490a96236a4cac99514f52d9e533847d15352d5e3208b3e96732ac47e18734961716c451b49bb83ca1f7a4c0c5b1151523de81e8072916719b4804475b8eb62f5a423c859179624ba408c1f100e51ffe24a8e3285a714bc26e85eb030e125c0d887cd15b219bc16986e28f7b116425247419866398a394c58d14ed1c963228d9a8dd706942ed44a784de215c2b1855f1ad2002c25341f784ca098c17281f68bc31c0c5ab8c228bb7176c00285e08dcb001403145e38e062ab216fc21d05be09922e9ca8d1e1e2a022e6cc331cc116de4dd8a868b67078c10b82628a3f13d4604442d834610b2050c36705ea0282251ccf10ac511c61c48d9e88d30fb43ae87288893) (q (ReplayFast.packedGroup 6 0xe3c070813891ef15e47a548e994c6299c52f8b2f14c1238e351895a91b72bb47ad45d78bae005246bc5bb209d15ae59c8aa288a715dc389857300ca18f42b58f48857b0af422941b793be06da45fc27b0775229635784010e6d228e2f988848837107420d80309143319c308860f03e2122c03942a1854207d244dcd0f18a5224e31f8612838b1b240e282ae90eb16c4534468f953a16c45444101816a031c347864502021d043228bbc8d1f21ec1df80c7016a1a3c6338874911f38544a648758cd2224c44d888f0e46240c43a8be10aa21c0c125489b8cd2224c05f88a1155a299c54d870311da2fcc44d48a18cd2224c39189031ab62f843818a9914ca226e8038e9a912729d47b48a76911f2ab453b8b6710e521ee43d80c7016a0e1419080d703c6021c2a487408f3710441da469f88220052347c06f00da0fac06e8e2b0d3d02d605a868d0d1e40e205ac0b518dd13d64fd8361148502d605a854707da0e1419081e308d7151404340b588d635146ae8da3016a1e6a235c75308d6031c1f68385111e0c8c07384f4911f0fb41c2832103c622062a58549010d13d66f88dc709ea1c0c4758b6117961ce41fc8bc91fc614e41ff8dcc90f70e14191483d87f22dd227ac9fb14862a1c1b08f9088d7191421840c781161a3406344318eba2eaa063c08b09ea150468e83850cd220f41df83d70112007c10c81e3100a0734421865b018e14f429d8cb100a209742228431194211aa421c64305d6097a415cd6d1ab911ae415870311da23ac5ce8b6117961c8c4ae89d9133e2aa454d8a4115222a1455890271eee11aa41ec38506460c8406d81e3011314fc043c087011120be488877e81170e146cf8cf511ed02260458089002920ae55789f7151e28fc5298a830b7e375c5ec471d8e3a1a0439dcab10b222634549471d8e3a190c35b8f588e3b1d7c5588643062208642c88ddf1525187632182eb09d61adc37a8c910c6113ae35b86830dea13ac32f4617872a15dc38e42318c9a15e47a7805104620992305ca750b2a2a3a304c6c30d82005228fc5bf152111ae6c585bf1ee63e6c0318d9b157d116636087591a12234428a902519aa2c32221c00514f50f3e3ab84ca87670a5417642f9803e01c428f42cd94920bdc51a426186ea39a2114c1c7045108e67b98b431f3507ae3b484590aa1071612b8666819b3124087821f156a22040d1834e812b00e401d818512ed018e39a82b90e7101163228006807f10ac00a403587c6084a019c3e319963d32010cc7308d618da00cc1a90c16309200bc757181a249c76c8042802b00541d98d6e802b00fc166804318960984491870311d62d844768b9d006208e400c8017002a224c41e8035129e02540f580630e6a065417c80cd080a1adc010881b008a00cc0b18abf11f6169c2d28ad8808b010c625870303d6071201fc04318961c0c4758b61006208e401f87370d42033201fc2611246010c625870311d62d8402286a10e6a005470b801700320fe47548ec7080e1014166839911e634a44768b9d006208e401f9013112620f401a86b71592008448f8033157e20cc22183cf15b219c439144438032005c00a816502c214f42d388fa8067006400b80150b8e170c01942cd807e404c00c8017002a228c16683f9113e0ffc70b8ea911f10b3600c8015002e010c625870311d62d8458c4261807e404c00c8017002a24ec70b8261002a006400b893b1c2e00fc8098043189607ac71f88eb16c21cdc39a83f90b56010c62582cd088516a618b831302de0a4c15941eb8d42011600a8019002e00c411c804512e900c60218c4b007e404c00a8019002e00c4474893b1c2e0d9438488eb16c20ecc6b781eb0b521cd20f5c0170032005401888e9076635bc3518fd503d516a61d98d6f0086312c00c8017002a347c2da80328887347c711434986be081c0404031802e006400a80311fb90be610088f884c3227c45140318086312c01f9013076635bc38188eb159e2d844798afd0032005c00a8893107a00d4130835f040e0a5c01886fd05de0bdc17d82f9197a385c45186af205e2adc1a4876d0f3e101c078833e869309840188043189600fc80982070e0623cc57e86fd0c4e126447140318086312c01f9013076635bc38188eb16c209841af8acf11da006400b8015112620f401a8885200a10140188842852f1fa435685030c5100c65fe908f00621e7a130c019002a005c47c803f076635bc4a780951722385c100800711450806206835282a71a1c41740bb91d62b3c103835f11e62bf431286fd067a0ce40c885f30c5208045e583a3199e03d407c87a30eca378c77140638086305c625403f8032005c00a83b31ade00fc2da85b1006500fe00c8017002a02ec01f88a307ae09840218c4b076635bc49d89230e0623ac5b083850e723c441fc8d9f036e113c3d28762807f010c62583b31ade005400c8017017624ec491870311d62d840a98ec704c22adc1b08db3159e23b45ce8385112600fc41e8035012a0bdc56383ff0d4237bc4528ba90faa22840668c0b00c62e540f542618086312c1d98d6f002a006400b80bb1276248c38188eb16c2054c7638385007e238c13088a3158e0ffc35088db17520d2445080cd105618244d442618176005400c80171276248c8178f108177010c6258019002e005470b80bb0e06) (ReplayFast.packedGroup 6 0x158c62380f513d125c600b857d201902262a08088925b319c238854a911716c4504468b8b6227ba2a5c68702021d022a4caa915622a145518a91024e299a0becab114aa29045428a1312ea27e2080c101179a04040be863d071231b46ef410182fa1a24080854b0a92021c0f48f208b97337455141018a861a2c372810102fa0014343867f0b96222c29e888118da0d5438388eb16c21f44759862d07fe2e8a445c00515422a9c5578a8318ae2992345c1010d161674755468b8d160014343898c8d17172c345859d0a7a291a345c17d0d0e19fc345868912e226bc1b0835f125a283c712888a925b05f438183ff0cd223b44758b9d16c22b3c3918e0717b22b741df892d134e235c01c803b1379269e4d3887b135524b6494887b125926be51e89b312ee24d438188ed11d62e745b089ae92e319fc38388ed11d62e745b08971147a26cc4bb8935135f3dc47038aeb209d25c6343867f0e0e23b45ce88eb159e2d8417b83ff1d0e2b1c7268add1bde00e429e8e4f0b3a25044df88d6820300140be86870cfe172c5588aad14aa409c520890b154604048508e8682030d841af89f90202284a485cab11f86305a0bec53d02fa1a1c2e5800512e105f60be86870d161a24712844f8a862ef20bec0050d0e19fc2e58c670d12242c29e8e4f02ca19a40be844f136e28b451589af143126de38188f517d623ac5b088f31a5223b45ce90af1562267c52a8a771f86381c57586dd13f20bc41b38ed31ef60f04407444f93e628941b3905a82fb3bb477c8be10e021d8c4db83f902fa0e442ce8cc282fb19a40da817d089e0b441df8f5097c31c043b1866915623f0c7aa870311e623ac6948b610dbe1cdc168839107f205f24d7c973126226bc5e7c70319ba23b447585b9173a2d8470388d6979b14f402a490b8a7a1a1c02a90b091170d544458613141d222e1b4903913e91dee3bd894090cb14f465c45cb98ce05543448881195e22fa14cc299144e0fb419081cf154e1bf43968669190a34aa263c0e318e10a661788a5105de28f448587531556243409f840d1f0a0f7417a82f3154e265c4aa872d0d1a2b2c2e58dc304f205340a88a8d010e00542d8845709f21db44328b5d111601de2c28077098d04e62ad85ad02723a920e2c29903892f2606e8da2972f0d7c47988eb01762bf45678bcb188a318c07d86fd211e30c46f7879e972b28f42e9c37b16122a9c2ad8703172a23ac5558bcb000a106471c85d2972b16d41bd8b09154e1c0c4758b61172e03ac5ca4b9796ee3efc3734b9596123edc5534b919fd20fe45e64b6d94c62c245538a9f0ab61c0c4758bcb125e2a340028ea5188d2c6635082d282730014546411580a604e41c7857919be06642a0853b0229124e07084928ad315a44884b0996321d745848aa91687164429e8a8c80f701e403d86b0967316745394b0996122c6671a8b871c9d0a7617781db05392c5e209844e96131d747274aed803e12ac5b647eb8706042c3f5846a957b0fac22540a3834e028a118c64d072600443b082eb0462024445b46378ae618da55bcabd0c0d2ace61c843d1ab907de35281f69407344451a49cf8af211224ddc38d156524de255863085930b2411749238a8614ec5be874090131aac58047df8eb61d023d9c8271341151e49b89fa890f175440444658d9e1b4400a403588ca14ec343860f0fbe426c7fc80350f65119632585470d0e1f7c307848708ca248a2a3c64b0a8e26ec04349258a76151c4928d57010d249650180350a76192c00f89250d0e121c61b89cf09ed280e325853b2135278624f8d39188d1bfe1ff86fe91cf0d341a58b17003608aa363cd7d002914e629c8a788d8b1634537414f945e053c523410d802a176c3638b08820b295c1788a2c8083043402040b78eae22a2019c3e31d760eec05b81770065040e4fe836713c2373c1aa88e7020628240828a01134210643628e6b140d1b1620c855b0b22284c3628cfe820b373c206835513fa0d9c4f08e69140e040c5048d0501d614a2081c9fd06ce27846e78355000a2684500840d020604141a64103800a373c4fe89a1140210345018005134228041ee8a130a7a040a501cdc30a9241124e0c703180e21aa473c3551b9e27f41b389e11406001450a89c1134228047348a070b6a283c66e8a0d15be34141a58105044a239a501c9fd138239a45048a0713fa270455b88990b22284c57689a114020f745014aed8ea633fc56f893b0e8d280e50485ad141e0a540d5886b14052ade43c89cd9c723c3a14ac44b139a0a541da49cd85da0aec1da49c18832103450a800714011b167a086c50dd60d324d4c38b184924ce49389331ae600524beca1f1bfe16d40028a2c92eb03d41ae89c11935253e00f900a927f192c64348b18d4222c206cc0d9010d1c561b1812b025206b438a493b8a3a176a15fc44f08aa0afc176492392462cd2492c63d2136248e3438ca50e591af6672873488db007c2368c088d770dfc6ec46a5803e31ca31bc3930e35146e28d863718e63f245e7431b8d761af400a41738c7a32ac5a4402d989a23b45f480cf0cde21cc0678367005a17fc050831b02e611fa27dc6a509f61b7223ac76908ea2b6237fc2f70dfe3712480c35b1a0d23ee33085170cc9137e36584de89df198433384ef09b111ae2a3846a91f30de45bb41398af2)))) (q (q (ReplayFast.packedGroup 6 0x28225cac53d04192d0e1ac8d008c9708345ce864b207e2d0a398c0790295192e5ca8731041a164462b80070c9618dc29e854098af1c7c398820d152a2a5c474853b18ae16da5cac20d0b222e545f6c53d15112e5610683c517d22e743da86690c7a18440e78d6706aa2ed42a98b94841b16746198055173a0e643da866917da40fc53986b70ec21904106866097db2e743da866900aa0e645378b950c7a35c2569c0110c9a0e4c175857915a5271e2ce89bf0b2214f44e341bf8bf606fa096c6070c0611ec7898f57025a0a2c6274b4d8f823dd47344af799be28541b28aae93bb290c1af8a14922f18ec37247b782b62bda104c59301de082219fcbc1040e0cf419f82f7162107660ec85930b3e3a3c54944bb87da31c20eccaaf0e0623b45f9860109ca076217dc0ed067907665578aab0e0623b45f9860311e634a44ee896103b2076c3db828883b32aac557870311da2fcc30186010e7628b425d81d908e629a20ecc1cf07da3c7c521854f0e0623ac56788f31a5227744b089a3122e0d541c28387142a27ec0ec81d30f260bec0768849067a120411a852f11b9245e0e783ed1e3e290c2a789dd12c2268c19480bf01c2245c4fd879310921204297828903a603b45f6491787da073c0ec8a15070a131c19444bb955e1c0c4768bf3122e1802163c40f058e134425d48dd8e062d3437142b38be20bf446e416b83b60d941598c9105163d5c02640e9844e03a41a6412d82d605bc0964d2b87f235a268dc5b1151902ce08080b311013446497853d15252b5e15486750cee2b5a67fc8651015337e67f8b7d19bd33fe5be8ef899c326844054cdf8a7a303a311c0550e8102e61bb8b4b0171067e0cf801a89b31984332851709b1108631186e0883f0ed4210841f002903ce07980ef158518ce23586310c6612b47f04cd585ae19cc63a4905914e2bcc5b089050f8e16846024ccf920a241c694889d18ea0b5c66248ad8b5a13744564ccb8c5e290265acfc315452bb631e8aec972b18f43074b5d8a8630ca574c6b70cc112de1e58ae91e2508ee25b823a8ba722a473444b796122a9c25b8a8d000a2aac2e98b9116d912de1958b9516122a9c5318b5d12223e9c54f821f1fd212dc1fc8f7315550a2636e86e305120ab46f94cb181aa002484f4cab91c632d45e345c38d52170c68346d381ea12547dd89bc807f18e41a986d3007d32962448614992319bc3014c8b934232e440540b992ce35fc05c8d331e71214e42989e306ba285a643c1fb1a5901a6034880a8c4733944ad45c1974a3bbc7a0851d0dd510ce2e08432856f189c15b862298ff1d8471e82370c9a0452639c5731aa1175e19888848bab17542eb4c6f87f23f047cd4c5583c6210a629c5c91fed22a620a841700291afe3ac86bf1151312e62788b303ba181a622c7e90d5a346a291c52306950c461ad82ef17f90836188820d04ad30e632182eb186f142c37a4c258ec205ca60fc6410621305e5d981fb062130363ab81fe97a3273c08a444786ee273c2bc8e3d1e56014c2238cde96970ddc112834b1646068e0d1811290172d2c4058a470b2214f4525480b8a9e202a2e3c5c717a12f8e0e78bb0846f15e411b4be18eaa3d3a5dec59114a92ebe43c855e96972df452a4abd948a24bc524461f8dfa187c19e49e196c236ca4dbc63d1e6e322a4d9c52f18ee1b8c27e82ad0fa926be33781d91d3526ae2678c08934f0bac3ac8419183a269c5d781991a7d269e20c837908990fce1f9899183d202224c6ce911f61261617a80c9062d11d630d86030c02075423a492d8ae6176a017c2c9005e08ba473c225011123962f689e0915f14bc55442099cfe08222e6c54f0b991d2637e908e89f717b427d4713800a23922c0c32b0b01071636481c482c31adc5a340db8d92197a043c0db010d05460a8808682af055c04340d781ae021a0aec15d010d02e605c8086817b02f404340a7814e021a00ec01d02c1006e00d81608227006c08943a194260e84533470f93f2284c5f68a668a97319c47d42a5854a14ec2a5470d9c1e23ca35ec38515790a963438549155a0404152865b952216b454242d385a62a4a2b5cc350ad5152634381010e8204d432586370cfe1a1c080813507263db42a485910a832a345498a8b14ba315c53d4479872638021deca21000e292a169ca8d151611e452e41358a9619fc09a81010d0e19a41698aa915622a8c5488fc3077a299a169c2d3181d0ef62d886bd18ed0b4e43b82d30b222972169c5911516315c0c6c53b14f504d63438101026a1d02021c757181a1d143a486cf083a010a09ac53b026a0b4c2bc85410a7e021c1de83cf0e1a1c4c0c687450e8e22bc08990a90a2a108c67043bd8da21b3c7b383cf0e1a1c4c473874885a704d412ac75716950636046842b0e8e1d3438788e6826b1d5c496810118ce1a1c33f86690a76014c0c687490e8e16ac35086cf0cb624ec37581a103360b4c09a8f1513220ef412a8a1b13d2291451883c51c0a1c8a12ac2550b222a2a12ac49f15c6095209ac0df0af204d2169caa31482284c5428a67093e081c169418d8a7624b4080868707f203fc2098c0d083a005436787450b5614543338269031a28ac5518a4114262a144fc8dfb14cd06365e9898d10fe20a44d3898512da293c4f38a01031a28ba4d3ca1b12da29124c6cd4720ce) (q (ReplayFast.packedGroup 6 0x1634535467984f609d40ab814d099e01ca325ca8d0eb62a3a286c8b70a1a1be228fc51f150918365638a030e69182e132826704323142158c099004a00dc56d409981320ac22d7c3dd0b5d026604c89c30ef226fc2c68f00813b05440394099813a026225dc0ab171d02762d685b51a2d026604c809d097517d640281e3011112ee66085ea88bf0fb478f43f5819e30ba1d6cc791e1a071c11580910586107a1d5c67f15d10dbe5e484ba858f0fb439642b185622752109c3ed04250ac65be89c713b10a1e34d82d883c32a446d08a84839b17b470941bf81562f7a0dec2c7037a134426a8caf0f6e00520decf2f0e25063e308816983ca02220a5c49f1796317a086cad1193d02ae017820d020e2abc0868be9078a0bc457b83150156285474486ef0052051c4e38b9d1a861ed2086c5a304661cc405541078b462e743da84e9015600a44e382f1000e08cc32540d596c22baa055cbe905e20f1418c8027028e271c5ce87b509d205c408385f90cf216745f482f1078a0c644148b9d0f6a0a1c1d680ab1dd2063c0b88d67021a0d9c06a87ab0f8a2b4a086cbe905e20f1418c8829173a1ed414383ad01563ba40b88d67041a00bc5578a7507fe043406a87ad1042227c1b7410d973a041c01782f110523ba41068aaf07fe28fc5f483c51ace0d541b181691421041e5f482f1078a0c645ce81710f6a13a40138d67005e271c442810706ce03044cd8a991eae429a083c2f1110a2e743da8be9078a0c640b884e9021a009c6b38147041a00bc4e388290602052c54c898f153a19e41b2901f050e3ba40818dab075a2a5405585f50be61dc43ba87c90f621fe4083859501a9052e5ce83c502e21ed42748027138e20a41788f0519c61ddc3cb87c90f621fe4658860d0b2a052a086cbe905e20f1418c80271ace051c01789c710522e7455389970f6a0d9c2748171037a2a5c36787770f2e313c3d887f91962032408641bd828e0f145f48d67005e2a9c1ad8a3d05e2083438f839906023fcc1aa88291c9e05a604481e5039a3a5a0a3c02f138e20a45f48b9d078a0bc43da881b09d206f42a781690b0616640a38d670632009c3bb87970f621fe465883671b7d051e0b48829173a0f14017820d10361ed427489c70b3200a43cb87f90562051c3ec87770f6206f42a78be905e20c041cc8885037e08cc44f8ffb13462bdc74e83150e0a117c6908cb111e624644a58a6882d3083418087e303c221dc5ce87b50cd6206c414816883c300bc78181bd973a271c01781bd12b2083453a83f50fe21f142d38aaf0c160f143da882917d20bc444f8731063203240a58885020e0eaa0dec60b173a08343da866b103620a443b81e114f2227c0b4c73102d240d415881bd1c521fd2398c029173a1f5a0f0c87700522e743da866b078a13a440d89c710522fa417885a707ea1e5c3e287f10fb20ac40a5831506ca078400481bd1da1052e5ce85a70f6a20a417880c9110a052c0c7873090ef2e741e2820d0f6a13a440d89c710522fa417883011ace0c641aa836506ce009c0b881030eee1e5c3c987c90f621fe465880c9110a1cc41fc810713463f6c6cb8f951549041e2008403020e37b2398c96d16621cc4083460b973a0f14017820d0f6a13a440d89c710522fa417885830b2a16643058a7912821ddc3cb87b10ff2227c43b8d6706320d9c6584877973a16643ebc7b509d2271c178864a85630f1417883ab206a0ac45f7464b8c962212375c5ed14f917de4cd8959158512de3248f58891314544a98614841b08340028b9d078a26642c885a3129212240178dbf0e3e1d042a787b509d2271c4148be905e222142fb8b1f062a2bec25b864b08de1e5c3c9867914ba1fe43d787050a5e2b4465845f7800a1c7c180836506b60d9c0818a3713de23fc4998c2714ba2a2c5e985ab1f4d12262c8871f000a2e743a0854f005e36fc10687b509d2271c4a485a309120d941b38759151a19cc56c87930e061e2442488f30096246452e852f1bf912265ce80050b46252438f83c50e8208344cc854f0f6a13a433489c710522fa41788b1f062a0a443cb8793189e1fe43d787c519623b5c57d848b091240b426c420d800a08343ac8005041a2e743da86b90cd220a43a383f91d6e25b2134c66304d2334c1d4420d973a1ed43358876821b3d5c442402f8bee00bc5ce87b5172a20a41068669021a267443b46cf9e0a19cc54b464b85221f5c0df410d8eaa2d7c35c874707f2069c4b682690cc6145429d810c805f2e5401745f78c96337a017c5910bee28dc325802f1af21c7c3a085730af229745e989ef0eae1e3c5048dfb1516028e31e8ca10086343c05145f78c961c7c607802f08321d5c38f87410ae6010c12ac747174a1b3c375402f805e192c12a8cde839b09a40e58d2f075100be5f483c505e2192c23c8cdf1aaa0d5418a8b1f039e2d3c3ab8b49000a271c4148b9d0e3e1ed414884e90e8217dc3bb87c9011200bc0e6826907520eb40c780ab15a716440a5464b8c962b4c5f1864b15a608341e28be905e20c6401385f9173a1ed427485a30b221b644e388290cf23ba41ff853d17db3b5451b4ad38b2208345f68b9d0f6a13a42d185910c9608344e38f05172a25243cb87770ec21fe43d88c57039e076c5698a0898af153c4148be9078a0bc46b3831919620d641b18a371e9e) (ReplayFast.packedGroup 6 0x4ce72e8e87146904a639a8d1f16162b1c52540358eb2121c01a40ad813200bc41482f7158e2f641ff8e4d1eca2ff428384b300fe02b43fc8132812b1d64002838707ae2e7c209809502ea06cc00e801b01ae0c8a066c2bb076502561eb8b16807b0fb448e8c708073007c604403787520ebc0b38ee4806b0b9c00a402f805e266c01a870311d62f2c6f38162806b02544b7815f132600dc4c7863f006900de4c1802f13361c0c4798919006e25fa01ac09512de057c4c9803511d62b3c5e58039136200ee1bc80cc806b00bc4cd803512d602544b78c4d0e0e25cc1aa8612806b00d44c188f31232057c4c9809512de23ac5e589b112fe00dc4c78acf0722033401c4037806e00f44384039807208544d1803b12ee26f44bd809512de04a446c8712825302544b78215134600bc4cd803b007226f41ad897b11b225ca04ac02f13361e8410a89a3005e266c04a835f06d20d944bb896b12e6150c1308cef13150256017899b0e0a08cc4c188f517d604a44bb809512e6094c4b58f8312f6085400389a284a700dc01c8ec2812b04a44bb8037007623cc1d18243039e260c22f8094825300dc01d88f30746090c47a8beb11d62b3c10a89a3007226f40c28973039e25ec1eb803700720c9c77a8128842b260c0028252806b1ec4017c035130e08544d1802f007200f42da845a842b00bc01a8987007200f4002898b0b5a116a017c035130e057c4c98039007a265c3ad899f042a268c0028145131616b42b0887f07121afc4b9802f12f5085601a8987132e00e401e85b50ace21fc3ad899f02be264c5ab8973005e202c4328214812b16744cf403582be264c04a8b8912de00d42b989830a86094e2c6898a806b02544bf8035131e094c4b58bf712e60d8c70687e717e6099c4bb837d1786260c067831e84cf00d4129896b06c638343f28acf007600e40c2425382be264c04a8035131e00ec01b80390fd615dc664897712e60bbc133896f06ae094a133c6452055094e0ed8bb2812b1d744cf859d0a76260a01ac25306fa094c1aa815f132618f401d8037006a267c3ad8925132e25bc5768095170a2c4c0e78e2d074a090a04ac7ab006b0854129838902be264c31e8035133e094c1aa8973012a20540178cfe84a71eb40af89930c7a1cf42c6898282bf15a44c3815f04ce186401d803d07d217b44c78549066a18a4350845313461a8c4cb864717621bcc38b82531242106a229c7470e8a276c2ea441b970a183c3088ff912be198a1f4c15f04ce15a44c38e7f116a22f45f98783066a0fa420d896f0df238341b1861712d5106e1f48e7f066a263c45e881d11760e9c0af8453083625fa229c3550702025220dc569130e057c1338037007a106a1f4ce7f066a263c45d83a70ad2261c0af8267006e00f44b983e9071a25fc20dcbc310e2260a1f4c15f12e639fc19a898f116a2fcc45e82670ad2261c30c896f07d225dc1bb841b1786073c4c18b1b12fd0fa61338569130e057c664896b103a1e0c01d803700720d7419e824305ee073c2294335917a20743c18569130e057c1338619007600dc01c833512e624fc4b783e90486073c20d8977067a0bdc229c8ef1015106e664837717862b821f4c2670ad2261c0af8cc912d624fc4b7835506ba1c5c38c845312ed0cd645e881d11762fac0af8267066a260c1f48977012a0d541ab8db712dd0fa60af82670ad2261c01b80391af6173c4b5896f019e421a19ac81d02be099c2b4898717860d541be809482bf057c4cd425f8d72097a0afc15f13461c0c2b4898704ce00ec01c803d11e623ac57e8acf0c4e18a437e86a112661d1c4bb83f90681097e493841b0e8d09161eb887d0daa17520afc15f0e62265a0afc24512ee186401d803d02be0d6c1af897312de04c41f4415f84be057c4b7425f807a00ec582898f048a25dc30c8039066a06140988972848b15a44c38245021611ac2e9896f02be097c1aa834d07f200ec01e870311e623ac48c8afd16c238b46118ba9132e263c83f898a8ba70dfc213425f848a15a44c3815f06aa174a122c96b04be25bc1b4815f84ce00ec01b803d0e1223cc1d1891915fa09140af8c230c520b444cb898f0d4219fc37b897f0a42130212fc96b0bc225cc1b3803b006e00f45828c4d131e23cc48c8afd02be265c324825f12fd17863818619007600f44798afd02be265c09887b684cf099c3da88f315fa057c3ba42678ef2266c01d803d04ce0fa62f0898e84cf265c1f4826712fd0fa63bc89970ebe267c48b821484cf1de44cd8037007a1c0c479891904bf1b6c25f413183de0e14175864918da099c12f87c51c560fa47e6805102621e923e2c64903de0fac5724129817e04a44b547b79846263a3bac9a3000a262c3a987748f6b1de43d8c7031335057e01d803d02bd1de63bc8569130e00ec01e8761132e1a8c3148afd12261cd42d887ad8a86262a3d5c75d133d1de63ab89a28e2702544b945698e26262c2b487758b22267a2b4c77513361de43ad89970e26262c2ad8039007a1d3c4d18dc70ad2238a3bcc03b007200f4729898f0bda3c92389c71313361dd64bf80390e0623ac5e58d0c8e6300ec01e86a31b3218a2389c61917991be637c86190ca11be64c785ed0c9a25fc4b78e0d06c6076c58d87611cbd1bbe04c8bcb0ac603e45b08bd50e72018c1998e4a8d9f))) (q (q (ReplayFast.packedGroup 6 0x2b345cd8b810d56244448789151ab621e45ce889d0ac63c141cd85a30bd61afc0c387ac81ab052c53680d5101e0f5c0448f7d077611c40cf40d594ba14bc0098cdf01462a245be8a91165e2a2c335814b14da28244a4880b0a7629ec6e38acd08f21aa40fb838113de1e8435f86db112a03542154381888e04520fbccd51b4e2b520c6c6a908b5052e2e6821319be173400983bd0e0222aa009cb7d0e82004c4f785750c9a2a344e78a8b14ba028c544814b19be05040c6414b802627bc3ab8f2c8227012c065c78b08a5004e0898a5d03ee2a2c009838d1aee2f0c5468a7b0e22337c065814b0d4233443f78a910e8a16ac0518a890bda252420c8413146e1dc4405414b951a028c7a98a888027028c54481f7151617b40898a5d00260e047a78bc3151a29ec3888cdf0832334462e80cb81462a24334866b0e4e2a42009c0a314422a2452e81f7151617b41198949146e209c546852f0a7629ec0a588a711a6201c3dd88592156196469384730026030406582e7011206e4243401386b20bbc0098317035e17fc14441f79712044e08b81f714420e34028855302261914559411383ee288408989bb0111044e3b081f71442045c2a9853b0a8214fc04382170225154e0c681f71442154c51b87570463156c0518a8919be371c11885408aa7045c0fb8a2100a20e3432289b5011107de3b080a3022e0c042a98a8b0e4a28dc322853b14f62a2454683930eae1d7452e8cdf1b8e2a44028866b03ee2b340fd86a11bba1efa2a9c53b14f61d8454685530e23028c544814114b9154e3ab8cde88f338bc6728e068147028c3ae874101461d843ab84790c7a14ec2a04479814611e4388855318da02222a9c0a30ec21d5c23c85730a821a9405187610eae11e42b985410a36154c737447981461d5c66f84790e360e2421c8441077a04d66e18088817b2d5404440a38f1e282405e8a5d01462a2c3be8135002e29ec24f8255146e081c4568d030cbe14542ed48ad8b562c6212ac017083209523bec0430179028e05180bc899727bc0b9c0ff0e8102f62658a8d0c8e1c5c1ca89ef167e28845f6817315161e3c504870114ba02f46fd8b8514f5132e38086d902e6150429d80bd817a132c54540bd94ba2a3c3c7877d115a0e24032846b071201944f78619141229ec3778a371d623d2459080bc8efb337c1ca877d0e2e29ec3238dc71a322a32456ca8f0f1e3384455874089972a3c0b9c78f19be18f45d584cb19b20d541ca89ef146e28840b98b8514f6371c4ca851b03f61efc0c28495102e38cc4888c1a82e7248c0b948ab9f3e2a3a43bc091011a176a438c5150a320712432c3931ed9212e2d689ee902b1d7471a48139df620465928452901f09ec044456d8ada364a3fac0e10fe3349404446678d96199a09cc13915011d2e07a8ca90c5d1bee3f08ec48717176c3a580148043022429d822500410c96070838b03de0c92352c6a50111155e42580510f1e155c5bf86fa8d4b0864352455783de2dbc1c68d1d0aae0c923bbcdef0eed1fae32483730c251f964088f208303022c1c2848b18b5037e06f818081ef10ac07b84868dbf1a8c47988eb1a522d8434d86de83af075c1e589468fc7078c2c347c5869e0d340fd87c48fb341245954451950611442d68005151d05ee6e78a1102f628fa379c1e91de902ee37e88eb159e0d7c05d86f31bde114a118ca8b0bda297463f849f13de364440988830d422bf41188c6314111f5e27784528fab37e453846eb8dd629fa3e2c3f918851ede24382e68f6b10ac17347b18bee284a377c49f040e03d41ae8c5f1e4a221c37e89a48bef2a1453389f91bf628aa017c02f0ddd026604c85f6825b0264017812c84130264104433f805e026419f47ad8132382a0b5c099005e05aa079c02f013203ca144c09905111eae04c8c4a8f4b026401789048f47026456b47a1805e0264667479f805e0264456479b805e02644d94799805e02645e74475813200bc23a4797805e02645df4795813200bc4c64793805e02645cb41eb805e07aa016c02f013200b238ac0990e291e0e04c88b28ef300bc04c88d6817700bc04c80ba8eef02640178798894f00bc04c84a688ff00bc04c847e8b5302642d442a381320a8a0efc09903bd03f6017809901f91dd601780991cd91dc604c802f1dd50b1604c82c48edb02646f94769813239f23a1c0990e85013604c804c8ecb02640178c048e9302647c5473d813200bc61f4731813200bc7214719805e3d5a389c02f01323a0a293c099005e149a37cc02f013237920e9c02f0132074a185c02f06151bce01787488db7026460546d581321e8a072c02f0132039235fc02f01323312331c0991d15186e017861a8c4f02640178cf28c2f00bc04c88aa8bc300bc04c8ee08b9f02640178e448ad300bc04c8bfe892f00bc24b4561805e203a259c02f013212ca006c02f0019152601787708a0f00bc3b444ef805e1db2243c02f0ec9116e0178099157d114e01780990f3d10ae04c802f0fa909be017809904dd106e01780990f2901fe017809900fd0fa604c8776876702643cb405f8132017a1d2c0990f250cd604c8ad885cf026462742bb805e0264588426787ae1e6a0d1c34f03460d2a129c1a11275044e5918f0d0856044a10ad05114a507668218aa482eb199c28a84ee82bf2a9454e85ed03b1) (ReplayFast.packedGroup 6 0x1a84669901c828b2e4c09fc107016e1d5409f8f9316e2051416784370a1d04fe5d68017016e1d5455187171bee0e543d88a40820f299c00b8a85000a196c05b864d0c8e19045098a9b154617b444688e51a76081c3508f41148102de00b8757027e041c54d819d0bda299c002865b150a223469e86a119a202dc20c880b20e629020cecaa302e604fc08389f914ce0014009819d11061d5c00b8a8503fe332a0cecb931426012454d88af074624642608495055e07ec0cf8a1314563a541b1824282e700143a0413f800a05ca083ca6713f221945098aa9000a004c0838aa3108e005c5424107800a004c39488651426299c45781070c7a0014009813f150a146c737846f01fe27e47518859179618bc1e78a40827f18f43ab8b84820f18f45d640b38b56010c6e3853d0b56010c6e380551972202c0598b570f6502ce2d5804319be371c65c80b312fa01540348725140616ac0218dc700aa191466f8cb91016041c4878ac70d421a4a059c1390b56010c6e38cb91016337c1c480b31d9a19ac1d383bf07d633d439184d111fa188449e858b011e067409f829f1b2a280a1d3c00519be3b341c490210642197405f81cf20f611f45bd8e9a81a3032406887b6871b2c84826437f8b6a16b466f800500250b4e17586430a1a18c2163c32f184503de38188f31286391c272848101ee2112144cb7d024e0a243438acb0d1a00f4071848f0ab10a26163812684a70e1c58141bd86fe346a096c409170e1a1c565868d1b3e038c04584391d76344c7a6412796fa3f540de81270a7a04b45538a6515422a3c35185b10e6a244c6948bf9081104b67ea81bd024e0f7438188f31a5223ac5e5853d19761024762866905a604b45318a9f1ffa058a093c1bd024e2e1c65d8b7d1faa14f41448253160e347c51042539faa2df45c38cbb024e06f429e82890e0623b44758bf317d22d84129895513ea2a7c5288a8d175220341b385930b1e0bc42e78c5902d22a5a129c169170e32ec5be81bd1faa049c29e828904a60e344d080510c9e04b4334839f87761cb21c6c3a7149d0a26028871f12b22a9c5328aa1151e16c429786a30e6a164c2c789131a5231dc58086e10cd20ecc168872d11860fbc220867d0bf2193c8018ffa84a729745458a8f144227bc525852f0d4631341b3889f1a0e23cc4758b6b0b7616e46948b61080210ac58086e10ff60a1a096cfd5170e06f45be870311e634a41c6864f024e014465d8289025a0eec129816518e1094e1d6812d04a60e641cf43bb87de11142209002875b29841d3c6a31a3d0e7e38188eb16c2347c351852f0b622ea482188dd13820fe41bc8df4871b286c5838c768513160c3458cdd13e5094e2c1870311da2fcc44788f31a520d9c2e1812d0466094c35186df19ba1b742e2868f10ea14ac21590ab05cd094e1b385c30e0623ac5b088f31a5229842978c770b622ea446e86ab1382163c3b681ad05120a2c4a38796825b0d9c38188ed17e6223c47a8beb17d2094c5308a95141a14bc0ed804911ba028409642538b0633743478ccd111506f60938051071a2df465d8b871faa1b94129815f0cd21cb40de83ef088a11048018ea0824f32ec5be8fd50a760e7c0938aaf14d22a94543870311d62f2c688439f96da2a020a0ca1b144a287c4be8fa6824f14ec08b8b7d02820e7c351812714ca297c68f82530dca2972093c3a716fa33745418a99024e094c3728a8e874f32ec5be8dc71d9a1b94129439f82d22a520a0cb7d02822a845308ebf14fe1c0c4e088eb02da2d847e28cdb0d563e3424b414196fa0504532865d19b90e6e0c8879682832df40a08163150505a65be8fd504a63b1432a87e1091605a470c438d99762df45578a6915262a9438188eb179624bc0b1437f8d462602094c70316ca04a212fc3ed016a1cb2129c6870c1e122c37d400d8dfa0bcc17a8605001a213206ac36501a909161bf8cf9069d039654285b70b22110a06ac1db1715028e0098703151d004e035801315221d3c5c340138e3e1d0403580430eae035454680131412028c5448e3513de067c5108363073e202c05b86c9151609540728a36833f010c3ab8bad201a067c3288ca1083a21c44964231958a28da0cfc3890eae2e7c43e824504a602da06ac0d514421d6c548806b0eaa1b640cf89ef046229ec6a988d10d72202c3a3820d07f240ca118c01700d5067e03580ff0fbd03563ad806b099601ac52e8b571516004c50480d514f617043778a3681ab01ac5ab8a8b0eaa097a035c01300d6202c06a89a08297168c3da40d599be028c544870101aa192c5488a8d16ae2a2c0098a090bda01ac405814b14da25246398a5d14f6371c24f89890f4a246c63585a30b9e2f92035c0d5151a052c536801300d628845ab8c7307ae29ec1188a37081a0eb2035c14b14da03545468a5d002628243b08e3513de01240518a890e02192c548894903b60d8c0cf8d5b0ede15c4121824700d607ec3d18ccd183e2a2a0cfccdf029629b406a8a8d0ec238d44f7801314120d8c0518a8903b6297402487010c962a444a4890312223c142d185a1066a1ff446482db0fce1fb45f98beb074e14ec53d8dc70f8e31f476f80631dba189c35840d599be004c06a83bd029629b452e808919be052c5368b7d152214bc06a8a2101462a2433580131412252429d8dc114f6)) (q (ReplayFast.packedGroup 6 0x36ac54585ed18d62e7419582330602252408b8f2906d60efc41185a30e4619dc1f4419786aa077c3f58a89134e2a4c1828a4b07ae103482f8ac9032e06da182c013151e252438188ed11e623ac5ce8afd16c2168c56a8aeb1b562a2c118c5ed188a1e520e6c1df06aa004c5478361146e2364430840d1b2e2a240e781cd1515077e1aa8013151e28841b2835b06ce28244f78c331442004c51b8a8f03be004c5478a5d146e1c0c47688eb01562d845258f8114f608c454683051526371c3e3880d1b1a018c1cd4305881a1d645bb8adf19f908c67c086190db21504732808883bf2a2c03381bf1495074e11889ee81872cbc54985ed00262a3c1df894903a628843818e1311da23cc47581cf173a34a457e8e47159e13ec06189ef18663c7c51b836103be292c36d82f708560ff434841df93de004c5478f1f146e0d842c38b9f064e28246dc8bc103061a8419f8af91329030e0e783bf0186094c53641d38bda004c5478c8500262a3c2f683090e0a0c1447640c380262a3c38188ed14ba19ac0098a8f17e62e745b981cf12921694391847d0d322b041df828f20a602fc18785f10bde28840ef81d301860ca2069c55120a6034a1bbc53d02c61c1c4758bcb0abe159407a884a86c70e1430943578cca19847c4851711950c0e580833485af1ae46a540e38cd2319c09180e31e4d0b2665d82c885ab164452042c99482001416442cf8b3a14ec51942cb859e28cc2ce82ca859f0b2c2c8853d00250b2e5be8a408593164451b42c3955a290421d89f8804b0094014824685631b442ea42ab80fe200a12ac3910a2108be78282e6817302e4009422d845a08bc16482cb16a908de48e8b46828b153445c41218ade175205cc0b900a904060908054817332e408089b6816f0f242e7406b82ae0eda008c2b100d602dc00881450172322a0a2c72500a902e6008837700d6015405b814515621c942a18881150a02e4112834b16460fe40848be7092a357a008c14500d629dc5b38a67016e2a6c5588a41002208dc50982550aee2a1415880551972202c1618b5705562aa2161c06b056232e44058237016e268212ac06b002215f42a182b0846f01ac3a082370243191422740118022048412a844914250956035825519720ac6035874084ab095411980b70ed6202a12ac121148228ac12a8a9100d632e440580b716ae2aa4558814514ee2d9c5338a9b0a862a14155cb9b150a2aa455888af1de21dfc23c8911122a356c6a78879113a26bc2cd84c30aba1374158425580d607862c18740824304840f08a12846f01ac311412180d629dc05b814515362a8c2f68011156229045b38233040e0484515830306ae1bfa090c145071e048438d87610ca10046520801113f1080e3558203084907fe30d845a802300440f0c39300d61f2c311401194ce0514008806b14ee2d9c05b8ab11426012445784c310b22d843a08cb90a86202c3bf8a84802301ac53b8145153600446a88a1309c228aa035ca670a7601ac52081e1154607fc4fc8a85046e1bbc509406b80d6095454285731fa109560a28a9b03c22a8c2f680b700d607fc4fc8ab112ba156c2da8a67111a2624413837d1426012457187bb10b231a45d789110f8e0fe41a680eb0ace220c57e8c2303f61c547868a2a83c308dc0f08a12846f209c03541e180d619040f08df7148108ae594842b0a6107860358641167e28ac0a28a9b03b60bbc0ff89f906ba01ac3208761170a299c542804901ea305a0bec6450c6d01ae29d822b00d6284c32286a480d714f411580b715622a1411b8aa90d521aac35081ff13f2051454d895d00d605f45208a67115e090c0f0849519020222121c88310f234a444c879f0cde31020beca85016e01ac11981ff13f23bc4558832b01ea05f411c80bd87f202f211bcaa903fe27e405b8ab112ba299c457853d00d6256c2108b9b122a0b5c16a889d0f3d08ae05b822b154507fe0ff89cf154615d432680b7045714ec79d41ff83fe0e0c05b8ab104560e0403488e7191d08ae0ff85791fa238f41c18145153602dc5588aa3196a08ac79a853d01c23ca461a89671b060d143e2422b954615e47e88aa90706051454d80b71562323c7c181fb150a32ac29e8a9083ff284c0a28a9b016e2ac452081ff1546081c71a876115522f1c57e89130a7a15aa0ffc8f70c82045405b8ab1148214f429d851f150a02245548a671426045c4d088af14aa2e6c5c089111226245443c8d29113a1574717819f89ba067624b85ea828b051405b819d1546067c79d8ed5104e1d8459f8a4114261c5c1ca85f6833b08ac50981ff148218f405b819d00d605145428243167e309411b8a2b0a36214c4fc81fb0e95090e0a28a8514ce08ac50981ff148218f405b819d00d62ac43a088f713f218bc07a88830556246435087ff0e7d08ae0ff8a410c7a02dc0ce806b15620514542874111ee155c4fc8a2b0c5e0d6407a8887055620743508c87030907fe0ce837d0c7a1c6c0ff85790e8107fe31e871b028a00842be419d8a7a06720cfc145016e191c31e9040833b015431e819d1456253c440419d80aa02dc65c880b0c7a2ac42278006828b14ec2a18740827f0b0c65340438eae09540214107838e08aa05bc017150a001432d80b70eaa041c09f88651e622a6c0a28aa31aea22342f6871717c2221c69d8397103a) (ReplayFast.packedGroup 6 0x2b3c5e58ec5151200f44f7808308d600cc5258e0705ee2bac7268f71110a03b40ff403387da370c13d840f04d200cc11484de810729ec4ca812e80b328dc25a8a931f9e2a341f68013151e2a2c351808314120d7c10380591e0d0236054850681073f3c54684b515262a2c3518013151e020c54488d90251020e1c28fcf151a12d45498a8b0d46004c54785ed025204b44308a6d039e3f5c52e40358eb200d479e85d4806b1d64767803480630dc40418a93206e22a41fc8deb0db2028c4758b610e6e1ce40de84ad1abd007e235827b11f5000600f8cbb00262a3c54881970e0e004c547801f00020744545808d151217b40188e4914960bdc20c8a36811b2a4400f80010826292c20c8a3711d62b3c476819700262a3c00f800107f20744545820d05ee2884802833b03d2282429d8805132900c600f84130001007e549800107f20e54051400180262a3c0008a8903a22a2c00f8a91032e1c144768b9d006202343a686b9151a19ac0618722811b004c547800115120744545801f1522065c38288eb16c223b45ce894915263a4440681631b821f1c5c087651495007e65d8dc1014632ec0e888eb16c2007c7ea8a8c803f2a4c6758a8a800300c40e88a8b011a007c5258123144207a429d8a7b0002038c8118a8c80031a1c00040e380262a3c548819701c61c1c30a88f308de24646938a5c8247004c5478cbb20462a445468197028d007e04681d1003e004c5478b5504f6370c67d86d108ca0efc0bc8e5118ce0cfc24583830c2a28840e781e5020e251c1a98a36811b074400f8013151e2a4c0918a4b16aa370c67d86a1077e05e400d8c67067e02347c4807107062fc451081cf03ca041c4a38a09146e0d943e18deb14f500060f4800109163862091ca9302462a440e881688247004c5478197171e065c0098a8f03a22a2c4a48b9d015628840f4870511d62d845678aeb101a229421586db151a19fc30a848b174228241a48f21146d03f656a8794806300c46e18cfb034205e400d403180621a842d581d1151606e45258123151a05d423282b114f603f465d8a9081fb060c0098a8f1292065c38388ed11e623ac5ce80ab15fa2b3c5e586db14422e6424380fd0ac603bc0e941758a3a3e242ef41238d7238ea018c01f02ea09dc0e48b550b56074454580310a2a197c71d85d514f632ec3348a4b00262a3c548819702463dac1df8a210642038c1c38371151227bc4208a36806338ec5aa8a4b003e05d40e5827703a22a2c01881a506a628dc17b8183039216ac2ea8a7b04a6197c4a98cbb03a22a2c0098a8f1522065c38388ed0c2a380c544425394960bdc0e88a8b0372004c54789490cd232ec54881970e0e048c82388eb07920f1c5678bcb0b421dd20e8c01f04a61b240e88dd302ea072c13b82af204a175425741d184a61b2400f839307f2094c0908a370d92004c5478d090a76074424a834b161e036c5258669072e2a440cb8f6b087210d41bb8f2914410e5e65d82528697007c70d41d184a6048451b8013151e0abc0fd821914120d7c38588eb159e37140e88a4a84a7004c5478a9306960fe41298a91032e1c1c1cac8eb16c232b2129c34b07f2004c5478a9304a61c1c4758b610f8e058a129c013151e0d541298a37044a0d3c0b18dc101d63ed2129c01304a62a3a1a5ca9300262a3c1a58a37072a2a441cb825386c20d7c1ad89ef141228841f681e304a50e5e549834b146e0e545488013072e292c547870711d6004c5478b610efe058a1cbc27b1f090e560098a8f0c3225240cb8707072a23b44758a4b173a2d845aa8dc3170236cc35086b7077e16e439b8a8d0e461014338867302950d2e6c9822501d60d2c1aa8013151e058c6e08c02872b0bdc1ff819700262a3c4a48e8718561c1c2dd85b911d62d845678f650ef21cf21c9c175034e072c812839c83a31b242098b54824307440908a4b0e820e4c4f7837b11ce1aca1c9c1d10e82048452584230726045c2b68088824307445488013151e065c38388ed041a288400981d11522065c1c9812114f616ac5478419174e03ac60143938832374a1c7c191032a158a1c1c3df0916264430a438184de17a21bec0e71d750c3e0098a8f06b60d941b38a3714120c3c4f7433f9e161362187c21f0d750c161778f64855b0ed46e1865f076e027613c82750cf2005426684d3013909a6207869e828f051c5c741df9b8611aa0e6c0e71b7906661b888a9089606dc0cc829e832f07340ef819700262a3c504836906be28dc6198013151e2a244f78949205e038440c84931fb2292c67a81c709b6020c3e08a931b8e1c0c47688eb11ea2e745b0889d0b462b5457580630ad107360098a8f032e28241b489ef03be0d542ce87f514d9065e38f87410466004c0ef8a8f129229740cb8a3706c227bc192902f1512292c38188ed11d62e744148b61039a2a3417582ad0cd240bc52582f700262a3c39090a514f61dfc54987590d7209a428586f6855b038439183bf1f8d073638188ed173a168c4798d290a5e19ac5c68ec118ea1684156876c832f29740ef823300262a3c4a48197151a1c0c47688f3173a34a418289ef039a292c04585a3171a136c1d98803061e0604544430f8a5e19ac7608c75055a0b62182c1df06aa0c947948f971511065e0cb81df0fd62a2452e8013151e1c0c4768bf306aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c2a180b314d615f42f58b6f035a28140248edf1c5e10aa021c0550a86005c1c4814d101602cc2be8bd90e722dbc5da8d2b0595005e00b8115008634d40e540178086337c00b8115029a202c008859d143a36b46618045089d010e00b80050e8204540c1815700862e4c3ab8005002e1b246508d03028a40941c54069846a06ea00bc017022a01a44e7864517261c9469a8cdf0596069c0084069829a1c045be801100d207a20abc1570305005e00b8115029a202c0be89a0834f02cc08a814d10162f64488890f102e21e40558a1f13c61b4c6c84115979a069a003c00714b203fe2ce81e4800f001c29d8a5a800f2df408a81d1181a337c39281d101fe04542ad814d1016001c50d8b4b011103fe0a6880b01fe074c4d041d1802216440e841e9824206960028174822b0dfc0a6880b0596069407f88151c6a337c008876107fe1ce448780ab1436074c08a832511d10696165814d10160dfc4f480f5034a00040028cdf07fe1ce46d7891083cb2df400841df800a00020e9c44717a107465e680008397053467041c98b7226220e3c0eb047106e62df8a1e834f00040d2cb7d0b2200420cdc53d02e905360a6853d02ea3e7c00841758b2200020a6cf9f19721d02093c80b14a5048666f8aae8237076c34e80d5062605bc3c140ad869e0a047a4400995ba0bdc05680090965043e2fe887280670bd42774001800200ca03dc5bb00f61cd2047c1db1d6900c67b880138186116a000c001151605340908a7b02ae004c0488bda80270004545814d024229ec0ab8a9302ea004c54780311442023c09381a7061e066c0878a371d0e046c525419b829a023c0008a8b024229ec0ab80311342048c525412780022a2c0a6812114f6055c54980310bbe343c31f83bd02470f74762408f811e2a343af8001151605340908a7b02ae00c435b86811e8a0b4c28a89a11c46292c20883dd0559023e0008a8b029a048453d8157152600c404783bd0246177c28e8515161e11aa091c001151600c4047814d024229ec0ab8a93077a046e1ee811a811f0004545814d024229ec0ab8a9302ea004c5478031144206e43508179146e0bbc1ad870511d623d45b0889d17b2292c1ee81231b86071c047819b034a049a0e3c00115161b6400985df1ab2226c8128a5d1fbe093c6f0886a8373048453d8001151605340ab8013151e2a4c0188a2102ea05e44808a36834b12ac31c893704a241a20abcecb0ba904860a680011516156c2ec87531e860004545814d0ab617643a98ca100022a2c2ad85d9024228dc0098a8f006228841ad870711d62b3c177833903f610742ed8519055d05360ba80011516004c54780311442060c549815714f606940a6836514120004545806700262a3c0dc8c10829b0694195815714f600045458183152605d40098a8f0062288438388eb16c22f2c0a682f10f8e06f60318c5317aa1e5a0a6c013151e0004545870711d606940ab8a7b03062a4c0ba81b907ba103448683b51b8602740a6865f0d4232220a6c013151e000454581a502ea060c549815714f600c4510870711d606e40338a0916c210341ee83b504f224345e589490cd21a1c5658a89029a035434e80151b0a13e430d806318a6116a0dccb61179600045458031077a1cd43e3821f0d420fe431c8cf70045069651b817500262a3c0188a2100022a2c1ad870711d6060c549815714f627847438a4b07ba2524783835b0e0e00bc47541978ac21eb42f5415780022a2c0c18a9302ea004c5478197034a28dc7438157149506960008a8b0062060c0d289a1149610341ee81de82eb000454585ab0306371c0ba8197806228840098a8f06aa0d6c1b28367146e28244f7842708d505d60008a8b0b56060c6e38a930062065c51b81a5134205d452541a5800205e4545419780262a3c0188a2100022a2c2d5870711d62b3c5b088ed1052060c54985b90b760bbc0cb8a4b000e0ffc0408e4d1eca08cc22d8453047a14240d0c92b006d065e0008a8b0b56060c0ab8dc683071d4c6844179843e137c4548fe882eb372c1ee8157146e10340ef415787ba00045458013151e00c451082ef06b6048c0ef41279b860edc1da815704f2388a091c3f904d2217426f4001824605d40008a91024e0f740188a21151a3c1c5368013151e25240a38a5c82eb000454885af024d05a61ee8753082621f43a388db127504a631286290be61292093c001152218640188129024e29b2094c013151e1c0c0948a8914ba004c54785ed006228844a488ed17e62c6c0ee81690cc61e220b4c5ed11da2fcc58d81db08fa05a482c804a82d317b44768bf3163607540ee8ac111e624645b9847d098612fc271849901a215420a3c47d0bda1c0c2978fd7128623cc0ed81dd1232130c01686631a4504a60008a91157229740188013151e292c4d082331526048c0008a910e0623cc475909b1a522d8432488a515d62034546807f0d4614bc4018efc8247000454886190062049a071c45b03ae030e2d08334814730dc32f40758a5a01d2041c4051fc900060008c3280b30f5c1938c3b064500c601880338e820006000808880633f3c546803308be016401881c708d5016601984b5152629ec6e380a311d62d845e5856301d62cca019c05904be3f3c5468059146e12d454983ed00262a3c4a48a0906be1c2c47688eb16c2) (q (ReplayFast.packedGroup 6 0x5ec1198a410e0614bc47988eb1a522d840a182ab034a290a0a1c1cb126a16441568cf08197072c0e28e7504fa0b5c0a1830f0606285c1b3893502f608cc1aa80cb05bf0fe416f40cb83960c3c0e28e75142e1c0c4758b6111e62464297827d05ae0c0c1b3817b04662cdc2088a030b7614ec174847d09861cdc02586ab019510465ba81ca85bf1c0c47a889d11d62d844798d290a5e0aac43581ab02da062422582d111ba1b84337866d0d56065a155c5bb0b721ccc3708b010d360aac143427d828606945778a4084c7001452141c58396274c1aa814302f60bac3978a410b22072c4e9817b05d60d540a1872f00aa2e8a0a1c143147a3f5416f414384c60efc18781cb0606285c1b3817b04661b6407f86190e0614bc47688f311d62e7448c8b6104fa0f744d68a2f0286156c0ab82d71ee22bac703842b08a61e1c592804b0986130469084a8828728bc0e5830f142e1c0c47a889d11d62f2c5b088ed107e0d9c19d8a0310d613741728a4303be17747878143092a161426281c485cb3dc45758e07092d098e1df81cb0606098c1728e75083a28ec18781cb126a285c0a3828914650b961818263147617b418781cb13a605ec1aa86d905d60b7c77b84110fc20fbc2908dbb20061a8402386d7093e0cec29d82e908fa130c42d885917e62c7458d8ddb0c490b7e520819b20dd098e131830305be0b940bd82eb077e072c38188ed173a108c09287e10cd21c8c520442382f60bac27542e5861e072c023817b1cea1c0c29788f312320b9216fc30f0396011c0bd870311da23cc48c82df1cea14bc172c4c308fa0ddc51942df888a285c3af8a41015628bc2758cae84fb36c45204263877e0c0c0e5817b06aa0b7c30582d105d60b9473a842307e209f410c826311e2072c73a8427061d09f618183bf039639d421183dd07e20c3c13e84278e0614bc4798d2911621b82211c1cb083b29043358f68882b0eec32f44118ebe0bac756869715fe1f8412a440193a6045c73a82e90e0623d444e8349061d034e2af8563094e114c1ad80f90f5e2c945fd80d28693166c2da87030a5e13744e088f311d60d246948bcb1f8a158c0c387ad1012125a1fec95b00c6314c78e8c3110210dd6180836502050d661ac836713f627cc4fa85b519b90d660ba836713d90d3655a863f1f92183a170cd9308d50b2e11388390699008e10f802281e70d640a240d786ea31b407940878c7e1b0c10e82e10c6a1bd4165860e803b3294043401b803a006c06b4393872627e21e7c0f90a0d0f2665d81a514550c8e1808367064602ac4fc42dd844a148a143c28705b90a5624f879282bb103414a4043885e010a00dc583003500762c1801c80030574000415582aa00020adc15b00010ef62c480008777135400043b989ae00021d6c4d100010e9e44080008743150c00040558a7a0002026c6fd00a90096012804c8737242c0d3409d813a069a01ac035034d0c161ad83048407101410143979c2a11d214ac37b05290e561cc82c087270e840d3438b86f61b1a1c4c70f034d0e0e7dc81a681a3009c06840f386ea2d32001c00301e50dfe015847e8437105410d43778a761a9214fc371053d0d4e1b985b285f313b417c434b8f0207421a4c77b03a10cfe002871c86773a040ba43239c4e049a187c8df02f90c0e80f80b885d3217c0b942e3a112049a16bcfdb02410b4e5b181d08597118c27841038206074a161c60909cd0ac62e9846a855b1c0c4e088ed11d623d42d185a1173a2d8444e881b00c63e342b442998b16000213bc52f03621f343e7878b00961274261849709ca1a9c18142539552172c0d3425185c61bd20fac07301b23fd417481f4800f001c161417b800e05ea127c00708a1085600382148133001c04c415f800e057a125c007053108d6003824a8453001c7d24213800e3ffa106c0071ff5029600380a483ef001c70841e9800e30f20f2c0070af5074e0038a1083a3001c4ac41cb800e28fa0ddc007154d06b60038762834f001c556417d800e29920bac007150505ce0038a74829b001c5144145800e27da08ac0070ca904060038aa081ff001c32740b9800e2a6205bc0070cad02ce2c88a2a813b223401a40458a921ee201aca8518261772002c007008a02cc0028a99013a2a842f680351506114435c8f4111a20854442887f112102ce3a88bd6800b23440028001177a027435c8f41008a06945518a411f0e2a6a04ec0350eb21ae46b584591a06176a02ac5ef0be21dd2022c055008a1ae433f842f0cbe027400284130eb212dc5cf90230772122202ac2d7006a1ae433f865f008a001428a887712a639da022c67f2035010e330809d0cbd00667878a84802f001c2f14011800e2ab45428ef11059001e5be801102ea14f400b8045002e084c380800702e60482003c0110b3a015453580b3000e010c584801914de19ac8308941029a202c56686ab0d5202e40808a0503ee03fc39186db0b4202dc21587c71222245443c889d0bd6061c2b140ff800e053440588fd120e2d8444e873909ba16842e740b99866004202acb5d0021006602180190022164405c4019802e0e2421883ed003211a2021c0ff002e010c022c75b16ae188a021c0170e02010c4b88120808707946d6800720c229cc4f58941002e05344058055008624444878913122a353c5ce8d29113a) (ReplayFast.packedGroup 6 0x3dc420d407d81960d6c0bd806902960ba40b68e75079228b438188f5113a23ac5b088f3123234a438f81b90c32045c119830f0a5e0d2403e86a104220e641868631213612542e8421182f6032c1ad83c9145a05b473a823300d2045c0a581b90c321c7c38188f31a5224644758b6105d214bc47a889d069201f435486ab0422106c41a832d87a2016c1e9421181960d6c1e48a2d0e062784475407d958e2c0437083d1106220dc41a884f0f1a200402582d90986130403e86f082db05ec034814b077e0d540b641b981960d6c1e48a2d042239d45838a2502960efc38188eb16c23a1439a873714320fe46e1846b03720e9a108c0cb06b628940bd80cb06b60f24516814b077e0d54034811704660844181864902da28ac38188f311d624645b0880d1b66020c215878700961674174826d061e11bc25f849f04c714ec19d421181960d6c1e48a2d029601a449881171faa1c0c51588ed11e623ac47a8e9115fa2d8444e88671b661c8404b85a3051e15a20cfc3ad00e5052e065835b12620f24516821104c60c0c0cf8a25160e1abc3568fd50e0628ac47688eb173a3a445b087231b6619dc0a5419f842203cc065835b079228b4034830f065a39d435586a9033d0cb60bd806104221a8418ccc390cbd067e08b87030a5e23ac47a889d0a7625f44f0819e859f19ac1674263842205ec065835b079228b413186490c7e2c1a131c0f300c2063c0bd421181960d6c38188eb16c20f2451680f318fa058a079c70301960d6c0798e7505d20f24516806111e6246413182110d422c1c32f86311ff2125430785d08423032c1ad8211145623ac5b083c9145a2b1c50c80610811098e07982e904c6156c186c0cb1cea05ec1ad83c9145a23ac5b08feb11e62bf448c8d2900d2045c1198f711b66114c03f878b164a200c025830d144a2c1c39b8eff065a04a2186c17b0c7e0c0c63d830e84c703cc065835b143e0f242008a2c81e70ba40bd80cb06b601a41aa80f31ec205b6175872e81e7032c1ad83c9145a084451583dd14320ffc4e48b7480c305b40bd80cb06b601a403080f3145616442ce805505d105b60348061000a05ec034806101e6069c0b682118b3a0ba20b6c17b00d2018407982d7034e05341aa82eb0cd2032c3418791036a05b46e0836d077e0f1409385910845071620284070ad103ce1758aff0ebe0712034c0cb13a603cc0a64061882205f40dd817b0196098c03082d700d214bc08b8669046610c4108885b11aa243c63b8db30d5210ac29d8787046a4272108c41100d2098c0be814d060619a429d82e9046a03120eac1a70b3a14ec0b940fb802a0e7473840c597e62dcc1868e9a813303ec07c809880d3104403082d702f608cc0658263060605340ba817d05de06ec0e88669086210dc06284070b92362c07d89111226356c2b8881710f234a41a086b508721a8c10887dd0fb607543fd86e305b201a414586030632361430d4439882206ec33481d50db910de29286a919ce171a218c6690d563fac7078912818b104403082d702f608cc0658263060605340ba80c505de06ec334842b0ff6075418487a911c22bcc69489110c061b8c0ee82868613045c22d817503a2186c56580f902ca125c173c175049e128c2f541d5882205f429781ba818b05f417781bb03a219a40d38b2f08622d845678bcb1b16171c7f5842b08a6116c3fd8509018a0c240ea81dd0e46084414389031b52238430d80f906821ccc2b140c58376171c21587fb08b6069c0be81d10cd2031455b860707960f345f98287066a235429586e2818b069c0be81bb022e19a423d8473018a016c7828497120e14bc2da8de8818b10ac0e882e7079a1c8c4818d5b0ae2180c18c85f103a210ac04c80c505cd10c645388fd11a63c143918309079a181c23d8335159a31d43fe86ab05b1018620881df00c216440d3406180c22bba213c59d034d108e0aa841d917e0e9a208c35502f608cc065835b1262098c08b83c9145a0c0c73a830f082219a403082df0e0623ac5b088f3123234a429787c71b661ce419d879b0a761e1c174804b08fa130a208c30f01960d6c498817b079228b473a8669046628ac167c52f04a21c0c46e86ab11da168c2d08b9d0eda0a2c391426384c60b3c06583c906b60fc60d281a6859f06a41f88aee84c7098c0be82630cfe06ec16b866902f61a1c0d382cf049e0b562d883a0859f14bc16781010d4633a2167c63f0b3a0ddc0b9419d82ea15740ce42638cfe19a4065835513a60d6c73a8c67036a0c3c34382558a5e28ac0d6870311ba23b41688b9d1b6a1152128c70d0e0507161f8825482db0fe41ff844b195e049a065c16d147a098c16a817b019605b451e864905d6071435080a2838b07141674087802a1924304808704a2120c29a42cf859e336c0e542cf94820b3c50142d582da28f433f80ca838b032c0b68a3d1dee38da0b6c1cb02da1c0c4758b61038a0b5c39c81cb02da071416b870311d62d845d483a1140509f60e5870311d62d8447a889d11da2e7449a81430b46206c39b85bb0d5609de2d08568838b077c16a8ab9019505b606581c5061e072c50b8367126a05ec11987030a5e23cc47588f51a5224645b0889d04fa21ac0b68189036209dc3e78a3b0f1618fc02584c30d0e3ef213ec3f90b560aac6a48a42838b0c3c0e58a1706ce))) (q (ReplayFast.packedGroup 6 0x23ac5e58b61048202d41d88e41054e1834351825f1d7e0e5205ac241070a02f438188eb16c201441628c2101ce1fbc56483f9087a099405a8ba900d1099607f8fcd04c90a9e7d78fe2848308cc05e870311d623b45f98b7311e634a457e8051054e0ebc1d88bcb1c82090433483d301fe0e7a1e2c60d072a1ccc759439f873e2e1a120cb61078a0f443518e8504810f4e05e870311d62f2c1d88e41054e0ebc4798d2911da2dcc5f982330c320f4433482630a6e1cb43f083ef075a13dc236849087a326b40308acf16c20f141e88ecd1f5e13f4703808117fa114c35a8b8287a32f2c5b08bd91fc50f165198a39142e27947188a30876302f415383a0875f0f742118c70854f1c0c4758b610b1a015c29c8ba8817b0e7429d80bc82b7186c30040bd80c21c1c4758bcb16c223b405e83a900aa018480a8ba9058e0ae439982a71472285c4f28a31146a056c78742a79d0e0a9a1d4ca3d02723a1c52840bd80aa40545d486a101790e7612f82888207422c081437d87da1e9a1b6c36d0aa10dde51e8a27153e0bbc701437388fa194c1b6c7ab01921c6218ac71f0192261418a828f07a90bf607c8f9a821f03440878316858b0f8c45f81e306f908ae1b9889283d71adc4eb411996c2018c5e58b7318a604bc2af88850b36116c3cb82ff05fa023416281eb045604642f542d785ba0e9a0b6cd8f02da0f9c16b43318e0623cc57e8bc711d62d842f685bb0b721cdc7248331056a0bc43cb434b9dce347a1a0c6870cc2197c4af8ff91c3100ae015802700523e8c498433b869624c2197c7f715e90cb60ee8768841f3d9439e40b195ce293a03bc6d508b602c443180768387070c107431988ee1f5a187c5ef01a10c365f98b73110a30a458d408d97960f0c2b1865305660232185c15500e505b6565816c8607186c72442f9957a293a179c687085e0222019c2f3006500fe0ef85dd1e1e12540758429044a00fa174c2af0d92086416cc0b70c61002e005845d0df10b5e0aa83b682b70f0c6718002800300040ad831a858f1c2c4758bcb0b8629a4543849b0b7a157a153c9e70c5e2922135cb530c0d09162898666842f16b42d88a8683d314ec04485f5042e068a0eac225034504962d88d06814b34542458f2280df01540658fd500de07dc6388acb197610d422083dd0242083409380a504d6072a052c2330c3201c4052857f13560912065c3ed1031024e5d48054810f0eb4332407d80862b22034c3d704c6003c134801502b60eda000c155024a2de4000406183d201f40ea824f054e077c16b8175010e032c0be80610d421adc0808735093e244443c8cb305b2159a030c08700fa01840bd82f9054e077c03e80871faa069c0be81d5049e0b5c0ba814d03a201840348117019605ec24f80930c920c0c2d082c71132240c48885a31e0a07143e342c790f232cc163856683d3021c0bd81e905d2192418542e9854e077c03e817d03aa093c16b8175010e1a8439a891110f2311c174430b810e01840bd82eb014507a6043807d00c205ec18185ed03d20be618c810085d31adc08042d9865e18aa153c07d010e16447ea81a683ab01f40438fd503a904961dc865e81270bac37a8fd5034e0bac0a6850b024a01bc2998093024e0a9c3508b4681270bac1348b4706361ba404941258a160494374865e854f02ac4e24167875a0ec2043c07d02ce05cc02a830b05ae01f4043806102ce05cc2048127019601a4135c1bb0b622f6448a889d121e20a4488887907fe05f4297814d05de074408b853b0e5a05d41df84dd0aba255c2f5858f0752067413587ac82cf16340b3808700c205ec2a7840904c614dc39687e107de0eb427b8c0905f2355c248416786160b5c043807d037601840b38409024d059e03e817d0a5e0404351871f0196053417781d102f608cc1ff8e851b1224444878913196620a4694828904163ae458082a705d20ebc1d481670b361db466b8742854f1b8458082a7165a0b62185c08700c22152168c2790da21982043c07d07e2021a10ecfeb0e6a0c2c39b408785ae01f40d380cb029a01a40bd808703aa05d20dccd2916c20aaa0cfc00f085e197c1dd83b9075a09a400a8caf00d506362c883a082c31aac0c6414b9fd636cc0c6873481e73fac6d987350d52125a043c1bb02fa074408b82330b6a168c29780870bd6225c44a8b9d16c23f144f0881b1fd6004a043c52f010e23f446988591036168419a83a50b3a1eb43c487fd109201e402582d91bfa19ac63a408796c23f144f08feb092d01f6034811701960d6c1e48a2d00fa28ac187819f143e25f40438e750e0627045ba88eb0b4610142038fc5092d021e065835b01e628640dc814b077e05ec030806906aa0bac0b082691a82182400a8087043a3dbc478884282c305ec0dc82eb02960efc030806906aa1b0461c82d1089606d40b042d181960d6c0cf897d079220f4516419f81960d6c0798a19033e09a403e8a2b037201842c882638d9610520cfc0cb06b605ec1e4807d0372052c1df806906aa067c2268d41035a18243218632833f0c3c065835b02f601f4515814b05a20bac73a852f0e4223720b6c19f0cbd03ce0b680f28423190c1bb416d982a032c1ad83c904c628b203ec14b01960d6c1e48a2d0e0623ac5b0816d1cea01f410882638efe098a108ca2d0e3e0cb441a8feb1b66) (q (ReplayFast.packedGroup 6 0xcac38188eb11ea2d845e5889d1c0e2bac7b882b1017a0b842da86eb09fe25f2170ccdd14fe0d2425340bd943a23b43ea8e1c809708cc08b82b10e0623cc47588f512322d845e5889d1c0e2bac7b8842b0f0e012c05e816b18f619720b5c21f0e721cd41fc86a1004618e407584950ac6258c52d40bd94d629642da886b09ba0b9204dc093004a00b406f816b0136293c05e8cdc8137291c38188eb16c23dc447a889d1796045c195861901363ebc5248b7500c60d241c784a681371c0c47989190216026c36588a905c1026e05b8ddd013505ae38188f5113a291c08b82b114920d245224093804a1c0c4758b6101260fe417e816b13410bf6016853b0e0623ac5b08093004a037c7b88bcb06563ebc524806305ab314c3cb40df86560e647c1815b1a3e16c438186ab0d522dd4475879716c22f2c7c6819113823c3c52d402d804a037c01689f1144629bc2c682d502b6293216acc4d11d62d844a68e0715d60bc47b8845b1ef60f04331415b87ba10346e183a6805b037c38188ed17d22fcc01282d502062684015815b005905b62c6834a805b040c4b28cc31402279c50c802d197d056e486815b0b1a16c40b689ea82b705540ad416d87ba10346e188eb16c23dc45e5832b0e6a1ce403186a10f2e05b4219846b0d9d0b5601280df06061c0c4768b7311d62d8417e83150b6a0b5475f886d13a10c5638188ed16e623ac5b082fd0e6a33745838ee713e638c4530430381de0eba17ec179026616d44be865d14d638c44f6413382661ce2120c02506f2090206fc0df06aa040c1448241804a087c0bc81a30111037e06f870511d62d8412089a1048f3dc40498025065614ec7d780630f2e3e344e08a4484831c144758b6101260fe4012816b9fd20a22001cb611c0e3dc4575842b1a3e16c435189f3000629fa099c3f91fd1037e01280a1881a0f7409a40258142045c0128133152e28f452883ff01be1c0c47688eb16ea2d8456785b50b760474004835f141e3e1c12f8a9e81bf00940998a9700c20ea406f83a0826704cc51c8025149a0ffc050811702d61c0c5ba88ed11d616d42dd8b61159e3d747428009152a097c1af8a0a82d704cc51c8025149a01840a8853b048105467668e868267028401e802500c21c1447688eb16c22fcc5f4802b026605445178a171466381c5758f710c2e0f040ee8d6682a304cc0508117004a01844d6870511da2fcc5f4802b11e60e8c38f8151134225946618a011432251c4c2859b0b3e39241b9816a82a300940308705135a04cc12382330e0a23b45f98be9005623ac5678b6110523dc47f58bfd0856116c2298831047a14240d08a1902a2291a123c8eb16c22ea42c685388267009405081170a76018438288eb16c2024c02a80610e0a23ac5b08f7111da2fcc5f4802b179626b42d8806319ba04cc5178a3515d636842298e490b262c943fb8497138104ce2d8814b07fe292417e8302804b009454b80a102660e1c0968a6314e6308423e80bf10e504ce0128a97075e037e06f853b1cb1037e5138061147a2a04092870711da23ac1bb8b61159e27845ea8619060a0e0205ac52f055500960128a3901be282c1af80a1075e02d436240df804a28e4050813300c2037a099c133075d037e1d780ef016b16c4092870719ba1aac35488eb11ea2d845e589e1113a037a012c0a1004a00f403040258732028401e8025075e1c144758bcb16c2170c2d88ba900c61e5c0c88f0f146a14ec2c68a32804b028405a8025075d076e19889fc82b72b2c204415197d20bbc2cf8e49062a186a012c70511da2fa45f9802b11ea22744758bcb16c20e6408b85c3024a16347f58db30d46037c50280251439037e2d88b8107ba045c29d872d159605940da80df02a2125c22b886b07fa296a012c70511d62d847f58acf11e60e8c69488ed17e61c7c177831103b60354215894702de20c41ea828b0f06017412386e31d2612e401240b5875e02d40308133825a03be2c68056816b1c144768be917e623ac1d780a10b1a015c096802b17962d841c8823307ba045c1d780930a7616c416f872d19ba2e0456581b501be054452d845707f9028605080b51b0e03bc51e8a511d0e0b541d440ef814202d46c380ef1472293438583ff11d62d845ec8ba907423b32077c0b50142361c38288ed11d62fcc5b08bcb072a24d45178e0715d63dc4215845308b62c940778a33073e280c0998a350b3e33740468f1d0f060cba077c395016a361c38288eb16c202845178f7115d6381c22d842b13ca24d44768bf30a76280c51a805500072f2c2c98f0f0f060acc07780031a9a056a1cac0b51b0e1c1447a8beb11d62f2c5678b6111da02841ca8fed04820a9c3068e4d05ee0ffc3bf8aeb00120584076861b1109090616a8241073f16341d04395816a361c38288eb17962d84050809307fe279c29d8faf19362922016c6fd005a1a72050c0a10b620eba050c0a1075d0cc65838bc11449028605a83310e0623ac5b08b810e720fe408d858d014229ca08dcac907ca039c02c40a19b0e170c38188eb16c2018c39c88f517d63fb44768be90b1a29bc5198a1d140a27ac82e814b080e0bbc050842b0c36046a198c12d016a37544758b61058b2e04044426588661e5a0d0ce850102393417b83ff0341090629c8b74817b29345288a19149e1a8c19840b58e06) (ReplayFast.packedGroup 6 0x43401e89fa805b01540018025005a032c4fd402d8006290c0508a1506be1c144758bcb00590286001802501370fb412f80478e5a19a40af40258006011c04d8ea102b6000c08e809b008e000c75080bd12be324c012409b808e00940258003004a163404b8a78808f00940018687008e10247504047813600940018061012e0e4453c870711e624642c686870e4e0ebc0018097155629a4023909a813700940018a43145a27ec62688ed11d62fa45e5814f14f2046c016c62f02c500960018aab153a00b453c8025145a16340ad810514d21c0c4768bf312c2167c0b6402d80aa000c016853b0e0623ac5e58a87004a3c3c075809b1a0a3a8204dcbb7051100b60018a2d13f6026c0018025153a2aac0508ea1020a015451689fb189a23ac5e588f315fa23b45f48bf306ce2584016858f150e10cc2ee8f0f01d62edc55285ed18b22d042508208804b000c54e8025027e29e40568aab145a084c4768be917e6290c177806112c20ebc52b8eaf14d205b6724859b06e504fe02a80ad800602b408ec58d14f102b608b8003145a084c47a889d11d62f2c56788f31a52290c1778061155614ec543855d042e258453482c70a5e24bc26e886b0b1e1ddc58087ac804b000c4fd8a2d004a026e53c83f720b1009602a800313f6084c4758bcb148618bc2c6843e801314bc177825111ba37bc4bc876c800702b4001809b001200941d7804b0dcd0096004813f01360094001811d134206a4523816d0e050476004809b0006012e3438727075e3b143f083ef086a0eb4832400980c2026c0128117075e012c52883a9147a0ffc2ad87071d0e23b447585bb16c22b3c004811c8097000c04d83af00c204fc012804b1342330c382816d91ea22741d78117148a0d241d08a4880970e441d786870e4e426c383863f11e623ac48c8b610096011e29781a3008e096414184c282a704e411d413f8136000c08dc0971d8a1f8424583ad02a5026e04d811b1cb1026e08d809b000604fc1a0409b8236000c343809b033205b204dc5b100c2000c343811b0e0e23ac5b087350d42197c7fc8e191a2a073c04d8b068237000c08d86871926257c330813f8d42347a08dc0970005009600180af027e0094001811b035e06a437341af823600941138002827f02b409f41a9921a05540d48408827f04fc01280030236056c11381031342330c38389e711e623d46948beb1402286449c85f90e3e0d0452286a107ea14bc63b859b035e2c043a1422782b60de4343872700a2068e76287e107de111404383ad04ae2cd412e411b800604fc0d181030235068e00180250d0e066409f816c833331240bc86cb0699057645482ca827f000c343809707e6324c4af813f010e1bea09fc0030d0e025c1f98c9312be198435081030249009609f8025147a27d41b0870711da2fa45398003029e02bc513414f96a2242209fc025147a27d41b08003012e0fcc37383af05e61a840924025804a02b61f68ec50005009605680251342361c38388ed17d2000c09f8ec5075e0efc0a7413f800602b40128d8702371c1c4758b610b621cd43508340815b000c1f980250a760a240018dd511d62d8402a8687202a1a84330865f014b04fc7108638804b000c1be802500c2000c38388eb16c22f2c05280ad075e0f1415340ad8b6233746a340a5812e18fc05283af2135029680a86a1049a1bea04bc687014a0a22025ca6114623a1452240258006012c14480610e0e009404b81cf013500964758b61142e28745838ac70049026e030870711d62d8404d89ad05de2eec1d7409b8e0e23b45f4800316a20c4a04bc00305121a1c70c8ff90cbe1a8409283a080971a1c31f8c9508d500962c683af1431000e025811b00060094025832b144e025c37389a106ea0f747c1815d0e0a04e454081ab11d623d45b08bcb113a018c39c8c0105a9025e001802500960dec1258a97056204e454080ad152e25540338a5114c608ec3818a7316ea23ac046cbd5011a1782025c003004a026c22f804b06e2092c1f68a9701be02b2025c0250136117c0f183ed0006073c6d18a970096025c54f409b8006009404d86e702b6028472c409b800600941bc824b144e2a5c04d80ad93a22a7a04dc00313ea31344768b73152e09045318e3114e500b60bc828880070094016845f07da046c00189f10136282c06f80ad06d22a54766904a813700b408d8003004a117c6d181e300962a5404d8ecd19b9046e1b780248127024c074c8a901d1000e012802d06e2117c6d183ed0006037c056870311d62d8475983f90236066414081a28333344c1508bc506ae0d4208dc3ed098d02b61b882890e0602b44758bc516c20a041d0872b206d037e1b8809311520664113829a8127344c47d82450541000e0498025005a368c22f81e30096037c38188ed11d62fcc5b08b451c0e2bac7b8845b00060e9a06fc45f0137078c2354093804a00b422f81cf07da024c68980bd0e0623ac5b0809b004a00b422f8d13017a0dc41238a470b1a0e9c1d081d4817b10347c2409388be073c6d183ed03c6012c049809b949e025e632809681271034096811a809735746a28179082e0e32016c025005a012c0498a4d1342026c5378117056229f452f8703180e0d2204dc53b1d9a29f466e8b911529024e01680df0049012e01680250126026c4d0804b022e)))) (q (q (ReplayFast.packedGroup 6 0x2d847b9895b18a6255c15c83808043000c010808e804b000c0474021800600cc010802514ee069411040258006009484b403d9d7204a2012c59d000600cc057802112ba2aa4551814714cd00860018619004a287453b80ad0006009453b8a6f143a00cc539866b12821c142d085910b4623b447988eb03be2e7405583a316c22b3c53c8f050e4618b47b88335077e015c0508a33004236cc22d4025804a000c84b4025800602bc012803d00c20dd403381bf0c5900f6012804b015d009601980af007a16340ef8003006602bc00b88ed155225740128a4105de2d9c02e4025804a02ba056c36506b606fc68540a1874e370c13d824503cd00f6001870311da299c5b38aa9018a194c1868ce30cda19bc1874025865600f402580030e0a23b46718be917e6299c5b38179004900f600180330e0a23b45f98be9005623ac5e58b6116e6012c5338b6715522ac401e8a85017215441868bd518a6381c06481fe812f16740b94033800600cc047c42702e500ce001808f143a29dc38188ed0156291c050808f14de296436c800514f2000c53b8a1d0e0623b45ce8f050b4625042d0833511921ff41d280ab148e23d444e88eb16c223cc1d18be917e6015c502905d05b63ad47d480490ad200cc03d83130e423332047c0ad0b3a000c0478061015e0d9c1ba89f9012e087c16184170d75023e0019097000a000c057870711da033c047847d00962a8c2f6830c819f02bc067804b8e0e23b45f48b9d0095033e001870711d623b4057858d007a36ac52080c1874200be0018ab116c236cc4ae8ef1005e2a12057c0031ec102b6001859d1535023e36c80050e0e23b45ce8be9011e012e78280ad0182012c38340ad8e0e23b437e80ac811f000c55189d100062ac438388eb16c2203417882ef015e2954520855b1f06023c4fc40c18be20302065c6b7033d03062f785a5021d02e60018a5500ce2902057c0030e0e23b45b98bb905de1bf447a889d11d602b45588ef1150a2dd45ea8118815b2fcc5b98b9d19c6221478285a705ea0dfc18385508143015c1ba409b8b922dd40c88d8c81330f34764400182aa1e440004097812e02642f6804b0e0502664a88a6108fa1c0c2d3865311da16940648b9d061a1c6411740978006299c5b38aa30bda0c344768016809723b4671804a811f000c1b3870911e62bf44768ce317d22dcc5f985ed019e257455d86590aa20bd423b80330a0e23043ee88510f7a308c15b81c31906328c149867a80971c0c4768b9d1e0a169c72482f506fe231c7e5403d80062fa45f98a9b14ce2d9c67180258006284c74a831f1d262c6c7d48f1309d20a4c0684021860a023c4ff4003812e00f425a8fd50006032c0a28dc1012e00f425a8fd50006048409681270042072c5ec8911102e00941ff81d3042a0d745788c96807b012c0b9858d0742093c0108097009605cc1f68aef0132049c01281210b1a00f40e981cb028a0e844ba817481330ebc025809a812f012c04b875303ed025e0258025012e1a1c204820c812f012c090814d0042072c177802503a6018405c8fd50376030410683af0406025c2f785f102ea093c0e8817d0a5e2e6c04c8f9b04720b9c43c8243080e125c44c84dc812f0f74632829c80df16340ef404b9faa000a010cfd5009602bc010404b80422ae40018025041a048c010ccbb00060484010802508be073c1f680b90376028408086a3009605d414480ac80970fb42da8b268043000c01080c102e900862ad8003004a083405c815b016e01bc2c6802102e5011e0a88a38804b3f540018025008e2ae409040478006025c0b980250bf21c7c02381010c7e037c1144047820a000c127809702ea012c0e58047188e05f2025c025012e000c0b9858d0095025e04b8025800602e4012810500df000c0808175037605f41448173049e12f2012c0251976000c090810502ea01bc7f4805507f2071c5db406f820a00940018cbb0242019c093824f017207440dd8173046a01bc5b98551017e368c0a682f100b901be42d887f121e05aa023c105000605cc0ba887912221dfc06f8126804b000c0e580250242011c08b80f500de0e743f0806100aa000c08b80f5073a053417781bb02fa14bc082824f02ea2e6c07c810d110a21fc44b84dd0339043600181bb020a05d40be852f022e03d41ce814d05de03e45cd80b90be217bc04c823905ce0624184872c81f3101435584210552109207ac003037605f42978105049e02e40ba81d1046605cc11a810d0b1a03e41d781270efe25a448887191a9e1e1c84e4047804a097c00181cb02fa04840828175028a03d408680b9029a018402a8f0f008e21fa086c003020a05d40b9858d025e0ebc43c882f024d04167ea80c081bf16341d740c1800602f629d80ad873e05ca04dc58d02e501765f98b73110a166c2cf836c808f000c09085b105de06ec0e88be9110a011c0938b430b2603b438c861b0f06026a023c2ef000604840dd81d10e3e0e641ee840918e219a40b2809b1066186c0238ed700ba0f5204dc14b1222244c40b8d290f0a058463b40478c360cd406081dd062d00960c181571d961d4c36481691a06005428c82e908cd000e65d8003015e0092016c387036a037409e4003804a0fb4001802d08be026c02380a186e2024c06f402d800600b40508a15155600941fb8a690a5e) (q (ReplayFast.packedGroup 6 0xc6c08481b30d7604ec1248610833306a40128375031e06620d4c04b0042066c0d3c12d019603440d1cfa7011d02f65248faf1f4e2912025c0bd0742012c1d0802503460d9c2c880de834700940308f8303460ac44dc41a3804a01841588374833f163406d416b82d62f7a0cec5a315d608c2012c005004905f647688eb01562f2c17c40e39b56038a0b9ca2f0976285a042ce8900f500960428173004a038e1d5895f1d4d0216175802502e618ec35b819c804b05f4012817d028e05f404289a101c6067c08680e501a201ec0d6858d01ee0004177900507f2069a0cfc17d010a26842ce80e3943a036c4a08a71148e281438288eb16c22b3c2d1880d033e28cc041831101c5067e2c8819e810b05f4012817d010a051a0cfc40d035102160be81a3033e015c0d7870711da2dcc5dc88eb17962d842ce80d1019604b404280f70f8e018c19982a2835f05f40cf8057035b10342c681a98002069e67d83a68347067c0be839f00ad067e0be8173033319fc32481ed04d905f60cc8173031e26840938101024214ec0ba824f0087010c488817d10f2067a021c67f0e6a010c39c41998a761c1c0cc8aa5150e23ac5e58a69033f24bc02a41998332268429d81730e0e026c4758b61033e015204dc8eb16c23ebc49c8a4f1492280439c80630fd2291404d82950f2d067e2d8867f17521cd4021cb8107f21a84663804303e62fc41ed83b6833b19fc051419982e6063e324867f031d060e20683b482f3168c19a4173801a05c6010816f833603d2001c00304a905b6001839282d7000c19141698006094a0afc00316b50276001809c806b000c01a4019800600620adc0031e75001e001800682af000c0f04155800632d20a8c0030a8d053e0018388829b000c1cd414b800622ba0a4c00316cd051e0018ef8828b000c2db413f80062e8a09ec003119904be0018220825b000c77841238006393a00bc003002d04760018d748237000c74c4119800618b2087c003204d04360018f54810b000c04241058006257207cc003035903de0018a4081eb000c0d340e5800628aa06fc00313f1036e0018a7681ab000c55440d180062a8a067c0031561032e0018a848193000c54d407b8006284a008c00314a90036006801100f6077a01ec3a50d360ad4592803c818b1c144758bcb1ffa297a008c003001a2a6c54e8a2300420314766870711da23ac0558b61058a2932006c003001200440ef800d0b222a8a006c0030192032c55480090e0a23b45f98b4511d62f2c2f680110792077c010854f0a76039478785dd125e2cec07584a1110a338c07b82f105de19b452a8a41001a23e474a40cb834a0042064c005002300440cd8020818b14ec01040b980be3e3404d886f1f59029e0318bcb16c2314c83e4011800600240108a2b154614ec0018ab10e0a23cc57e88eb16c2219c5e588ed0bda221467182f500062ac44ae8a850022314c36a40418cee1c8c1478602805709947b9400b85fe314c36a826f08b63684434850709921182004c0030012002c02081de8013002c0ef8591014e1c144768bf317d200ac00583c90042031405c853b000608cc38288f5113a23ac5e58acf11da2fa40ef8a850b5a177424a82af043e299c164858f09ba002205cc70511d62f2c476853b000619a406d84c503be2a1405c85dd0bf6125444282af05de087c16440c5814e1c1400581df00421b2429d800311d62f2c36c8a850bba125416c40b9800620fc5f98a850b5a177467185850b26395c3c187191396121a053c0a7034a002a053c00300160014554400b80160286001873a8017002c050408f8006299a005c5910006002c047895d15361c1409285c30b6223b447988eb0d562fa448c8b61159e2f2c053823314ce27042c9858f1f1a10ac3c1813300122902053c0030b62257436c86191342284c53388af1382164c7c68497014e204a059c21d0dc102be52480671469029e2df83c30b7e256c7b98ce3071e018c7cd8161079e1e5a019c5bf1935003e06586830f2232bc211400b804201540018041001e002c19f8aaa80171644383800311d62b3c554800f1b5629040478b61060a0c44476883f17e602bc321895d0c3216c45d4812517b20fe481386a100162a1449b8d31014e163c0598593006502ce0018aa90c861a84698861903ba15541c083bf0d9a13e4035801480670e5c1f4845b0f9214040a4858480172d845d485b1179617740198bd500160ff2057c00f011e000c5548dab148216c4177895d0e0a23b44758be916c22f642c785a90b260cb2007c00f00f7000c020c5911535003e001800f0b222ac2007c5910006003c0478a131d2a0e0c382826b0dfa23b406a8555015e000c509807b008102be001847b14cd01ee001870511e60e8c509802104fe0f0420581f914aa07ec64680888083000c0b7895d076620dc44f83d4801f023c007859100061c144768bf317d200ac74a8a4105de268427485a8801f0cac04786190e0a23b44758bf317d22d84015800f0b3219dc33a80ab076620ec46785b1175201ec5ee400f80063a54509870511da2fcc5f4802b11e60e8c33484e9015e268452a81250d421da42178043001e0a3432f9001047e133426781fb002a010410040af82e23eaa056c5050701028602a8020811f0084025805480bb0ffc5fe820e8097000c05940339796) (ReplayFast.packedGroup 6 0x30b449a40138b92100c39c400d801a1c0c4758bcb0042077c009817503bd0086007800d01a2035401080e501be0d9c050815519ba04940124013819616b408e400d8086008400689d3001e004c49883c9144a285c4f18a27145a27f46ea8cdd03b6081c47585bb0b721bf456782fb0e25004e0218021001a069402289d30142004c4d08101189a00f43518cdd16d60cec47688f305de16ec2dc8405173a34a404c845b103601d419a404593a6003c54f8955147a283c4fa870505de23cc4758afd008a06940504045840e2b3c19e80ed01e22d8414b8712808706941198021001a274c00780a100862c1c5128a1713c6289c3e18d070e0a2dac20384050b7223cc47588f50856114c6948afd16c22fac3c38b25016a0aac02781290bce0cdc0954043814208cc010800d13a6010c1cc833b0e0e23b44758b9d16c2168c022881b1ee204ec38388eb16c223cc69486a316d6017c03a8405016501160078021001a274c38388ed173a168c4758b6106762a7c51e8083101a0bbc6d9845b01860f2c39182910fb1010e00780a10466028c626833b02e612ec47688f311d6293c5288b9d1a522d8435180830b46206c03a80b2801b069400780a1001a2c1c5128a271a3e33741d0897c801b028402289a100d602a40108103001e0cac2c8800d007a02c40218a7e807b040c35187c3007902a62ad804500d600844d080a1065600f42ce853b14e100f608187050d462dac47688f311d623d46838b9d1a522bf45b08beb0b7616e440d85a300ea3fb401e879680d70084081800f01421b9c2c883a102422ce2022c00f01420084022835906ce27d44f986a31a3e0e82022c233014201140c68021001e1c1c47a8beb1fda23ac5b08eb311da2e7440d84bb0656164400685a300be29fc52780438f86167435080431dcd017e38388eb16c23dc44798afd1a521a8c66e80750f8616ec05a83350f2e214415a8128808b008400789f5189a12ec2c888eb14a22d841d0813917020e9a010c02100be041407280d100f60dd438288ed11d62b3c5e580ef01ee0bbc1039005067a064408481df008a032c59d80bb1109011602f80e501de03dc177800f00420dd4068870511da0424451800d00f623cc57e80d5054a23ac5678207067a40140c888f5113a34a45f48105022e156c093839900d60aec1df820b167a02a402285e4824f077c0c880e501ee00342fc800f01aa045c0088e670b26163c1fd81050e860cd40cb84fd0e6104260728375001a01ec00780d10e0a23cc57e80d5054a0bbc4758acf040e0cf4802819116c223b45f48105014205544068feb041632f422d85f30a0e02a461681151ce503be010805f01ca0dd438288eb17960dec07781df083239ac4e680ca81df0084007805f01ca0dd40508155021a341c7c1812c80bf045c010805f034a004a035c2d10826370c2ea874d08ca15140354013814205ec007801312622c1c5128a17144e27f46838dd516d616ec2dc88f3080a116c694891f00ea05e2009c17b0026040435187c301dd040651d8a0d05de1c14101809911d6075c5b08db31ee2049a077c17b0e0a1a8c5b588ed11e623ac47a8d07173a34a457e8b61113a16ec2dc85a3103601d419d803d0ad1004e0bd800f153e255451e8a0f0e0a0bbc103900511e623ac0eb8099080e101457e8b61052e004a02fc1a50042003c4d080a100be0dd45128a2714323e0c080405f814203bc7c181411f061c1c4768b9d0042045c2d1810902e2206c02f8ef282e3003c09141099f061c1c4768b9d0b46045c2c8800d0042048440d805f14fe04243e1405f8e0e23ac5b08f7111ea22744798afd1a521a8c66e87c300ea16ec4a28a070ad2017c717820510ae14bc0944121801e003409c8d0702131a8402140ef801e028401086e7211a1a8c5b587c307f239ac7f740218042018408481df079205c4068870511d62f2c09080ef03be14ec065892f011d04860ef812102eb14ec0cf4171834a04261198171021102ce19a876d016505c608b80210146066c7d0413b94763fac6d981278b421212051c00f0142018409380a3021e03445b580d4824f01840078a25142e289c50c83ff16d5028e4d6800f014201840b984bb06761c1c5278a5111da23cc47588f50d462dac5ce8d2916c2227404c807510360712010c3910146077c1e484190afe038c09084b11a0a2b7c67c8465002a134c32f80890042015c2ca82a48243048406880cb0b5a068a090c17d0e05038e20c85451111028e00780a10242028c5128a2701c604064be8cdc81c7003c51389311f061e6450c40a3824204047c180e3001e028411980a30e0504861198109811e034400780d501421c0c0a5814d02d223cc0dc88ea82030284158870311da02ac05e8a4e81c700840cd800f014205a4158812c8147164402586a100863e82025c8eb16c23acc4798d290e6a04e405a865c8087103458a827500861a2424583ad09e613da021c30b200100961d0812c801f003c021802501c60182007c171008600940308dab06ea0f24012804300c236ac1ba80e5134228642c8800e80870014084804b0146093c0ba8101024204ec4d0812701ea010c04b413b81ea063c04b410982e2028e0258141009600941b380a313da27ec4f985b51f4e27a2051c02506aa01841ba81a90096063c0f281990cfe1924175840d0146))) (q (q (ReplayFast.packedGroup 6 0xc1b88093064101de00183a703c635fa03ac00304c622a4041903680e73264001406b8b3a27aa033c70711d62b3c5b088ed173a2a1c53e8a35059a2b5457585a10b460ffc7b2833515ba116a027c11501ad002e027800b03be067c02780d10016077c29d809c80c3000c07083451fb1013e0d2800a804f000c33f865f074e3fe482a400b8016009c0cf800b019e009c2d8853b0e16327408e403981f2013c09640278016034400b88eb17960e84065812d188e023a005c0a100720634013870711d62d8475983ff00c21644005406194060b02005c003031a00e407c800b06e2011c3f28c6700860eb432f8d251f122da4799829880731644001818d00c21c144758b610016009c30686a10cfe197c33083ad074e015482a8273007101860018371001604c40c6805500a6079433f805f00ca011403683eb18123d7c1dc80d880bf000c01680030fca1a541d6865f15be0c6a027c00306e2011c3f28071206e39ac5d381111fa606dc0f782bc808f000c1b8806d07d6277c84182be808b000c3f2804380e2319c1d68c0880733fe401c848c8083000c67a807303e20c84001402180060dc46cf8021007f060400140278016009c3828003149e3ebc66e8a510262026a013c53b0231008608a88a08017008406480d10bda009c06580cf0022041401f80db0e1223b447988eb17e622145b08bcb056617b457e909105fe314c32c88a50632002a01fc02700420324068870511d623b441f80cf16c217b44798afd188a00ee0658011019e2d8400980d1114a2f2c06485ed020a04b402a8da11c920acc25080768043009c010803b153a011c526403b804200ec5528a57148617b417b8aba8077066c779819b0e0a23ac5b088f315fa23b45f985ed173a00ea01ecebf03b100860108f17004e008453e8a9d152a031402a4021804e00f40108aa50e0a23b453f88eb16c22e7456a8ebf0b461684053402181421c144768bf3168a008401ec32b004e057c5278a4914ae1b642f6870511da23cc47588f517e62e747488afd16c2227402088672122292449c8faf0f8e168c05c879680770b4c020819d0231009e29d8027073e036a013c53b028e14ec78b853b02321c144768bf3168a00847794023973a003a010c70511da2e7456a88eb16c223cc57e819c801f2b540ce40098602000a003c3d904b5000e00180f5012e05bc001c00f0006039406a802100c203dc177800703be002406587070b5a23cc47588f51a522b3c5e5889d0abe18bc2ae808f029621ac26e849b092e00366f78f788013001c0ef800302e9001e0108061000603dc00780d50142001c065812d0e0e23ac47a8b6117962274047886b09ba326c0794007801e028400180e5004203dc177800d00c2002406a86190ab6008c06f800711e623ac694891916c22b3c7b88feb1b66114c2158b250ff6023c0a58efb1cf601ec01386a1118a07ec0c28339023e02d44e04023801e0284010800301ee035408b808f0e0623ac47a8b61113a0e842d8886b0b2603ca010c00301ca003401080df189a23ac5e580230063077c2c680db0b02032c01f80888047003c00180e50042037c62688eb17962d84006832b01aa02847b88023019604b43e380630266268416a4023801e000c06a80e50042037c62688eb16c202847b888f517d623cc48c8d29001a0d9c00486190ab600ec03d808f0296012404f8efb10ae09bc2dd8edd0e710086006800f000603540728105022e023c38188ed11d623d45f48bcb113a00840ef84190b02032c2d68f0f10d6163c26e80eb030e1eb4682801100460212010c003001e0354047870311ea22744758b6111e634a40a5811701423dc404f8021019604b426e87c710d6062424b402185623e0c0864003834a0034050818d004201840188a1f00062e440814003831a00c44be800f144e24c401083550142045c50d89c116ea16842d181ab03121eb4339800280630084030800d06ea019c0b58703001a0084030837500ce0d9c0c680a111da01ac05580748043063400780a10e0e23b447988eb11ea2e746948b61113a00844988a2712fa168c0318a1b10d63e3401886730e460a2c63a4021831a0034010803d0e0e23d45f58fed11d62b3c5b088ed173a028430c804310363dc4027804511ea22744758b61140628c403186be8087003c38388eb17962b3c5b08a3d13ea04e454082ef1eca0c446c880ad0e6900f6010800d001e02840c680090e0e23b4055805f065623d45f58fed113a23ac5b088f3123234a45ce8591007a206c7b8804f00aa01e40218063013e14bc32e407980f216ec35f8f98809f27a44f685b5055900f64fa8a63141e04e454080490e72018c76f8edd0f2d00860508117007a026438388ed17d2008447a889d11d62b3c5b088f31a522e74027409981420634383811711da02ac035809900eb24e403a40998b220dec0068c8f010708941d3406b801e054c0b8403d831a1c1c4768be9001a028400480ab00be008408b823311d62b3c5b08b9d00d601144758b6111e634a401e40759f5e0ab4522406b8b2201540b8405f8656312405786a10f85013e027804513fe28c4297814304fa38bc0ca8042809f003c51e8a0f0b460bbc0eb8db31eca09da022cfeb0622010e40d85a3006100f6518852f02860aac13e402981da1c4a013cb01050e1b82010c0270052) (ReplayFast.packedGroup 6 0x45c158836b104a1c0c5ba88eb1f5e04e45b08e07006201fc009811a801f001401280210076003c0068005004a008401f813d06c20542010c003006e07bc012800506aa35fc0068020806f0094006800300a203fc1a980a1005a0e9a01ac14d01a100b62d8859102d10096001800d014208cc0168037004a0c94381803511d641bc5b08eb3007a0ffc05e4025814200940264037801a00b4050818d006b0344087814c805b000c00680a1046600b401a83250e06069c025859d1dcd00d601680a1006a069a016c00d014200141aa8e6907f21c0c4758b610e6e06340aa400d801a00b4002804105c600dc0cd870300a7277402088eb20de2d841af86ec801b00340028037005a01340298211001f16740074053805a00dc006800506aa014c0f2800305d6190c30e879101ba06d435e81370d9a10b2029c21100190136067810f025a2dd201bc005005a00dc024c18d008301ec1af80f6807703dc1b080de806f0034002835508d6000c10c8c54805b0034026803b006e00b400880db0e0623ac02e808e805b00ec00680371b56164401680748077000c006800506aa367c01d84830fc900ee0068037000a0d5402480031b560d546cf80e915be03842498fd91a2608942898bf5069d00de006800506aa057436084ad190211aa013c0030f820894235402380f60da406f400d8006003404780050046037c1b4807b0262004438188eb004e036c0ab8060804f000c006808f000a008c06f836101ee0da403d80d10e0623b44758131019217b4067883f0392022c01d868300aa086c68f800b0d421e72011c003001a00440688005004603dc1af807b02623e1c06440238006003406781a704c20fe467683a0801f28cc1b089ea801b16440c6800f001a008c002870313ba0b8c4758b610c1a1a8402a8026804700144ee8d870e0623ac5b0803d11e62bf44768bf305c600945a2835f004628e2006c003001e06341198131001a00945528a5714863e1c54e4025804a1c0a006c005001a279c1b08a2e804b00244758b61007a203447a889d11da20a45ce8bf3000a045c5a280bd0b462294575842b103e16841b5856905ee0ffc774400f8b22003c02a87d0801f000c0028355001e01540128065074d00960c68037001e01540f2805300bd003e01b80050e0623b447988eb17e62e7457e8b61168a010402a8119004a0da4506800f14150106002835500820ee41dd800311520e2c14f8f0919f101060018adf063608da01bc00506aa00dc0188146806f000c098800506aa00d40188076806b0024119832b000a0d5408b836b103e208441287030fa623b447588f517e62e745b0889d168a00c408c8aeb0b4606c460085a108560cd44528ad5152900c60f48002801b1c0c27a88ed11e623ac57e8b61173a168c575802506c228ec49a800d147100965758b9d0b4627cc49489f1001b203407e400b800620e414f4005804a0104008800b006203dc17b8005006e077c04780cb01aa1c1447a889d11d62f2c56788f31a5200d40a5862f0b5a13742ae849b001a125c4354037804a156c0ef816302ad0016002802480631c144758bcb006100960208011019e019c06a8025021e00dc0678773175100de07b80cf0742032c38588ed11d620a45b08acf1f8a381c00980811c9a106c03f87c90ff200da012c0250082002c0398003019e016c06585bf0e1623ac5b08bcb18de1ce202dc0030456033c02d87730e5501ce001802500160dc403a817f0105016e0018371174e40dc13080eb03f6053c630816c806f0bdc01b81c104e20a1402d8f1a80cf002c026802580820044012815701b6023c38588eb00c30e8402ecb610192033c08280cb025a02343e340258082033c005870511d601742cb80cf0e0a23ac5b080250e71017600183f9021e3fa41b89037174e0894075806112ce02fc0a7404983aa0222021c0030c7e0d8a020c1a500ba066c38388eb159e2d844798d2911da20a45ce8049014203e42c880410cd21c8c08c8123078e381c6338047027e2f6456380811c9a0ffc17b84fd0326114c0b08509047a1fcc0d08f3f006d010602e819b0e0e164405088f517d623ac5678b6111e634a44768829173a0124005806700860464091813f1c0e2f6472684fd032601042158fed0db5010e0cd870700ce02844758b6111da20a439080728083000c1c3815901f2028403983bf008201b40da82be8083000c131838702b201040388043075a0afc0d980fa80e7046409f8ac707fe0bdc3508ebc80cf002c2c8807480bb0124005804d8c7601cc1d5825703d501262c881df0092002c1d0805d016e0154041804c80bb000c38288ed173a01743348723077e002c1c280c710f601da02ec3a103be002c03a8055009b1c144768b73183223ac5b080a1023241bc3bf80668093077c00583a100aa024c04c86690f2200b404281650e1223b45b98c1911ea2fac4758bcb159e2e745f9872300ba295c54e8a7914d228544fd8a8714860f1c2d28ac10092326c0c5804c80bb1c2436c88eb17962b3c5b0800b0c3241bc02e82a6805b000c3c8805306e2079401681d5074d02661d0800b01261adc32f866100ea0292049c00300160e1432182eb09d633d430e87910d0a024c0288e09136a095c58683b903e9024e00189a903c60e9a042c91d0005017617b805c8107000c1b882d680f3)) (q (ReplayFast.packedGroup 6 0x14068800d01ee00ec38488f311d62bf45b08acf000205540a68407004a01ec1038bc1052e18a437e80290c3d00060058003000a067c000400d8032000e0058009001a00ec07b80070006033c38588eb1796002406f8015019600cc02a400d802e000e0058009000e00140128023019e000c0aa8125000e0e8400840038016001c00180d1000a009403d80f7040e006c00482a5045a00c40b681cf001a0072001c055001600240038005004a008c067840d004e1a5409286a10005002e0058013000e002400280250079002e0098355000e00240058049002e361a005c013000e002400280251b0e002c00740138026164401a8004802b0014235803104f6088c01c80150036152c45f81770081004e0508005000e007c0c6802d002600940088595004100b61d38031004a08b2010c70511d62d845398a71128228cc77385c316d63fac2038453140a28cc00489eb0e0a23ac56788f315fa41dc5e0820b0c5217cc27780ed0c3d007e00f8007000a0094007401f800e002e00480050a76002c344846b195e00bc01883431b850066002801b00120734021400b808a007c0054011800a0094008800f800a011400d8009007e00842068dbd020e07f41a84007805a001c007802d01b6001400c858d0069006600c800f019203442f680cf000a0e6406a816902aa05343818b59032a23b447988eb0a062bf45b08bc710ce175c3cb4019801e0064016c009001e037c0028055005a00dc38180f711d614ec5e5862f019500de0268004801f1644002800f006b006c1d3827b117e370c1de866704d1005e002853b0012022413d822503aa09146468017083d00b60238088801f003c0168007800a002400d80350826039c0038dc3009500b6002800f0057006c2098134801f003c015802d014100ae0078055074200da007c19b031a003c004800507321c0c2ca88f311d627ac53c8a6f0faa29c45358afd16c22f2c8488867006600aa026c01b0306344c01f4045881e09e4022400380fa000a025c059000501264498002808f1f8c00140459efa000a021cf5f000501067f38002807f3c7c001403984ce000a01acb9f000500c665b8002805f0194001402787c2000a012c8d9000500861b88002803b0c9c001401b87ae000a00bc31d00050046001822d196e0222000c3a70006000413d88bf07be1a0c043400980060044002902f01b6163400440118b2200260018009000a1bcc1d34009800600440028009205e067a008c0050022007400d80090192005c07c88eb0042030407b401b80060e1c1eb81df173e104c7be8d13019a0ca422580dd0366006a004c00300220074002902f0b3a002438188f31a5200141cc8941140a29bc52c8a7319aa19ac2d085a30e923da2010c003070e0f5c206844d019a060a00ec003000a40bc02b806f004200440648003019e0014817808f01aa0414119838707ae045c0ab82df003a00d2010c003000a40bc7d0401d80060f5c43d80688023000c0028399003a004404a8013019e01ec020835f1f06032c096801716ea23ac5b08bcb037900460018005205e0044009801981920064381401d80060014817809500260324385801991d6055c001800507ae0e84000802f1b7a03da009c591001d004600182eb07ae2e7c20987590ecd003e001800507ae000420e400d803a000a002c0050022003c00681a50045003e0018011001a077c002800f00823074075810b0a52032a008c011001a077c007819e802300440188005001e00ea008c00d0022003c3818003183a03ac0ef88eb17960062008c0e30019003e0d2800d800600141aa800d001e008401280111b0e019407c8047004616440224011801e0044002804105c60084381818d00a50046010800d000a00fc008803906aa03a427c861901aa036c0678117002e009c47688eb11ea032c0968b7316c22f2c44e834900c6004c0694039801a00fc012802101a2033c0b4814d07f200e201fc03f004a010c01285910d1201d2021c0030fca01b481c403f80060094010800f001a028407c80470fca01c426d803f16721c0c4768b731832010c08c8c670a4e059a021c00f001a024427c82ed001a03e40508021000a0d5438188ed11d62dcc5b08c191d660fe422683bf1ed219cc08c85a30b9d00fe0278002804b003c0108005004a00f6011806b0b3a0da450240258042003408c80a1001e00141aa8117004a1c0c475805316c22f2c19580370c3203a427c803d01b60354096805d01962bac70384a6807b00140128021001a0464007870300a60d5401b80e90b220eec3658ff11ed20efc03c40378142051409785b50b3a05a2012c00f000a012438188eb16c2028400283551cd20fe45d483a08043003c00280210336008a010c003000a0d5407087f100060034007800506aa02dc07090a5033601040ad80d100060b747ec400f801e010c0108233004a01340cd800d0e0623ac5b088ed16e60134050811920de30645ec81390cba0b3c76640318bea000a012c021000a00940c6803a804b003401080a10466045c8528703023223cc475891916c2063408780db011e052406a814b15d62b74703811309850086001800f014200141aa8d5d176e0fe4010870311d62d8439b86a1004a07545d483a6804b35841a3402180060024006800f014220ac27c8d5d07f20cac119800506aa) (ReplayFast.packedGroup 2 0x30b22000c0008055012d000e07a8001800a000c06d806f000100160d280008007001401580018012002c06f800d00761c2447580f7019e2f2c0008007000600cc00a80ca8007002c00480df001a00ec38488eb179603dc1d080cb025a326a000c0090016037c0678105000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2439673 : (runProg 6 (evenMask 217) (s2439673,get4 s2439673 0) p2439673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h46 h48 h52 h58 h59 h61 h64 h96 h100 h105 h117 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2439673 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3548,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z902,Z4034,Z902,Z902⟩,Z1549,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 Z301 71),Z3719,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1060 6),Z4128,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1715,(R u117 Z2781 117)⟩,⟨⟨Z498,Z3875,Z498,Z498⟩,Z1269,(R u7 Z1974 7),Z3052⟩,⟨⟨(R Z682 u110 110),(R Z3956 u100 100),(R Z682 u110 110),(R Z682 u110 110)⟩,Z1410,(R (R Z2275 u100 100) u112 112),Z3337⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3582,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z935,Z4054,Z935,Z935⟩,Z1572,Z2613⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3767,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1102 70),Z4155,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1760,Z2806⟩,⟨⟨Z533,Z3899,Z533,Z533⟩,(R (R Z1317 u89 89) u122 122),Z2011,(R u46 Z3178 46)⟩,⟨⟨(R u71 Z727 71),Z3976,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1436,(R u48 (R u46 Z2343 46) 48),Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3627,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z974 u52 52),Z4075,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1626 96),Z2678⟩,⟨⟨Z424,Z3813,Z424,Z424⟩,(R u71 Z1146 71),(R (R Z1824 u44 44) u52 52),Z2838⟩,⟨⟨Z586,Z3917,Z586,Z586⟩,(R Z1348 u59 59),(R u121 (R u105 Z2100 105) 121),Z3246⟩,⟨⟨(R u1 Z804 1),Z3994,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1486,Z2395,Z3436⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3658,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1000,(R Z4107 u100 100),Z1000,Z1000⟩,(R Z1661 u41 41),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z463,Z3837,Z463,Z463⟩,Z1196,(R u46 (R u6 Z1920 6) 46),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z628 u69 69),Z3937,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1385,(R (R Z2192 u41 41) u44 44),(R u96 Z3308 96)⟩,⟨⟨Z868,Z4015,Z868,Z868⟩,Z1513,(R Z2433 u112 112),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,Z4039,Z911,Z911⟩,(R Z1555 u32 32),Z2579⟩,⟨⟨(R u71 Z309 71),Z3735,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1069 6),Z4133,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1727,(R u117 Z2785 117)⟩,⟨⟨Z506,Z3879,Z506,Z506⟩,Z1280,Z1979,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z694 7),Z3960,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1414 96),(R u105 Z2320 105),Z3352⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3591,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z945,Z4060,Z945,Z945⟩,Z1578,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u1 Z370 1),Z3776,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1116 7),Z4163,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1772,Z2814⟩,⟨⟨(R Z551 u44 44),Z3903,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1321 u122 122),(R u48 Z2022 48),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z735,Z3980,Z735,Z735⟩,(R Z1450 u61 61),(R u46 Z2354 46),Z3410⟩⟩,⟨⟨⟨Z161,Z3635,Z161,Z161⟩,⟨Z980,Z4080,Z980,Z980⟩,(R u96 Z1633 96),Z2686⟩,⟨⟨Z431,Z3820,Z431,Z431⟩,(R u71 Z1153 71),(R (R Z1876 u5 5) u53 53),(R u117 Z2843 117)⟩,⟨⟨(R Z601 u5 5),Z3921,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1369 u89 89),(R u121 (R u105 Z2107 105) 121),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3998,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1491,Z2401,Z3446⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3670,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1004,(R Z4112 u100 100),Z1004,Z1004⟩,(R u65 Z1679 65),Z2753⟩,⟨⟨Z472,Z3854,Z472,Z472⟩,(R u96 Z1204 96),(R u46 (R u6 Z1925 6) 46),Z2893⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3942,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1395,(R (R Z2196 u41 41) u59 59),Z3319⟩,⟨⟨Z880,(R Z4020 u100 100),Z880,Z880⟩,(R u96 Z1518 96),(R u48 (R u46 Z2450 46) 48),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z921,Z4045,Z921,Z921⟩,(R u96 Z1563 96),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z313 71),Z3749,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1076 6),Z4138,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1743 u100 100),Z2790⟩,⟨⟨Z519,Z3883,Z519,Z519⟩,Z1290,(R u71 Z1994 71),Z3097⟩,⟨⟨(R u7 Z703 7),Z3966,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1418 96),(R u48 (R u46 Z2332 46) 48),Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3598,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z950,(R Z4065 u100 100),Z950,Z950⟩,(R u96 Z1615 96),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z385 1),Z3783,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1124 7),Z4167,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1796 u100 100),(R Z2829 u53 53)⟩,⟨⟨Z564,Z3907,Z564,Z564⟩,Z1333,Z2034,Z3211⟩,⟨⟨(R Z760 u32 32),Z3984,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1462,(R u48 Z2385 48),Z3417⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3644,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z986,Z4086,Z986,Z986⟩,(R u96 Z1637 96),(R Z2696 u100 100)⟩,⟨⟨Z440,Z3825,Z440,Z440⟩,Z1163,(R u117 Z1886 117),(R u117 Z2847 117)⟩,⟨⟨Z612,Z3927,Z612,Z612⟩,(R Z1373 u123 123),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3292⟩,⟨⟨Z847,Z4004,Z847,Z847⟩,(R Z1503 u32 32),Z2422,Z3472⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3707,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4117,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1695,Z2767⟩,⟨⟨Z480,Z3861,Z480,Z480⟩,(R u57 Z1223 57),(R u70 Z1944 70),Z2906⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3946,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R u96 Z1402 96),(R Z2221 u123 123),Z3323⟩,⟨⟨Z889,Z4025,Z889,Z889⟩,(R u96 Z1523 96),(R u57 Z2497 57),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3577,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z928,Z4049,Z928,Z928⟩,(R u96 Z1567 96),Z2594⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3760,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),Z4150,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1749,Z2794⟩,⟨⟨Z528,Z3895,Z528,Z528⟩,(R Z1294 u58 58),(R u71 Z2002 71),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z717 71),Z3972,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,(R u46 Z2339 46),Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3610,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z957,Z4070,Z957,Z957⟩,(R u96 Z1620 96),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3789,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u7 Z1130 7),Z1812,(R u117 Z2834 117)⟩,⟨⟨Z577,Z3911,Z577,Z577⟩,(R Z1344 u59 59),(R (R Z2063 u100 100) u112 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z792,Z3988,Z792,Z792⟩,(R Z1478 u125 125),(R u48 Z2390 48),Z3427⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3652,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z993,(R Z4102 u100 100),Z993,Z993⟩,(R u1 Z1644 1),(R u117 Z2729 117)⟩,⟨⟨Z453,Z3829,Z453,Z453⟩,(R Z1184 u32 32),(R Z1900 u69 69),Z2859⟩,⟨⟨Z619,Z3933,Z619,Z619⟩,Z1378,(R (R Z2169 u110 110) u122 122),(R u96 Z3299 96)⟩,⟨⟨Z858,Z4011,Z858,Z858⟩,(R u96 Z1509 96),(R Z2429 u112 112),Z3495⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3713,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u117 Z1045 117),Z4122,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1704,(R Z2776 u53 53)⟩,⟨⟨Z490,Z3866,Z490,Z490⟩,(R u57 Z1231 57),Z1958,Z2910⟩,⟨⟨(R u70 Z667 70),Z3950,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1406 96),Z2265,Z3328⟩,⟨⟨Z897,Z4030,Z897,Z897⟩,Z1534,Z2541,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z903,(R Z4036 u100 100),Z903,Z903⟩,Z1550,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 Z302 71),Z3721,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1063 6),Z4129,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1716,(R u117 Z2782 117)⟩,⟨⟨Z500,Z3876,Z500,Z500⟩,Z1271,(R u7 Z1976 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z686,Z3957,Z686,Z686⟩,Z1411,Z2276,Z3339⟩⟩,⟨⟨⟨Z35,Z3585,Z35,Z35⟩,⟨Z937,Z4056,Z937,Z937⟩,Z1573,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3769,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1103 70),Z4156,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1763,Z2811⟩,⟨⟨Z538,Z3900,Z538,Z538⟩,(R (R Z1318 u89 89) u122 122),(R u48 Z2016 48),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z729 71),Z3977,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1440,(R u48 (R u46 Z2345 46) 48),Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3629,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z975 u52 52),Z4076,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1627 96),Z2680⟩,⟨⟨Z425,Z3816,Z425,Z425⟩,(R u71 Z1148 71),(R (R Z1825 u44 44) u52 52),Z2839⟩,⟨⟨Z590,Z3918,Z590,Z590⟩,Z1353,(R u121 (R u105 Z2102 105) 121),Z3247⟩,⟨⟨(R u1 Z806 1),Z3995,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1487,Z2396,Z3437⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3663,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1001,(R Z4109 u100 100),Z1001,Z1001⟩,(R u65 Z1670 65),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z466,Z3839,Z466,Z466⟩,(R u96 Z1198 96),(R u6 Z1921 6),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z632 u69 69),Z3938,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1389,(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z3311 u112 112)⟩,⟨⟨Z873,Z4016,Z873,Z873⟩,Z1514,(R u48 (R u46 Z2437 46) 48),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z913,Z4041,Z913,Z913⟩,(R Z1558 u32 32),Z2580⟩,⟨⟨(R u71 Z310 71),Z3737,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1071 6),Z4134,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1736,(R u117 Z2786 117)⟩,⟨⟨Z510,Z3880,Z510,Z510⟩,Z1281,(R u71 Z1988 71),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z695 7),Z3961,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1415,(R (R Z2326 u110 110) u125 125),Z3353⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3593,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z947,Z4061,Z947,Z947⟩,Z1579,(R Z2620 u59 59)⟩,⟨⟨(R u1 Z373 1),Z3778,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1118 7),Z4164,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1786,Z2815⟩,⟨⟨(R Z552 u44 44),Z3904,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1322,Z2023,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z739,Z3981,Z739,Z739⟩,(R Z1451 u61 61),Z2382,Z3412⟩⟩,⟨⟨⟨Z162,Z3639,Z162,Z162⟩,⟨Z981,Z4081,Z981,Z981⟩,(R u96 Z1634 96),Z2688⟩,⟨⟨Z433,Z3821,Z433,Z433⟩,(R u71 Z1155 71),(R (R Z1877 u5 5) u53 53),(R u117 Z2844 117)⟩,⟨⟨(R Z602 u5 5),Z3922,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1370 u89 89) u123 123),(R u121 (R u105 Z2109 105) 121),(R Z3261 u125 125)⟩,⟨⟨(R u65 Z830 65),Z4001,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1499,Z2419,Z3469⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3680,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1006,Z4113,Z1006,Z1006⟩,(R u105 (R u65 Z1681 65) 105),Z2764⟩,⟨⟨Z474,Z3858,Z474,Z474⟩,(R u96 Z1207 96),(R u70 Z1935 70),Z2896⟩,⟨⟨(R u6 Z647 6),Z3943,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1396 u32 32),(R u105 Z2200 105),Z3320⟩,⟨⟨Z882,Z4021,Z882,Z882⟩,(R u96 Z1519 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,Z4046,Z922,Z922⟩,(R u96 Z1564 96),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3756,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1077 6),Z4139,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1744,Z2791⟩,⟨⟨Z522,Z3884,Z522,Z522⟩,(R Z1291 u58 58),(R u71 Z1997 71),Z3098⟩,⟨⟨(R u7 Z704 7),Z3967,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1419 96),(R u48 (R u46 Z2333 46) 48),Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3599,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,Z4066,Z951,Z951⟩,(R u96 Z1616 96),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z391 u41 41),Z3784,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u7 Z1126 7),Z1800,(R Z2830 u53 53)⟩,⟨⟨Z574,Z3908,Z574,Z574⟩,Z1334,Z2040,Z3231⟩,⟨⟨(R u96 Z771 96),Z3985,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1468,(R u48 Z2387 48),Z3422⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3645,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z988,Z4087,Z988,Z988⟩,(R u96 Z1638 96),(R Z2697 u100 100)⟩,⟨⟨Z442,Z3826,Z442,Z442⟩,Z1167,(R u117 Z1890 117),Z2849⟩,⟨⟨Z613,Z3928,Z613,Z613⟩,(R (R Z1374 u89 89) u123 123),(R u105 Z2145 105),(R u96 Z3294 96)⟩,⟨⟨Z849,Z4008,Z849,Z849⟩,(R Z1504 u32 32),Z2424,Z3473⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3708,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u117 Z1037 117),Z4119,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1696,Z2768⟩,⟨⟨Z481,Z3862,Z481,Z481⟩,(R u57 Z1225 57),(R u70 Z1947 70),Z2907⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3947,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1403,Z2252,Z3324⟩,⟨⟨Z892,Z4026,Z892,Z892⟩,Z1525,(R u57 Z2502 57),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3578,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z929,(R Z4051 u100 100),Z929,Z929⟩,(R u96 Z1569 96),Z2606⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3761,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),Z4151,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1751,Z2796⟩,⟨⟨Z529,Z3896,Z529,Z529⟩,(R Z1295 u58 58),(R u71 Z2003 71),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z721 71),Z3973,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1429,(R u48 (R u46 Z2340 46) 48),Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3611,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z962,Z4071,Z962,Z962⟩,(R u96 Z1621 96),Z2674⟩,⟨⟨(R u65 Z405 65),Z3791,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1139 71),(R (R Z1820 u44 44) u52 52),(R u117 Z2835 117)⟩,⟨⟨Z578,Z3912,Z578,Z578⟩,(R Z1345 u59 59),(R u121 (R u105 Z2093 105) 121),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z795 1),(R Z3991 u100 100),(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1479 u89 89) u125 125),(R u48 Z2392 48),Z3432⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3653,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z995,(R Z4103 u100 100),Z995,Z995⟩,(R u1 Z1650 1),(R u117 Z2730 117)⟩,⟨⟨Z457,Z3830,Z457,Z457⟩,(R Z1187 u32 32),Z1905,Z2875⟩,⟨⟨Z622,Z3934,Z622,Z622⟩,Z1379,Z2170,Z3301⟩,⟨⟨Z860,Z4012,Z860,Z860⟩,(R u96 Z1510 96),(R Z2430 u112 112),Z3498⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3715,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u117 Z1048 117),Z4123,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1705,(R Z2777 u53 53)⟩,⟨⟨Z493,Z3868,Z493,Z493⟩,(R u57 Z1232 57),(R u7 Z1965 7),Z2911⟩,⟨⟨(R u70 Z670 70),Z3951,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1407 96),(R (R Z2270 u100 100) u112 112),Z3331⟩,⟨⟨Z898,Z4031,Z898,Z898⟩,Z1545,Z2548,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3551,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z905,Z4037,Z905,Z905⟩,Z1552,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 Z303 71),Z3722,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1065 6),Z4130,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1718,(R u117 Z2783 117)⟩,⟨⟨Z503,Z3877,Z503,Z503⟩,Z1274,(R u7 Z1977 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z688 7),Z3958,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1412 96),(R (R Z2302 u41 41) u61 61),Z3341⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3586,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z939,Z4057,Z939,Z939⟩,Z1575,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3773,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z4157,Z1110,Z1110⟩,Z1768,Z2812⟩,⟨⟨Z541,Z3901,Z541,Z541⟩,(R (R Z1319 u89 89) u122 122),Z2017,Z3199⟩,⟨⟨(R u71 Z730 71),Z3978,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1442,(R u46 Z2346 46),Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3632,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z976 u52 52),(R Z4078 u100 100),(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1628 96),Z2682⟩,⟨⟨Z427,Z3817,Z427,Z427⟩,(R u71 Z1150 71),Z1852,Z2840⟩,⟨⟨Z596,Z3919,Z596,Z596⟩,Z1356,(R u121 (R u105 Z2104 105) 121),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u1 Z811 1),Z3996,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1488,Z2398,Z3441⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3665,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1002,(R Z4110 u100 100),Z1002,Z1002⟩,(R u65 Z1673 65),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z468,Z3840,Z468,Z468⟩,(R u96 Z1200 96),(R u46 (R u6 Z1923 6) 46),Z2890⟩,⟨⟨Z633,Z3940,Z633,Z633⟩,Z1390,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3317⟩,⟨⟨Z875,Z4017,Z875,Z875⟩,Z1516,(R u48 (R u46 Z2439 46) 48),Z3508⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3568,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z916,Z4042,Z916,Z916⟩,(R u96 Z1561 96),Z2583⟩,⟨⟨(R u71 Z311 71),Z3742,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1073 6),Z4136,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1741 u100 100),(R u117 Z2787 117)⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,Z1283,(R u71 Z1991 71),Z3095⟩,⟨⟨(R u7 Z697 7),Z3962,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1416,(R u48 (R u46 Z2330 46) 48),Z3357⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3595,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z948,Z4062,Z948,Z948⟩,Z1586,Z2627⟩,⟨⟨(R u1 Z379 1),Z3780,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1120 7),Z4165,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1789,Z2823⟩,⟨⟨(R Z553 u44 44),Z3905,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1327,(R u48 Z2025 48),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u48 Z746 48),Z3982,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1453 u61 61),(R u48 Z2383 48),Z3413⟩⟩,⟨⟨⟨Z163,Z3641,Z163,Z163⟩,⟨Z982,Z4083,Z982,Z982⟩,(R u96 Z1635 96),Z2691⟩,⟨⟨Z434,Z3823,Z434,Z434⟩,(R u71 Z1156 71),(R u117 Z1881 117),(R u117 Z2845 117)⟩,⟨⟨Z609,Z3925,Z609,Z609⟩,(R (R Z1371 u89 89) u123 123),(R u105 Z2112 105),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4002,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1500,Z2420,Z3470⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3689,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1009,Z4114,Z1009,Z1009⟩,(R u105 (R u65 Z1684 65) 105),Z2765⟩,⟨⟨Z477,Z3859,Z477,Z477⟩,Z1212,(R u70 Z1938 70),Z2897⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3944,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R Z1398 u32 32),(R u105 Z2209 105),Z3321⟩,⟨⟨Z884,Z4022,Z884,Z884⟩,(R u96 Z1520 96),(R u57 Z2490 57),Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,Z4047,Z924,Z924⟩,(R u96 Z1565 96),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z315,Z3758,Z315,Z315⟩,⟨(R u70 Z1086 70),Z4147,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,Z2792⟩,⟨⟨Z526,Z3885,Z526,Z526⟩,(R Z1292 u58 58),(R u71 Z1999 71),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u7 Z706 7),Z3968,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1420 96),(R u46 Z2335 46),Z3376⟩⟩,⟨⟨⟨Z88,Z3602,Z88,Z88⟩,⟨Z952,Z4067,Z952,Z952⟩,(R u96 Z1617 96),(R Z2643 u113 113)⟩,⟨⟨(R u65 Z396 65),Z3786,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1127 7),Z1803,(R Z2832 u53 53)⟩,⟨⟨Z575,Z3909,Z575,Z575⟩,Z1336,(R (R Z2059 u100 100) u112 112),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u96 Z777 96),Z3986,(R u96 Z777 96),(R u96 Z777 96)⟩,(R (R Z1476 u89 89) u125 125),(R u48 Z2388 48),Z3424⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3647,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z990,Z4088,Z990,Z990⟩,(R u96 Z1639 96),(R Z2698 u100 100)⟩,⟨⟨Z443,Z3827,Z443,Z443⟩,Z1170,(R u117 Z1892 117),Z2850⟩,⟨⟨Z616,Z3931,Z616,Z616⟩,Z1375,(R u105 Z2147 105),Z3295⟩,⟨⟨Z854,Z4009,Z854,Z854⟩,(R Z1505 u32 32),Z2425,Z3489⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3710,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u117 Z1039 117),Z4120,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1699,Z2770⟩,⟨⟨Z484,Z3863,Z484,Z484⟩,(R u57 Z1226 57),(R u70 Z1950 70),Z2908⟩,⟨⟨(R u70 Z661 70),Z3948,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1404,Z2253,Z3325⟩,⟨⟨Z894,Z4028,Z894,Z894⟩,Z1526,(R u57 Z2503 57),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3579,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z931,Z4052,Z931,Z931⟩,(R u96 Z1570 96),Z2607⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3762,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1099 70),Z4152,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1752,Z2797⟩,⟨⟨Z530,Z3897,Z530,Z530⟩,Z1306,(R u71 Z2004 71),(R Z3104 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3974,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1431,(R u48 (R u46 Z2341 46) 48),Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3613,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z972,Z4073,Z972,Z972⟩,(R u96 Z1622 96),Z2675⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3792,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u71 Z1142 71),(R Z1822 u52 52),(R u117 Z2836 117)⟩,⟨⟨Z579,(R Z3915 u100 100),Z579,Z579⟩,(R Z1346 u59 59),(R u121 (R u105 Z2096 105) 121),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u1 Z798 1),(R Z3992 u100 100),(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1480 u89 89) u125 125),Z2393,Z3433⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3654,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,(R Z4104 u100 100),Z998,Z998⟩,(R u1 Z1653 1),(R u117 Z2736 117)⟩,⟨⟨Z459,Z3833,Z459,Z459⟩,(R Z1189 u32 32),(R u46 (R u6 Z1914 6) 46),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z625,Z3935,Z625,Z625⟩,Z1383,Z2188,(R u96 Z3303 96)⟩,⟨⟨Z863,Z4013,Z863,Z863⟩,(R u96 Z1511 96),(R Z2431 u112 112),Z3500⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3716,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1051 u69 69),Z4125,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1707,(R Z2778 u53 53)⟩,⟨⟨Z495,Z3873,Z495,Z495⟩,(R u57 Z1234 57),(R u7 Z1967 7),(R u57 Z2927 57)⟩,⟨⟨(R u70 Z673 70),Z3952,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1408 96),(R (R Z2271 u100 100) u112 112),Z3333⟩,⟨⟨Z899,Z4032,Z899,Z899⟩,Z1546,Z2551,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3563,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z907,Z4038,Z907,Z907⟩,Z1553,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 Z308 71),Z3724,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1067 6),Z4131,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1725,(R u117 Z2784 117)⟩,⟨⟨Z504,Z3878,Z504,Z504⟩,Z1277,(R u7 Z1978 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z691 7),Z3959,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1413 96),(R u105 Z2313 105),Z3351⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3589,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z942,Z4059,Z942,Z942⟩,Z1576,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z368,Z3775,Z368,Z368⟩,⟨(R u7 Z1113 7),Z4162,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1769,Z2813⟩,⟨⟨(R Z550 u44 44),Z3902,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1320 u89 89) u122 122),(R u48 Z2019 48),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u71 Z732 71),Z3979,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1445,(R u46 Z2348 46),Z3401⟩⟩,⟨⟨⟨Z141,Z3633,Z141,Z141⟩,⟨(R Z977 u52 52),Z4079,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1629 96),Z2684⟩,⟨⟨Z428,Z3818,Z428,Z428⟩,(R u71 Z1152 71),(R (R Z1875 u5 5) u53 53),Z2841⟩,⟨⟨Z599,Z3920,Z599,Z599⟩,Z1365,(R u121 (R u105 Z2106 105) 121),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u65 Z821 65),Z3997,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1490,Z2399,Z3443⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3666,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1003,(R Z4111 u100 100),Z1003,Z1003⟩,(R u105 (R u65 Z1675 65) 105),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z469,Z3841,Z469,Z469⟩,Z1202,(R u6 Z1924 6),Z2892⟩,⟨⟨(R u6 Z641 6),Z3941,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1391,(R (R Z2195 u44 44) u59 59),Z3318⟩,⟨⟨Z878,Z4018,Z878,Z878⟩,Z1517,(R u48 Z2444 48),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z919,Z4044,Z919,Z919⟩,(R u96 Z1562 96),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z312 71),Z3746,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1074 6),Z4137,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1742 u100 100),(R u117 Z2788 117)⟩,⟨⟨Z516,Z3882,Z516,Z516⟩,Z1286,(R u71 Z1993 71),Z3096⟩,⟨⟨(R u7 Z700 7),Z3965,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1417,(R u48 (R u46 Z2331 46) 48),Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3596,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z949,Z4063,Z949,Z949⟩,(R u96 Z1614 96),Z2630⟩,⟨⟨(R u1 Z382 1),Z3782,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1122 7),Z4166,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1794 u100 100),Z2824⟩,⟨⟨Z560,Z3906,Z560,Z560⟩,Z1330,(R u48 Z2028 48),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u48 Z752 48),Z3983,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1454 u61 61),(R u48 Z2384 48),Z3415⟩⟩,⟨⟨⟨Z164,Z3642,Z164,Z164⟩,⟨Z984,Z4084,Z984,Z984⟩,(R u96 Z1636 96),(R Z2694 u100 100)⟩,⟨⟨Z437,Z3824,Z437,Z437⟩,Z1158,(R u117 Z1884 117),(R u117 Z2846 117)⟩,⟨⟨Z610,Z3926,Z610,Z610⟩,(R (R Z1372 u89 89) u123 123),Z2117,Z3291⟩,⟨⟨Z845,Z4003,Z845,Z845⟩,(R Z1502 u32 32),Z2421,Z3471⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3696,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z4116,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1693,Z2766⟩,⟨⟨Z478,Z3860,Z478,Z478⟩,(R u57 Z1220 57),(R u70 Z1941 70),Z2898⟩,⟨⟨(R u6 Z650 6),Z3945,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1400 u32 32),Z2214,Z3322⟩,⟨⟨Z886,Z4023,Z886,Z886⟩,(R u96 Z1522 96),(R u57 Z2496 57),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,Z4048,Z926,Z926⟩,(R u96 Z1566 96),(R Z2593 u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3759,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),Z4149,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1748,Z2793⟩,⟨⟨Z527,Z3886,Z527,Z527⟩,(R Z1293 u58 58),(R u71 Z2000 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z714 71),Z3971,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,(R u46 Z2337 46),Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3603,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z953,Z4068,Z953,Z953⟩,(R u96 Z1618 96),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u65 Z399 65),Z3787,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1129 7),Z1806,(R u117 Z2833 117)⟩,⟨⟨Z576,Z3910,Z576,Z576⟩,Z1339,(R (R Z2062 u100 100) u112 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z787 u112 112),Z3987,(R Z787 u112 112),(R Z787 u112 112)⟩,(R (R Z1477 u89 89) u125 125),(R u48 Z2389 48),Z3425⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3651,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z992,Z4089,Z992,Z992⟩,Z1640,(R Z2699 u100 100)⟩,⟨⟨Z450,Z3828,Z450,Z450⟩,Z1176,(R u117 Z1895 117),Z2857⟩,⟨⟨Z618,Z3932,Z618,Z618⟩,Z1377,Z2158,(R u96 Z3297 96)⟩,⟨⟨Z856,Z4010,Z856,Z856⟩,(R u96 Z1508 96),Z2427,Z3491⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3712,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u117 Z1043 117),Z4121,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1701,Z2771⟩,⟨⟨Z487,Z3864,Z487,Z487⟩,(R u57 Z1229 57),(R Z1952 u110 110),Z2909⟩,⟨⟨(R u70 Z664 70),Z3949,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1405,Z2259,Z3327⟩,⟨⟨Z896,Z4029,Z896,Z896⟩,Z1532,(R Z2511 u53 53),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3581,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z933,Z4053,Z933,Z933⟩,Z1571,Z2610⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3763,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1100 70),Z4154,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1754,Z2805⟩,⟨⟨Z532,Z3898,Z532,Z532⟩,(R Z1316 u89 89),Z2005,Z3158⟩,⟨⟨(R u71 Z726 71),Z3975,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1434,(R u48 (R u46 Z2342 46) 48),Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3620,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z973 u52 52),Z4074,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1623 96),Z2677⟩,⟨⟨Z421,Z3811,Z421,Z421⟩,(R u71 Z1144 71),(R (R Z1823 u44 44) u52 52),Z2837⟩,⟨⟨Z580,(R Z3916 u100 100),Z580,Z580⟩,(R Z1347 u59 59),(R u121 (R u105 Z2098 105) 121),Z3245⟩,⟨⟨(R u1 Z802 1),Z3993,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1481,Z2394,Z3434⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3656,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z999,(R Z4106 u100 100),Z999,Z999⟩,(R u1 Z1656 1),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨Z460,Z3835,Z460,Z460⟩,(R u96 Z1194 96),(R u6 Z1918 6),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z627 u69 69),Z3936,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1384,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u96 Z3305 96)⟩,⟨⟨Z866,Z4014,Z866,Z866⟩,Z1512,(R Z2432 u112 112),Z3501⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3718,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1057,Z4126,Z1057,Z1057⟩,Z1710,(R u117 Z2780 117)⟩,⟨⟨Z496,Z3874,Z496,Z496⟩,(R u57 Z1235 57),(R u7 Z1968 7),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z676 70),(R Z3955 u100 100),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1409,(R (R Z2274 u100 100) u112 112),Z3335⟩,⟨⟨Z900,Z4033,Z900,Z900⟩,Z1547,Z2560,Z3547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2439673 ok2439673)
