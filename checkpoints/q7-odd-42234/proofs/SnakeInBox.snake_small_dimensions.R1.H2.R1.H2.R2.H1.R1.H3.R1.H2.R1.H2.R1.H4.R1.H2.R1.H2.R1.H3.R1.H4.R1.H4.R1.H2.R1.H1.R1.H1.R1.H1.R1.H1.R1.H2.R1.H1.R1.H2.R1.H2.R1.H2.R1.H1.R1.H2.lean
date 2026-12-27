import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2314427 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424537) (lf 155653) (lf 155653)) (node (lf 3020234789) (lf 119856968712216) (lf 3020234789) (lf 3020234789)) (lf 1613893) (lf 59930430971941)) (node (node (lf 1695879) (lf 3522881) (lf 1695879) (lf 1695879)) (lf 1342104577880981547) (lf 14698504387) (lf 136905372803241)) (node (node (lf 100615582834835) (lf 3195245) (lf 100615582834835) (lf 100615582834835)) (lf 797232803100295312) (lf 14295916691) (lf 62129856946257)) (node (node (lf 12684861595) (lf 15435874309) (lf 12684861595) (lf 12684861595)) (lf 499771) (lf 12765696389844702937114) (lf 141304224522429))) (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 102266795671606) (lf 56627600613411) (lf 56627600613411)) (lf 8412670172895966150788) (lf 1892455)) (node (node (lf 1812111379) (lf 3244363) (lf 1812111379) (lf 1812111379)) (lf 4094009381) (lf 15906513101) (lf 62129722662957)) (node (node (lf 13745439023113) (lf 3473779) (lf 13745439023113) (lf 13745439023113)) (lf 34638307581975) (lf 121510330785941) (lf 141303419363561)) (node (node (lf 6375596059) (lf 12214919222) (lf 6375596059) (lf 6375596059)) (lf 139100906021037) (lf 999919527894007962) (lf 17249050865))) (node (node (node (lf 1368199) (lf 3260715) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 138550948364346) (lf 100617059360931) (lf 100617059360931)) (lf 127008023109831) (lf 1071984270166769830)) (node (node (lf 1220629) (lf 3424599) (lf 1220629) (lf 1220629)) (lf 3288719403) (lf 14027448519) (lf 16980484269)) (node (node (lf 7969822190145161560200) (lf 3309947) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855784546461073558) (lf 1540282755446358086) (lf 811091)) (node (node (lf 1318945) (lf 16644104312) (lf 1318945) (lf 1318945)) (lf 12819325111) (lf 6376087583) (lf 3449251))) (node (node (node (lf 1417349) (lf 3473719) (lf 1417349) (lf 1417349)) (node (lf 101716168335525) (lf 131956025983066) (lf 101716168335525) (lf 101716168335525)) (lf 1044953874766020804) (lf 136904835916005)) (node (node (lf 954846693886673028) (lf 3514795) (lf 954846693886673028) (lf 954846693886673028)) (lf 12819226791) (lf 16174948557) (lf 16175194319)) (node (node (lf 120409073901723) (lf 10200743941) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559987) (lf 14564384981) (lf 140754200232120)) (node (node (lf 6644097059) (lf 14630920282) (lf 6644097059) (lf 6644097059)) (lf 4765294659) (lf 23623090208) (lf 3244303)))) (node (node (node (node (lf 548899) (lf 3195163) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 136349643374616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55531042086981) (lf 13134568226422340206628)) (node (node (lf 927837191354318982) (lf 3457347) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550774955) (lf 5167996997) (lf 16040960203)) (node (node (lf 118209782161559) (lf 3309935) (lf 118209782161559) (lf 118209782161559)) (lf 12282388643) (lf 14698569923) (lf 62129722695729)) (node (node (lf 14832378013) (lf 16643981317) (lf 14832378013) (lf 14832378013)) (lf 4094124077) (lf 122610379350219) (lf 139104060407996))) (node (node (node (lf 565253) (lf 3227943) (lf 565253) (lf 565253)) (node (lf 30239724199971) (lf 125356540198966) (lf 30239724199971) (lf 30239724199971)) (lf 56630687883331) (lf 61029808365607)) (node (node (lf 5570256915) (lf 3211601) (lf 5570256915) (lf 5570256915)) (lf 11879686315) (lf 8707854109071898132676) (lf 68726792429613)) (node (node (lf 1261025489527668744) (lf 3375481) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 170427993604118) (lf 121510330671253) (lf 141303419347153)) (node (node (lf 86441664369572614550798358) (lf 14228185172) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 138551150198940) (lf 139103053766861) (lf 3162371))) (node (node (node (lf 9740061023700435124228) (lf 3178801) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6715398561535624495238) (lf 126458065109076) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13356277897) (lf 62129454243941)) (node (node (lf 46731190509587) (lf 3359067) (lf 46731190509587) (lf 46731190509587)) (lf 4228243499) (lf 14966972619) (lf 139104396091597)) (node (node (lf 50031738740763) (lf 3416479) (lf 50031738740763) (lf 50031738740763)) (lf 136901614182553) (lf 12617996332616565440534) (lf 2039929)) (node (node (lf 2214830105) (lf 10201735192) (lf 2214830105) (lf 2214830105)) (lf 12819292319) (lf 52232909938719) (lf 3383707))) (node (node (node (lf 1679533) (lf 3391803) (lf 1679533) (lf 1679533)) (node (lf 101716168319113) (lf 131956697071716) (lf 101716168319113) (lf 101716168319113)) (lf 1044953874766020744) (lf 16175145191)) (node (node (lf 47830433718291) (lf 3391845) (lf 47830433718291) (lf 47830433718291)) (lf 1450033) (lf 6107603027) (lf 132507192058031)) (node (node (lf 981886983818403986) (lf 12214255621) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916399648923) (lf 14564384921) (lf 8389615707)) (node (node (lf 11476967587) (lf 15436226662) (lf 11476967587) (lf 11476967587)) (lf 5033746499) (lf 6913040483) (lf 3522835)))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 116559507521576) (lf 125905692598437) (lf 125905692598437)) (lf 14295802051) (lf 130307766132933)) (node (node (lf 401425) (lf 3227973) (lf 401425) (lf 401425)) (lf 837765199746654370) (lf 7315497029) (lf 15973843146)) (node (node (lf 118209782210711) (lf 3441009) (lf 118209782210711) (lf 118209782210711)) (lf 837769598262853778) (lf 46734814781461) (lf 13577312605488510992432)) (node (node (lf 8117414157133615939732) (lf 1187847) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860061) (lf 121510733373595) (lf 17248805055))) (node (node (node (lf 1613957) (lf 3408169) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 138550679928886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14430036163) (lf 13208364209916567371814)) (node (node (lf 12013707411) (lf 3375445) (lf 12013707411) (lf 12013707411)) (lf 11879686309) (lf 6376005711) (lf 16175177957)) (node (node (lf 119309428007063) (lf 3473785) (lf 119309428007063) (lf 119309428007063)) (lf 101717107957911) (lf 972894631594852500) (lf 9445818464107210014928)) (node (node (lf 14966595743) (lf 14630838362) (lf 14966595743) (lf 14966595743)) (lf 4228341807) (lf 1135028616763703500) (lf 3227907))) (node (node (node (lf 368657) (lf 3391797) (lf 368657) (lf 368657)) (node (lf 8486322024707295297670) (lf 119861129461846) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15637995657) (lf 62129454243881)) (node (node (lf 5704458261) (lf 3277151) (lf 5704458261) (lf 5704458261)) (lf 91277957943850287122169894) (lf 16040845519) (lf 9298240007367613317292)) (node (node (lf 10404369013426501156891) (lf 3539325) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136351858360472) (lf 122609976631447) (lf 25233924200)) (node (node (lf 88521290514576) (lf 12215001142) (lf 88521290514576) (lf 88521290514576)) (lf 4228259873) (lf 122610245099679) (lf 3178765))) (node (node (node (lf 647185) (lf 3277119) (lf 647185) (lf 647185)) (node (lf 8560118009301034123428) (lf 136354877866086) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1486230763086635074) (lf 15638257833)) (node (node (lf 30238650327059) (lf 3539301) (lf 30238650327059) (lf 30238650327059)) (lf 3288703017) (lf 5839151171) (lf 16040911055)) (node (node (lf 1946378261) (lf 14227767301) (lf 1946378261) (lf 1946378261)) (lf 105015911211163) (lf 136903762026649) (lf 2072701)) (node (node (lf 12013887651) (lf 16644186232) (lf 12013887651) (lf 12013887651)) (lf 97322144410151951708749891) (lf 6913024035) (lf 3277077)))) (node (node (node (node (lf 1335443) (lf 3457315) (lf 1335443) (lf 1335443)) (node (lf 1026915284316102788) (lf 126455112319016) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 14295867589) (lf 129757943210148)) (node (node (lf 1450129) (lf 3227975) (lf 1450129) (lf 1450129)) (lf 7315234859) (lf 14832738507) (lf 15973564586)) (node (node (lf 7896026205551489900678) (lf 3539313) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 20669825044) (lf 1531270608053633044) (lf 132507192107241)) (node (node (lf 4228128799) (lf 10201653272) (lf 4228128799) (lf 4228128799)) (lf 8389107757) (lf 999920078253867210) (lf 17181687998))) (node (node (node (lf 319495) (lf 3522857) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 125356808634426) (lf 127004935774371) (lf 127004935774371)) (lf 15503909063) (lf 13208364209366475784230)) (node (node (lf 14161207443) (lf 3490133) (lf 14161207443) (lf 14161207443)) (lf 15906218149) (lf 6375989319) (lf 16980484325)) (node (node (lf 7969714099905612644488) (lf 3187075) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855785096552530086) (lf 52232641470535) (lf 9445818464106941382832)) (node (node (lf 12819095703) (lf 15436144742) (lf 12819095703) (lf 12819095703)) (lf 34638576148527) (lf 1135028616360984732) (lf 3293443))) (node (node (node (lf 1286289) (lf 3522869) (lf 1286289) (lf 1286289)) (node (lf 10920940892388331929636) (lf 136353804124246) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 15638143173) (lf 66527500738601)) (node (node (lf 117108257235091) (lf 3408225) (lf 117108257235091) (lf 117108257235091)) (lf 16040468655) (lf 7583965263) (lf 1648379043718479918)) (node (node (lf 120407060603027) (lf 1106053) (lf 120407060603027) (lf 120407060603027)) (lf 11584834534455803985946) (lf 999917878962176150) (lf 141303956054201)) (node (node (lf 2617548835) (lf 14228267092) (lf 2617548835) (lf 2617548835)) (lf 1441185969645944864) (lf 14967038111) (lf 3293453))) (node (node (node (lf 1433745) (lf 3408193) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 138555109113976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14698520779) (lf 16712016101)) (node (node (lf 84022336846697872777953286) (lf 3457383) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 97318524526761) (lf 102157552558725185994768402) (lf 16040911055)) (node (node (lf 4093878293) (lf 14630469637) (lf 4093878293) (lf 4093878293)) (lf 855787295844155546) (lf 52232909905947) (lf 1711436586065690684)) (node (node (lf 55528088969251) (lf 100065759117336) (lf 55528088969251) (lf 55528088969251)) (lf 13624729795) (lf 57731139264549) (lf 3277079))))) (node (node (node (node (node (lf 286725) (lf 3490073) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 125354526933016) (lf 55528357437477) (lf 55528357437477)) (lf 46734412128323) (lf 57731139018789)) (node (node (lf 1433759) (lf 3547567) (lf 1433759) (lf 1433759)) (lf 11745468587) (lf 981897982156300482) (lf 16175145129)) (node (node (lf 118207768879251) (lf 3309933) (lf 118207768879251) (lf 118207768879251)) (lf 1080961229026328720) (lf 14698602707) (lf 62129856946225)) (node (node (lf 14832345243) (lf 15436128358) (lf 14832345243) (lf 14832345243)) (lf 4094124077) (lf 12765696388194831515674) (lf 140754468831452))) (node (node (node (lf 73733) (lf 3309861) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 116560447045686) (lf 30239724216359) (lf 30239724216359)) (lf 1630279) (lf 57731273482279)) (node (node (lf 5570207763) (lf 3293515) (lf 5570207763) (lf 5570207763)) (lf 7315234853) (lf 14832738501) (lf 68727060930637)) (node (node (lf 1261025489527685140) (lf 3506547) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1396149973036613654) (lf 121510599237829) (lf 132507192074449)) (node (node (lf 4228112407) (lf 12482723847) (lf 4228112407) (lf 4228112407)) (lf 139100906021021) (lf 121510733455565) (lf 17249018097))) (node (node (node (lf 1630343) (lf 3309867) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 117661971955796) (lf 127005338427555) (lf 127005338427555)) (lf 8486466157489704943750) (lf 127558852591782)) (node (node (lf 1677893651) (lf 3473751) (lf 1677893651) (lf 1677893651)) (lf 3288719399) (lf 14966989007) (lf 139104396091621)) (node (node (lf 1269787) (lf 3342715) (lf 1269787) (lf 1269787)) (lf 101717107875993) (lf 1540282755446358038) (lf 203417839222866)) (node (node (lf 2214846489) (lf 16912449543) (lf 2214846489) (lf 2214846489)) (lf 12819325103) (lf 6376054863) (lf 3482023))) (node (node (node (lf 1679493) (lf 3506487) (lf 1679493) (lf 1679493)) (node (lf 92919941079177) (lf 136354072559706) (lf 92919941079177) (lf 92919941079177)) (lf 972891882010476680) (lf 15638257893)) (node (node (lf 954848892909928580) (lf 3539297) (lf 954848892909928580) (lf 954848892909928580)) (lf 16040452263) (lf 1080978823360118928) (lf 16175194287)) (node (node (lf 120409073868947) (lf 10201636888) (lf 120409073868947) (lf 120409073868947)) (lf 105016045559979) (lf 136903762043093) (lf 136904768684216)) (node (node (lf 6644129827) (lf 15301640209) (lf 6644129827) (lf 6644129827)) (lf 5033730115) (lf 193520355377184) (lf 3260687)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 138548666662936) (lf 95119098552483) (lf 95119098552483)) (lf 11953868503918561476612) (lf 13134550210374361710628)) (node (node (lf 1187857) (lf 3490115) (lf 1187857) (lf 1187857)) (lf 11745452195) (lf 7315497035) (lf 16040960171)) (node (node (lf 100615985488019) (lf 3342703) (lf 100615985488019) (lf 100615985488019)) (lf 12282388627) (lf 14698569875) (lf 62129722499121)) (node (node (lf 12684861589) (lf 16644087928) (lf 12684861589) (lf 12684861589)) (lf 4094124061) (lf 122610379350171) (lf 1153060608667254972))) (node (node (node (lf 1122437) (lf 3260711) (lf 1122437) (lf 1122437)) (node (lf 56628003266595) (lf 126456051843126) (lf 56628003266595) (lf 56628003266595)) (lf 56630687948871) (lf 56631493189671)) (node (node (lf 10109185061857406386195) (lf 3260753) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 11611234469) (lf 1695823) (lf 13429734148748914294828)) (node (node (lf 84122774184073) (lf 3408249) (lf 84122774184073) (lf 84122774184073)) (lf 1396149973036613654) (lf 990910679573217476) (lf 141303419347121)) (node (node (lf 10805829787) (lf 14362001415) (lf 10805829787) (lf 10805829787)) (lf 138551150084252) (lf 139103053766813) (lf 3187075))) (node (node (node (lf 11342651529) (lf 3211569) (lf 11342651529) (lf 11342651529)) (node (lf 8486285992611741450374) (lf 131955623329876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14564335815) (lf 66527500755045)) (node (node (lf 5704425491) (lf 3391835) (lf 5704425491) (lf 5704425491)) (lf 4228243495) (lf 16040714443) (lf 139104396091565)) (node (node (lf 50031738707987) (lf 3441021) (lf 50031738707987) (lf 50031738707987)) (lf 101717040758936) (lf 122610110882003) (lf 25233924200)) (node (node (lf 2214830105) (lf 11274616849) (lf 2214830105) (lf 2214830105)) (lf 860289795624386718) (lf 12913148743045081579550) (lf 3178761))) (node (node (node (lf 918828892453732484) (lf 3440955) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160357) (lf 136354743648356) (lf 128105521160357) (lf 128105521160357)) (lf 1044953874766004360) (lf 132506789404841)) (node (node (lf 30238650343447) (lf 3424613) (lf 30238650343447) (lf 30238650343447)) (lf 3288719401) (lf 5704933443) (lf 16175194319)) (node (node (lf 981886983952621714) (lf 12214902838) (lf 981886983952621714) (lf 981886983952621714)) (lf 103916399583387) (lf 136903762043033) (lf 8389615675)) (node (node (lf 12013838499) (lf 16107044881) (lf 12013838499) (lf 12013838499)) (lf 5570617411) (lf 6778806339) (lf 3178773)))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 1204359) (lf 1204359)) (node (lf 774711505958748292) (lf 117659019165736) (lf 774711505958748292) (lf 774711505958748292)) (lf 15369543875) (lf 128108474179749)) (node (node (lf 663569) (lf 3342661) (lf 663569) (lf 663569)) (lf 1417261) (lf 12249124497688531386436) (lf 15973843114)) (node (node (lf 6715326495144419672198) (lf 3457393) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4093943829) (lf 186922681647172) (lf 13577312605488510795824)) (node (node (lf 1302559) (lf 1105937) (lf 1302559) (lf 1302559)) (lf 499757) (lf 122610245066955) (lf 16040845503))) (node (node (node (lf 1105927) (lf 3424553) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 116560715481146) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15503777987) (lf 108202919607636519910162470)) (node (node (lf 14161191059) (lf 3391829) (lf 14161191059) (lf 14161191059)) (lf 12685025453) (lf 7449747535) (lf 16980517101)) (node (node (lf 101715094446217) (lf 3506553) (lf 101715094446217) (lf 101715094446217)) (lf 105015777091735) (lf 990909030104334484) (lf 9445818464107210014896)) (node (node (lf 10671579287) (lf 15301640199) (lf 10671579287) (lf 10671579287)) (lf 4228341791) (lf 995415378645057692) (lf 3252619))) (node (node (node (lf 630801) (lf 3424565) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 125358687682646) (lf 1384489) (lf 1384489)) (lf 14564335813) (lf 66527500754985)) (node (node (lf 5704491029) (lf 3318163) (lf 5704491029) (lf 5704491029)) (lf 11879702699) (lf 8781650092566125297862) (lf 1957999)) (node (node (lf 102815008792731) (lf 3383707) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 118211661586583) (lf 25233924200)) (node (node (lf 88521290481808) (lf 12482723857) (lf 88521290481808) (lf 88521290481808)) (lf 4094042145) (lf 14967070927) (lf 3195149))) (node (node (node (lf 647215) (lf 3309887) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 138553901154406) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1486237360290627659) (lf 136905372803301)) (node (node (lf 47830836371475) (lf 3359079) (lf 47830836371475) (lf 47830836371475)) (lf 7583703085) (lf 5839151123) (lf 16040911023)) (node (node (lf 4093878299) (lf 14228168788) (lf 4093878299) (lf 4093878299)) (lf 102816351084699) (lf 16711884953) (lf 208915598884972)) (node (node (lf 801734203301724323) (lf 16912449553) (lf 801734203301724323) (lf 801734203301724323)) (lf 13356277955) (lf 13060754226330580041762) (lf 3162391)))) (node (node (node (node (lf 1597587) (lf 3522851) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 131952670539816) (lf 1368103) (lf 1368103)) (lf 15369609413) (lf 127558718357668)) (node (node (lf 1712273) (lf 3342663) (lf 1712273) (lf 1712273)) (lf 3288703013) (lf 15906480331) (lf 1941613)) (node (node (lf 7896026205551422750854) (lf 3359091) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 169328817504276) (lf 186922681532436) (lf 141303419363565)) (node (node (lf 6375612447) (lf 11274616839) (lf 6375612447) (lf 6375612447)) (lf 8389107741) (lf 999920078253867162) (lf 140753462083774))) (node (node (node (lf 581639) (lf 3162411) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 126456320278586) (lf 100617059377319) (lf 100617059377319)) (lf 118211393151171) (lf 131407143297191)) (node (node (lf 12013756563) (lf 3539285) (lf 12013756563) (lf 12013756563)) (lf 15906349229) (lf 7449731143) (lf 15906676941)) (node (node (lf 7969822190145161576596) (lf 3195259) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855785096552530070) (lf 52232641470487) (lf 9445818463007429755056)) (node (node (lf 14966579351) (lf 16107044871) (lf 14966579351) (lf 14966579351)) (lf 11732412989545260630046) (lf 1826911) (lf 3326211))) (node (node (node (lf 1417361) (lf 3359031) (lf 1417361) (lf 1417361)) (node (lf 10920940888539839889416) (lf 138552827412566) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 14564237449) (lf 66528037642281)) (node (node (lf 117108525670547) (lf 3440993) (lf 117108525670547) (lf 117108525670547)) (lf 11745452199) (lf 7583965261) (lf 1648378493358686254)) (node (node (lf 120409073885339) (lf 1187845) (lf 120409073885339) (lf 120409073885339)) (lf 11585104751533025091626) (lf 972895731106496662) (lf 136904835801273)) (node (node (lf 2885984291) (lf 14362001425) (lf 2885984291) (lf 2885984291)) (lf 175926021586976) (lf 1004422578034032798) (lf 3326221))) (node (node (node (lf 1695889) (lf 3440961) (lf 1695889) (lf 1695889)) (lf 1400875) (lf 120410416439491) (lf 136904835899561)) (node (node (lf 84023517438318590189256710) (lf 3506535) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030849709) (lf 14430150867) (lf 16040911023)) (node (node (lf 10478020867438799962132) (lf 14630821978) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 846779546229620890) (lf 12765696389844703002698) (lf 208915598770236)) (node (node (lf 3020202019) (lf 102264782405656) (lf 3020202019) (lf 3020202019)) (lf 14161600707) (lf 59930162520133) (lf 3326231))))) (node (node (node (node (node (lf 286739) (lf 3522841) (lf 286739) (lf 286739)) (node (lf 6778331173) (lf 126454038577176) (lf 6778331173) (lf 6778331173)) (lf 55530505150531) (lf 59930162274341)) (node (node (lf 1695903) (lf 3391811) (lf 1695903) (lf 1695903)) (lf 102815948431523) (lf 1679437) (lf 16712016041)) (node (node (lf 100615985504407) (lf 3342701) (lf 100615985504407) (lf 100615985504407)) (lf 1080961229026295952) (lf 14430134467) (lf 62129856716849)) (node (node (lf 10805813397) (lf 16107044869) (lf 10805813397) (lf 10805813397)) (lf 4094124061) (lf 104576584825607806998102042) (lf 140754468831420))) (node (node (node (lf 172037) (lf 3162407) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 117659958689846) (lf 56628003282983) (lf 56628003282983)) (lf 47834057990211) (lf 57731273252903)) (node (node (lf 1812127763) (lf 3342667) (lf 1812127763) (lf 1812127763)) (lf 7315365933) (lf 15906480325) (lf 68727060930605)) (node (node (lf 1261021641035644936) (lf 3539315) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 170428463505446) (lf 121510599237781) (lf 132507192074417)) (node (node (lf 6375596055) (lf 12483354682) (lf 6375596055) (lf 6375596055)) (lf 103916332482716) (lf 139103053766869) (lf 141304224751857))) (node (node (node (lf 1122313) (lf 3440941) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 119860995244116) (lf 127005875298467) (lf 127005875298467)) (lf 14564253893) (lf 130857387475110)) (node (node (lf 46730922074131) (lf 3490135) (lf 46730922074131) (lf 46730922074131)) (lf 4228259887) (lf 16040730831) (lf 132507057823949)) (node (node (lf 32437539397651) (lf 3375485) (lf 32437539397651) (lf 32437539397651)) (lf 136901614297257) (lf 1540278906820018198) (lf 1728691)) (node (node (lf 2214846489) (lf 16912539772) (lf 2214846489) (lf 2214846489)) (lf 12819325087) (lf 6376054815) (lf 3514795))) (node (node (node (lf 1417373) (lf 3522871) (lf 1417373) (lf 1417373)) (node (lf 128104447402149) (lf 138553095848026) (lf 128104447402149) (lf 128104447402149)) (lf 1044949476048404616) (lf 128108608659625)) (node (node (lf 1237015) (lf 3309923) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 1728595) (lf 16175194343)) (node (node (lf 837756402579759250) (lf 11274616837) (lf 837756402579759250) (lf 837756402579759250)) (lf 105016045559963) (lf 119311441764505) (lf 1153058409375531192)) (node (node (lf 10699552938607316860963) (lf 15302008932) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 5570601027) (lf 193520355377184) (lf 3293455)))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 100066832859176) (lf 125905424130211) (lf 125905424130211)) (lf 11953940561512599404548) (lf 13134568224772871192612)) (node (node (lf 139273) (lf 3178821) (lf 139273) (lf 139273)) (lf 12550791339) (lf 5436448837) (lf 15906463915)) (node (node (lf 118208171532435) (lf 3375473) (lf 118208171532435) (lf 118208171532435)) (lf 12550824099) (lf 8043744303020015894674) (lf 62129454063665)) (node (node (lf 14832345237) (lf 16912449541) (lf 14832345237) (lf 14832345237)) (lf 8389107771) (lf 121510733439179) (lf 17248936159))) (node (node (node (lf 1220741) (lf 3309863) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 131953610063926) (lf 56628540137507) (lf 56628540137507)) (lf 12027664488512300269574) (lf 61029808136231)) (node (node (lf 10134659219) (lf 3342673) (lf 10134659219) (lf 10134659219)) (lf 12684992683) (lf 5436465227) (lf 13429788193594314162220)) (node (node (lf 101715094462613) (lf 3424633) (lf 101715094462613) (lf 101715094462613)) (lf 105015777091763) (lf 8117540287063797563540) (lf 141303419314385)) (node (node (lf 10805829783) (lf 14362402902) (lf 10805829783) (lf 10805829783)) (lf 1564735) (lf 139103053717709) (lf 3195139))) (node (node (node (lf 6198790635083801870468) (lf 3244337) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322021408760414342) (lf 136353669906516) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 15638143175) (lf 57731273498665)) (node (node (lf 1946361877) (lf 3440987) (lf 1946361877) (lf 1946361877)) (lf 7449468967) (lf 14966972615) (lf 139104127590605)) (node (node (lf 10404224882845128286226) (lf 3473789) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136351858475176) (lf 119311441748167) (lf 25233924200)) (node (node (lf 270365) (lf 11275477032) (lf 270365) (lf 270365)) (lf 4228358193) (lf 122610245099727) (lf 3211529))) (node (node (node (lf 253969) (lf 3473723) (lf 253969) (lf 253969)) (node (lf 128105521225897) (lf 138553766936676) (lf 128105521225897) (lf 128105521225897)) (lf 1663051) (lf 16712016103)) (node (node (lf 47830836387863) (lf 3457381) (lf 47830836387863) (lf 47830836387863)) (lf 62125695688745) (lf 5704933395) (lf 16175194287)) (node (node (lf 1286173) (lf 12482723845) (lf 1286173) (lf 1286173)) (lf 105015911276715) (lf 16711885013) (lf 8255135803)) (node (node (lf 11476983971) (lf 16107315312) (lf 11476983971) (lf 11476983971)) (lf 6644359235) (lf 6778806307) (lf 3195157)))) (node (node (node (node (lf 1335431) (lf 3359011) (lf 1335431) (lf 1335431)) (node (lf 1026913085091496068) (lf 119858042454056) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 117111747289283) (lf 130307497435301)) (node (node (lf 1187977) (lf 3162439) (lf 1187977) (lf 1187977)) (lf 3288703019) (lf 14027432139) (lf 130857723052202)) (node (node (lf 7895918115861830975622) (lf 3482023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 20670021668) (lf 186922681647124) (lf 13577312605488242360368)) (node (node (lf 2214846491) (lf 1187975) (lf 2214846491) (lf 2214846491)) (lf 499741) (lf 122610245001371) (lf 17181819102))) (node (node (node (lf 73735) (lf 3457321) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 117660227125306) (lf 96218610196643) (lf 96218610196643)) (lf 14430101703) (lf 13208337187768711561254)) (node (node (lf 10403111059) (lf 3424597) (lf 10403111059) (lf 10403111059)) (lf 15906250925) (lf 5302214727) (lf 16175177933)) (node (node (lf 119309428007049) (lf 3539321) (lf 119309428007049) (lf 119309428007049)) (lf 105015642841239) (lf 990910679573102740) (lf 8892402629997261095088)) (node (node (lf 12819095707) (lf 15301927012) (lf 12819095707) (lf 12819095707)) (lf 4228309039) (lf 1135028616763703452) (lf 3260675))) (node (node (node (lf 630829) (lf 3473717) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 126458199326806) (lf 26940786663461) (lf 26940786663461)) (lf 15638077637) (lf 66528037642341)) (node (node (lf 83418980732527781374738436) (lf 3342687) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702695) (lf 1712209) (lf 62129856897103)) (node (node (lf 120407194837147) (lf 1105925) (lf 120407194837147) (lf 120407194837147)) (lf 67624193466427) (lf 122609976533143) (lf 141303956185305)) (node (node (lf 88521156264080) (lf 12483436602) (lf 88521156264080) (lf 88521156264080)) (lf 175926021685296) (lf 14967070879) (lf 3244301))) (node (node (node (lf 9961593105864873607174) (lf 3350935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 136355548954736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13893214411) (lf 16175145189)) (node (node (lf 47832446984211) (lf 3408231) (lf 47832446984211) (lf 47832446984211)) (lf 7583703081) (lf 6107586627) (lf 1958095)) (node (node (lf 2214830101) (lf 14362001413) (lf 2214830101) (lf 2214830101)) (lf 855787295844221098) (lf 1117012018962530456) (lf 1711436586065690684)) (node (node (lf 1351717) (lf 16912621692) (lf 1351717) (lf 1351717)) (lf 13624713411) (lf 1876069) (lf 3211543)))) (node (node (node (node (lf 1597603) (lf 3178789) (lf 1597603) (lf 1597603)) (node (lf 25841275035683) (lf 136350717116456) (lf 25841275035683) (lf 25841275035683)) (lf 15369674949) (lf 129757741613220)) (node (node (lf 1204243) (lf 3162443) (lf 1204243) (lf 1204243)) (lf 4094042157) (lf 14027432133) (lf 68727060930661)) (node (node (lf 1253401) (lf 3391859) (lf 1253401) (lf 1253401)) (lf 169328817504276) (lf 119311307530389) (lf 132507192107217)) (node (node (lf 2080595991) (lf 11275395112) (lf 2080595991) (lf 2080595991)) (lf 8389107757) (lf 999920078253801626) (lf 15973728446))) (node (node (node (lf 1122439) (lf 3195179) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 131953878499386) (lf 127005338443943) (lf 127005338443943)) (lf 127007486173379) (lf 130857454854342)) (node (node (lf 14161240211) (lf 3359063) (lf 14161240211) (lf 14161240211)) (lf 8707709976289488486564) (lf 7449862223) (lf 15906676909)) (node (node (lf 7969822186296669536392) (lf 3219847) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 828762948696850582) (lf 47834326425623) (lf 1007715)) (node (node (lf 14966841503) (lf 16107233392) (lf 14966841503) (lf 14966841503)) (lf 105015911309487) (lf 6376087639) (lf 3350935))) (node (node (node (lf 1679505) (lf 3408183) (lf 1679505) (lf 1679505)) (node (lf 10920940892388331929608) (lf 125358956118106) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 15637979273) (lf 13282196222757368004648)) (node (node (lf 117108525703317) (lf 3473761) (lf 117108525703317) (lf 117108525703317)) (lf 12819226795) (lf 12396716465226540220432) (lf 16175194343)) (node (node (lf 102815008776339) (lf 1089553) (lf 102815008776339) (lf 102815008776339)) (lf 11585104751533025091610) (lf 999917878962077846) (lf 140754200363224)) (node (node (lf 6644080675) (lf 14362484822) (lf 6644080675) (lf 6644080675)) (lf 175925887369248) (lf 6376005665) (lf 3162383))) (node (node (node (lf 1302663) (lf 3473729) (lf 1302663) (lf 1302663)) (lf 32438613270563) (lf 13893198019) (lf 15638241449)) (node (node (lf 84023517546408279781031942) (lf 3539303) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 132503030849705) (lf 14698586323) (lf 1974385)) (node (node (lf 10805813403) (lf 15301640197) (lf 10805813403) (lf 10805813403)) (lf 855786745484361882) (lf 12765570287405265141786) (lf 141304224653533)) (node (node (lf 55528357404707) (lf 116558433779736) (lf 55528357404707) (lf 55528357404707)) (lf 14161633475) (lf 59930162520101) (lf 3375385))))) (node (node (node (node (node (lf 548883) (lf 3162395) (lf 548883) (lf 548883)) (node (lf 6778363941) (lf 131951596797976) (lf 6778363941) (lf 6778363941)) (lf 55531042021443) (lf 13134568226422340206660)) (node (node (lf 1695919) (lf 3424579) (lf 1695919) (lf 1695919)) (lf 11611234467) (lf 5436448843) (lf 9150666052579048063144)) (node (node (lf 118208171548823) (lf 3285391) (lf 118208171548823) (lf 118208171548823)) (lf 12550856883) (lf 14430134419) (lf 62129722695761)) (node (node (lf 12684894365) (lf 16107217008) (lf 12684894365) (lf 12684894365)) (lf 8389107771) (lf 122610379350227) (lf 140754468700348))) (node (node (node (lf 303109) (lf 3211559) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 119858981978166) (lf 56628540153895) (lf 56628540153895)) (lf 56630151012419) (lf 61029808365639)) (node (node (lf 5570224147) (lf 3391821) (lf 5570224147) (lf 5570224147)) (lf 90673421238059478307651620) (lf 15906611405) (lf 68726792429645)) (node (node (lf 1261025489527685128) (lf 3252619) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 170428463505430) (lf 119311307415701) (lf 141303419347177)) (node (node (lf 6375858207) (lf 14227767303) (lf 6375858207) (lf 6375858207)) (lf 138551150198956) (lf 121510733455517) (lf 141304157634800))) (node (node (node (lf 9739988966106397196292) (lf 3457327) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 125358553464916) (lf 127005875364007) (lf 127005875364007)) (lf 15637995717) (lf 1908841)) (node (node (lf 1946329107) (lf 3539287) (lf 1946329107) (lf 1946329107)) (lf 7449485359) (lf 13893198023) (lf 132507057823917)) (node (node (lf 50031738724379) (lf 3391869) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297241) (lf 1540282755446259734) (lf 1720498)) (node (node (lf 270367) (lf 10200743953) (lf 270367) (lf 270367)) (lf 12819292335) (lf 52232909938767) (lf 3547567))) (node (node (node (lf 1679517) (lf 3359035) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 126459138850916) (lf 128105521160359) (lf 128105521160359)) (lf 1044953874094915720) (lf 136905372803303)) (node (node (lf 30238247673875) (lf 3375461) (lf 30238247673875) (lf 30238247673875)) (lf 8781505959783715651750) (lf 5839167571) (lf 132507192058063)) (node (node (lf 981871590655615122) (lf 11275378728) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399648939) (lf 16711885015) (lf 1153058409375531192)) (node (node (lf 11208532131) (lf 15435874321) (lf 11208532131) (lf 11208532131)) (lf 6644342851) (lf 23622975520) (lf 3326223)))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 102265856147496) (lf 125905692565667) (lf 125905692565667)) (lf 13758931139) (lf 13134568226422339960868)) (node (node (lf 270353) (lf 3195205) (lf 270353) (lf 270353)) (lf 12550758563) (lf 7315529805) (lf 16040681643)) (node (node (lf 118209782145171) (lf 3408241) (lf 118209782145171) (lf 118209782145171)) (lf 12550824083) (lf 1744981) (lf 13577312605488510992464)) (node (node (lf 14832607389) (lf 16912523388) (lf 14832607389) (lf 14832607389)) (lf 68723570860077) (lf 121510733439131) (lf 17248936127))) (node (node (node (lf 1351813) (lf 3375401) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 136351656640566) (lf 56628540203047) (lf 56628540203047)) (lf 12027736546106338197510) (lf 13208364209916567371846)) (node (node (lf 10403094675) (lf 3342675) (lf 10403094675) (lf 10403094675)) (lf 15906218155) (lf 5436465223) (lf 13429788191944442740780)) (node (node (lf 119307817394327) (lf 3449251) (lf 119307817394327) (lf 119307817394327)) (lf 101717107957927) (lf 990910679573217428) (lf 141303419314353)) (node (node (lf 12819112095) (lf 14630469639) (lf 12819112095) (lf 12819112095)) (lf 4228341815) (lf 139103053717661) (lf 3219847))) (node (node (node (lf 237585) (lf 3375413) (lf 237585) (lf 237585)) (node (lf 8486322024707362447494) (lf 138552693194836) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 14564253833) (lf 66528037642343)) (node (node (lf 46731190542357) (lf 3490139) (lf 46731190542357) (lf 46731190542357)) (lf 7449600047) (lf 16040714439) (lf 139104127590573)) (node (node (lf 10404368998033204142098) (lf 3506557) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136351858475160) (lf 119311441649815) (lf 3080313)) (node (node (lf 270361) (lf 12214255633) (lf 270361) (lf 270361)) (lf 4228358177) (lf 14967070935) (lf 3227913))) (node (node (node (lf 385041) (lf 3522875) (lf 385041) (lf 385041)) (node (lf 6789194545579406164104) (lf 131956831289446) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 50033081294923) (lf 136904835915945)) (node (node (lf 47832447000599) (lf 3506533) (lf 47832447000599) (lf 47832447000599)) (lf 7583703087) (lf 6107619411) (lf 1958119)) (node (node (lf 2214830107) (lf 12483338298) (lf 2214830107) (lf 2214830107)) (lf 105015911276699) (lf 14564368537) (lf 1702428837122097210)) (node (node (lf 12013854883) (lf 16643981329) (lf 12013854883) (lf 12013854883)) (lf 6644392003) (lf 6913024067) (lf 3227925)))) (node (node (node (node (lf 1597575) (lf 3391779) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 125355600674856) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 125908377182403) (lf 129757943210180)) (node (node (lf 1319057) (lf 3211591) (lf 1319057) (lf 1319057)) (lf 3020251173) (lf 13758980293) (lf 15839346858)) (node (node (lf 7896026202252887867526) (lf 3506545) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 20670021652) (lf 1531270608053633044) (lf 13577312604388730732592)) (node (node (lf 2214846487) (lf 10200743943) (lf 2214846487) (lf 2214846487)) (lf 1024061) (lf 120410684874907) (lf 17181819070))) (node (node (node (lf 188423) (lf 3506473) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 119859250413626) (lf 100616656707747) (lf 100616656707747)) (lf 15503843527) (lf 13208364209916567142438)) (node (node (lf 12013723795) (lf 3473749) (lf 12013723795) (lf 12013723795)) (lf 12684992677) (lf 7449731147) (lf 16175177901)) (node (node (lf 6789122479188201341064) (lf 3162491) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015642742935) (lf 1761367) (lf 9445818464107209818288)) (node (node (lf 14966579355) (lf 15435874311) (lf 14966579355) (lf 14966579355)) (lf 4228309023) (lf 1135028616763637916) (lf 3285391))) (node (node (node (lf 9887797121271134814212) (lf 3506485) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920688686960707141640) (lf 131955757547606) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 14027366537) (lf 62129454227497)) (node (node (lf 86321931657363) (lf 3375457) (lf 86321931657363) (lf 86321931657363)) (lf 12819243183) (lf 5436465229) (lf 62129856897071)) (node (node (lf 102814874558611) (lf 1089543) (lf 102814874558611) (lf 102814874558611)) (lf 67624193450011) (lf 999917878962176198) (lf 141303956185273)) (node (node (lf 1335331) (lf 14227767313) (lf 1335331) (lf 1335331)) (lf 175926021685280) (lf 14967038159) (lf 3260685))) (node (node (node (lf 1302673) (lf 3375425) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 138554572243056) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13758980291) (lf 132506789388457)) (node (node (lf 47832447049751) (lf 3424615) (lf 47832447049751) (lf 47832447049751)) (lf 91882494582086001678942224) (lf 6107586579) (lf 1958063)) (node (node (lf 4093911069) (lf 14362386518) (lf 4093911069) (lf 4093911069)) (lf 855787295844221082) (lf 1794139) (lf 208915598884924)) (node (node (lf 2751766563) (lf 92369177608216) (lf 2751766563) (lf 2751766563)) (lf 14161584323) (lf 59930430972003) (lf 3227927)))) (node (node (node (node (lf 873787397950718084) (lf 3195173) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 138549740404776) (lf 30239321546787) (lf 30239321546787)) (lf 125908377247941) (lf 1062977070777794724)) (node (node (lf 1543675923) (lf 3195211) (lf 1543675923) (lf 1543675923)) (lf 7315267629) (lf 14832771277) (lf 62129722662989)) (node (node (lf 18143619768341) (lf 3424627) (lf 18143619768341) (lf 18143619768341)) (lf 1499191) (lf 121510330785989) (lf 132507192107185)) (node (node (lf 4228112411) (lf 12214255623) (lf 4228112411) (lf 4228112411)) (lf 8389107741) (lf 990912328639266970) (lf 17249050873))) (node (node (node (lf 1237127) (lf 3244331) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 136351925076026) (lf 127005875314855) (lf 127005875314855)) (lf 127008023044291) (lf 130857454854310)) (node (node (lf 7748434236364146507923) (lf 3408215) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1433647) (lf 14027448523) (lf 16980484301)) (node (node (lf 7969822190145161576584) (lf 3277179) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552431766) (lf 52232641372183) (lf 1007699)) (node (node (lf 8191210140627843104918) (lf 16643981319) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309471) (lf 6376087631) (lf 3416479))) (node (node (node (lf 1286277) (lf 3424567) (lf 1286277) (lf 1286277)) (node (lf 10920940892388331913224) (lf 126458467762266) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 14564335753) (lf 132506789404901)) (node (node (lf 702645114753925252) (lf 3490145) (lf 702645114753925252) (lf 702645114753925252)) (lf 16040452267) (lf 16174948559) (lf 1974511)) (node (node (lf 120407194820755) (lf 1187973) (lf 120407194820755) (lf 120407194820755)) (lf 11585104750433446215706) (lf 999917328870719638) (lf 140754200363192)) (node (node (lf 2886000675) (lf 14630469649) (lf 2886000675) (lf 2886000675)) (lf 1597507) (lf 23623090256) (lf 3211535))) (node (node (node (lf 1433735) (lf 3506497) (lf 1433735) (lf 1433735)) (lf 1342097980676988962) (lf 14698537163) (lf 16712081641)) (node (node (lf 87421443301523) (lf 3211625) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833321) (lf 14295916739) (lf 62129856946281)) (node (node (lf 10537361557) (lf 15301910628) (lf 10537361557) (lf 10537361557)) (lf 1548349) (lf 12765696389844703002650) (lf 141304224653501)) (node (node (lf 6778298403) (lf 117657945423896) (lf 6778298403) (lf 6778298403)) (lf 945866985711370435) (lf 55531981545509) (lf 3408153))))))
set_option maxRecDepth 524288 in
private def p2314427 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x31062518420987f294c3248a54987b140c2d085990abe02d42d58164958316ac5604c3b886e18f261ccc1710a12dfe2b28b7e986f1b7431e4c358cd218fa619c8b30f7e23642f04c3192561d32617c23504e930b611b833c98571d1419d4c29975e1d2a373c6e70c79309e5b48b96984b1a6c30b4c238b7a1782610c63f075e307e10d8324980b2d444954c0191722fde3a687c512652f7e15b806a9747086c31f4b9797be26245d2896117ee009c0128b970ae60c6442887bf0ec220c41a3834912d22e8c4b24b978e7e00a401380250632215c3e2875d11722e5a5fbc98917be1cf40148027004a2fdc323831910a221543df87c3106223b4600860b130a25f4330867b130230144b24bf797ee307a5cbc571172d307e4c48ba5180e25825fbcbf71311307610d833c983315ac3b14c118c8e19e43368bfe97bf26246088ba512c230644ba8c09004e00941a3834912d2259418c885110ae1efc3e2883111722e8c3ae857117bd306e36f8b0298332e944b0856b0ec22e944b0856b004e00941a3834912d2259418c88510f7e20c43ae8ba3804e008c3238ba2982f25244184bf7974a25840138025068e0d244b48965063221443df883110f2009c01187a3130a0bd412b83210f3e2fdc1ea4c119822262260acb4d0639304e4a988e69823009c012831910a61f044a5879f131a303e1cb8776981b24bc4604c0b92a622f2604c5730ec1301e2b9876297472e8c12d4c05804e008c32882f504bd300e58a88e69803191c333867317ff260459f897c97fb1f8c483887097f71acc3c14bf989fa1d1a5fbc39713192da6013802516d12fd635886188fcf00a4012851a8f7b01d43de87e697e70f6c38285e497e30e341ae4bef89de16f42bf4bed9166252446c4beb8f7e22cc28d4be9839e04a2362c6c500d520e63e38838906724bc4194b3f8052009c59f4bc1883a185a364c6c917812f9e547885297cb2a3c45a4be38bd218ba5f0c5e90c692f7e5cf897097bb08fc31f4bdb860e0f041bb4bd9978620c25ebc5d717ab1be43ca4bd3887218f25e8c2e101112f3e3e088da979b199c3ae4bcb884618ba5e4cbc510f12f1e40187c512661d3a5e2c94910a12f0e4a488e897831b2c0354bbf864a2ef6552882e977723844014bad975a1d325dcc67f0eb92ede20e861a976b10642954bb390b62ec64a98876975f1f0449648079272201a5d6c92d125e21ea5d2c1cf004a008c5d2812897570eb41924ba986fe1e1a5d3c39707ad202649e8808974b1ffc3df885116692e8e32380270046089c12f898105ea199c4c24ba18d3a19245894b9f805200945cc4b9d8dea1e525cdc93115ca18c25ccc4e70a2d2e5e28b8970906b1f0c41a4b958b9a2e4e23f85a097231b3c0354b8f8dca1e5a5c6c75117171ddc5c4c92b170f25244a34b858f7e251c3bb4b838ac61d8a5c0c5630ec12c96014802516492dfe27d855a96fb159c3ae4b7b954a213a5bcc5d10abd2dde5b9885a96eb2d9c18a4b738f922dc6494874e96df1b7c3ca4b6d8902168242cc7c710b12dae5b288b296d30c645b3c85116cb1efc5b1c92b0e9d2d863a8892b16bf2524428831896bb1f1445c4b5b8a2e2d664768915116d2d5e18c8b5591722d4e470885696a325244594b4f8c162d3656a8854969718bc5a4cb1512512d1e3058b4595da1d425a1c92d125e24425a0c5cf0abd1ede3db814e967f17a43054b3d86160c2400f4829924e20a259dc6dd0c7d2ce63e48866966f1f244948750966b009c0128318966710e45914b31883a11aa597c6610eb92cb635c8784965715b43ae4b298856150425e862e9133249c44c4b2789de171c2158540964b13a428b4b2389f615842ad4b218dca1ce258fc75115d72bac428484189d225c23dbc80d0f6e210413f4b1d871a0c5258dc22706322c6631a8b17909e2c564a988f2962717a43044b11831e16dc24c84a70d2d2bde24c8af6961f13ec2b18558960b133c5824b0d8df6133c0444b0b851e1a62584c2390cde190a583c6dd0d312c16172808896071e8c3ca4b018936167a57fc6490e7a0bd411382050c622bf612c8afb91e62be64a9882e95ef126c3c14af58e8a0da42cd4af38a26108c20083fe95e31bac577c7a10f292bb64748aeb929224aa574c0f701ea2a5a573c86115cb245447c4ae3862a07d430e4ae1816e1d1a56fc3c50bb21e7256ec3b500e92b6e060831895b3063c1bb4ad782c6166a56ac7c311d92b4e077832695a3089c1924ac581de03442a18515158a22f2567c4a70d212b36345878d0f092b2e3df8851062d2b2636f8796958f032c28a4ac58f9222c2561c84f0f9222f42a04aab8016081c5554ac18b5201aa55fc3a315412af6186830f003d2aee34986990576126c0354ab98f3e1e6255bc21b03ea07ca55ac7df1567015c3d787d295631ea40054aaf89021a5a556c00b1557015c3d489390fa12aa61928aa792522a964a9885a954719543044aa18d821afc0354a9f88fe174c2cc4a9d8d3a2a6e1cb8774953310e42ab447b88f60ffa54bc22d045e2a5600580750f5a24f43ef4a938fbe01d2548c773151f1f044a54a8d9236254c4944a8b87ea1a42544c2390c852a1e11f8642950b19543a64a838c9e1d2a540ca490c9e292a53fca7d14d629c43248a7494fb29f4533864f14d129f6325865514dd29ee0b2800d00d5) (ReplayFast.packedGroup 6 0x1f0c4f884fb14fa21446898cff16460cc43a34cff80f601742188439090633fc3434d1386862be253ecd0f13da1ebc02c805d0b9e16dc3e189f10b76026c04a856108d611a4200841d084610e44f289e914fa2a142f48929125624b43e487bf0f8223cc47488db0c5e181c657c7010bbd21463d785610b76343c3d7805900ba173c2db87c313e2214457ccce71391214668787af00b201742e785b70f8627c4323874d12521f2442d89d109f6026c04a899512be2144591846301ca10443a38abd064e0ebc4ea485193e2191c3a6892b0f7e214449487c911e6173c04b809500f6265402e895f0846155421884390272120c06080d9003e0c5c57c867d06992be64f4864713ca17a431786d307022c2c4ea47c38f3e158c3ae87c30d0a27323e1c79f0ac61d7467b87c30cf227923e1c9e90f3e1d74323876113da17a43e18205195e1e5c17a8af913a20f0463489d4995f27a44f6879304a61e7c17a8caf13920d1c4e88af9844e096457c8d12995f04741a5831506fe0e043c289d50d160c1c1ba47c38c8e1f0a62cc3ad0f2d1f0e42a87c311da213c3e488f30bd21e7c04d8095040a341c305869b0802118c62c8423195d34260608d089a2b0eb468887109a27216c47983250c620eb4688c6d30f2d343e02c805d0b9e16dc686c7a1196d342e0848b7e9a1310042984d07840a2c4a609cc1310b51ebe02e80590f5e173c2d94d058cce1ce2681c9d51a030c1c3a34cff80f2016c35c86970e8e0c1c184829099fb1a6c3034cfb887227a25e7cbcf0e9533e64f48cf78136025421c866d0ace11a267ac5670ec533ce068831899df191c33c868513ca27342f48cd1844e18c242fc92f10bd332e49788f695e7026c04c86b30e752b765b5851490cf042409f47b380ba01642dc47af80ba01643d985b88f5b002c3d687af0f8b1f7c56e47b380ee01ec2ed85890aee27644ee8cd1199616ec67787c50aea219c4f885bb132a257c3d989d10616007c579874e8f6727c42dd8097012a26544af874f15e62af400f87b3016e02c409b4af389ce24a449587c90f7e22f44598af30a811ece4f8831f09ce16ec04d809500f2016c4ea82910e9e24a449587b30f921efc45e88f31166150428984230802119432386970d72279434c86d30dde27a42f4822d0c61219e668857513b227c403b807b0bb615dc4ee85bb012e02544ca805912be00640eb830d0612038c4ea811b026e1d3c3d9c9d109ce26444ad809b012a24a4495892d0f921efc3e0885b10ce22f4459887b0a8615042898ca3013e03dc21183e10802034c00584650f621ecc405883f029e27441a683af07021a0c338832507aa0d644f689e9045e0bcc13f47c58ae61f12631c05b12be07ac10947c593b227744e484e718c6034445888b90f921f1445e885719820c5c4e88307198933c646288e110c533be665874699db22fc4a4891c99d71efc4598c6099d31ce439d86e50d8627a432589e499cf073c3a785e1179f2f3c4964ce58f8a22e46514ce385ea097266cc42308c533466688ccb13ba16ec66c4ce19392337e07781cf19bb150c66dc8bd0f92235c2f04cd993b2025c04a805912be335c4e4813901c602c43a34cd781a2328c45987bf11b233560e785e099a327744ec85bb00ba016407285b919aa27c43cf8cd11392034465188b3039e1efc3ff812299ab27740728cd389ce150c5b9cb731179334604b809500b2257c6688101068e038c0a04cd181ca27644ee84e7012e025403b899513a2046c05681410692273466888630f8a23142a14cd186520c9c11383ad13d2333e3778796999b191c3a84ccb80ba01642c385b29993302c4944cc7918a03bc1d787c510c60c9a662c38113a9330e03b8059017a059a660c0ef0a852fde5fb88c499731f240728cb8997f025c04a8077132a04e40a083330172046a65ec05912be02cc0714cbb8f9232e645e8542995732ac18b4c5980f601e402d87970f0a1a4c1b1829103e231643484cb78136026436f86b30e6d32d617a871099670dfc18a4cb189ce144a657c6d30c5d32b604c8095068a3132655cc0b109d32a62858164994f0d1419e4ca586fe1e22651c4e70a2932865a28608951b1d0c5468750993f09143224c9d848a190a64dc7a10f0932660e783d6992f1e843c147c78f8e2202547ca8f11d53256325874a992709541ea4c9189e21eaa647c0ef191b0ebc1934c8b880214ca644c69b0f11321e27584ed1559321619381271907216c4a987fc99030724066812298ff002c4138c7d927a1eb263dc1cf07b931e60e68ab5956a01d263bc2a105360f7263ac0ef065131ae20086210136026404a807b00f226542b3868504e609e4232834518d531ce0e383b707b531c60668316973303445cc4c6f839e1792636c38107ad31ae128801d088531a61c083149643026c04c87a11641319e338863c98cb1f4402b4a91952224b2631c5670ae627744e48c6189ce2d6e068851495632d6c30347ab8f562ac262ec74b01a231744994c5f8caa27b262ecb5d0a29316e0688316972b140c5ca4c598e8e0ff4621858d0f05315e5a6860898ab24e444e43a987ea125c21043a7875201941d34c5389fa166a628c7870f0a16bc3644c4f816e044a626c23f04ed312e250849d0c2d31261218642988f090c31f4c458dfa10e453f4c4395ee120a373c4410dcd)) (q (ReplayFast.packedGroup 6 0x1564087855712be265421f8cfe99f733ec3d78d831b0a27a43a5892912a6216c07289d10dde36226c2c9d11b06039440189f519f6148428187af0aae1d344948d8512a61b4c42d8d898f3a0eb41934d878f8227526c2c423125624c44a48915128e23e4317873d181d360e29085030f5e1562693c0b506ed200e3d785210a0616944ec8cfb0e9624cc47088031252254c42d855901ca349c08489d1064e0eb41d787991abb163c4ea4d27939232fe0728cb7839e23de06881228a43016402e85b31aba279469389e10136025c04a88f713e232dc4f686550a42277427785bd0e9634ec49489c912a622f42a08cbf0a8514863d78d270a422db44f445218f5e349c4f08d5d13ca23dc4f88cb713da13ec2ab84230ab219542f48a831262245447c862f0da61e7429083350e8d35e63d086e50f2935de2a0862f19df2b944614b37813602544ca807b08d211ac208844291e72cdc4794cb7996e1e846bb4cb7996e35da47bcd771aba349c3d78d790f2a1b7c3ca87990ec21d7437789e913da1b4c1d6805b00b2360c34d878506fe0e946bf83c110f6274449788f719dd360e4f489ed0eba191c4f28685139a360c49789111969360e34289cd0c8e23ac6834d819ac221f26bfc3d707aa073c17a89c9069227326bec1cf05ea0f74440c8811106238c2f04d7b8cda1d726bcc79f1aef016402e85b69aeb03946b9c139139135c604d80990d361b7439a4d5d80b201746ae85b69adf35144954d6d925e24b43a74d6b8cc218fa6b4cd35185330a44a548c1925e23042a04d678cf22cc26b2c6471661358e2008c0099f7026c04a86470c9e33ec2344b31813602545984d61922a244a6afcabd0521357635c805900ba16cc02d895f083a185c30e867d042601ec02e801d03d2120c34b4d5b8cea2f025a9c4fb0aad22e645c8b53062d35662008512980330042894d57803200742864d5587020c5a6a9c37f0f09354633286169a9f0c9c57483248fc31f8403a4d4d96961d2a6a5c48908e1227649c889d08e134b637787949a4f278402c805d0b6615bc693856d13e133a604d80990c8e33a2693c9c90a4615844ee84ef0b7a349c4978d2c9a93073c2f34d438f422dba69dc92d125e236c69bc5bd19a934b646d8cd49a4f026c04a88c1125a15042118ccd08c9347645e895311ae33525e7c1cf179e1782689cb77064d237e2f387c991c2237a290c9d1075a1ebc3a789290f92216c45e85211a2627742ac80e5064d344e04d8097012a13bc2de8ce70a8615044e48cbf81ca108c68945218a4213ec65f89dd13922f2e2de8ce68f83017402c87c10b6d2db627d8a988f83163c3d7899500ba01644af85b909fa1efe3a38abd06de2db22c7c7af00ba016468e858f0f3e1e8c3ce85b70b7213f44fa87af132a017402d895f0f7e0dd455e8bcb0d361b441cb84170ef6252c3e08853062e0c5406081f50a621d5430d47bf932a257c345874717962af22c7c7af19c234743df83770b1e330c3a3458f8b1e1d1a3dfc9f1061e0c344ca895f157a1d143d7879d0da627b468e807700ba016c02c87bf0efa349c2d9816706f21a3c37789e9150624a43e488f31a5a105c30e8d370c2d34b64f889ed13d2193c4f285e90c5e108c20883fe9a4f26544af8abd0f5e2f2e3a28481155e0dcc2d047bf932a257c55e87450da627b43d7805d00b601644fa85b90b6e1bbc24089e90b42193c5418373125224ac55787c90f7e1a6c36888f3128e105c3b983ff0e7a2f2a68ec05b00b21e041d54d19851e0df2670c6df0f391f0e36f87a68f5f1f0c4e88d2700ba016c02c83ab0f5e27545ed858b0b6d1ebe69389f5072e1f0c4e88d3b13e21ebc2dd8d35128e252c3df87c111b2214c04b80950bc2073c4e4856d068e050460bc0c1062d1f0e3d78d3b13e234b44f68d270f8627742dd807b00ee33843c685db0b1227d404d8097012a0e5c60b8d1d128a251c4a587c90f7e1f0445e88d910a6178418b81cf018227242b684690272108c072854699c31f0c4ee8d3b13e21ebc69389f50b76350c3ae857119c2272439f8d189a8f23646a2c7bf128e303a6a1cd2713ea34ec4f88d2d182e27b26a0c4e50e8d305e1cb8685139a0bd4323866d0cf227a44f282270d3a08143bd8259182e251a69fc6790eb933862b88ce09a27344c09c4d3b96ca349c4fa8c0f1a4e27d469a89d51a5a27b43d785bb0ed227842c48ce7139234ec69ec3970ef534ee2b7809b012a016c4af869b0d3a279420e86970c3a11ac1478d378cfa084a696cd270f8601ec03b8d2d0f1a1e8c2ed89f10b121d3c49587bf128e34da69cc0e5017d34de4fa83971a3b34743bd4d358ed6303a699c76b13a934a604d80991a5134be1e087969a5b349c4fa809b013234bc4f886df0e72333449587bf128e0e5c6964d2f8dbe34ba698cc0b11ad34be04d80990cfe1ce2696c09b013234ac3bd4b6596ca251a695c69b0dbe1cda694c6df0e71349e3e187af00f601dc2d285da95232a1434e8a909a4b2c544a24d238eee34861028d1f92a2216418a4d1d8d361a4268dca910e9934660e78d17872e17843bb8d0f970e236257cc097012a0424428c347027d1f0e687805900ba173c2db87af0b761f0c4f8885115f21ebc2b0809b012e025409f81410aaa344e294846299ff007c53ec3090e8d21463d785bb1a1e016402e85cf0b6e) (ReplayFast.packedGroup 6 0x36726d7c6ed07861e5a6d6c2fd0dda1ce26d1c02d006214c25dcc56717713686339861e9b3713ec2b1852e9b2b127c3c14d91879217643cc4d87840a30f46834d75938202226aec1b90abd33b65ec825a8fbb24e43ee4c3d969a0c52601c56d14c52fde3178c030c0d24b6016818b0d9123e63a18ced0a8123a601680310a651fe64f487d10f661ebc3fc86ef116b1e9c3ca47f98ff227a43e889f50f6627c43d786e51b0d1fe64f487d113ca1ecc4f887af0136026403c80770c8e195432c89ed139a1b9439c879d0c7e08fc6c847d18fa21fe44f447d3927a1f4c02b88b38402216e1c983148ff314843d7807900b6257c4ca86ef0f2a1df4348858d18791f4640185210b4a276427385370f6627c44f287af1322022c4ad864b0bd222d42ba811d0fa23254600892b126224a42038949122a254c45988f9117a14543178b290c6a15142a082cd15d2027c2e287df80ea03e43f189070ff11f463d989f113ca192c5fb8d0d10061ecc29085a50a6e276427387af13e222d42ba842313ca192c6008409012a026c2008465192a24ac4a488b30a2a24a44a9885b125a24bc46d887b1262245447c891311d210a421585e90c42264404c808b12b627b43438d5d0a8617143ef86310436034c6ca826f03ea182435080570fa224e43ee807505de1c542ee8d749b2b2644045895b068627440658a969aeb086c2f4864b1322026404a808b12b609bc0fa86090d421c2c02b87d112721f7403a82cb07b51f7e64a892d125e236c43d8931122a244c495894911d2192c4c8808b12b61b4c36b80750fbe24f43e98d750bce1c043828b131b2a015c0bc83dc9b2b0a841ec8d7f875a1e726bac08b12b617740e680570d420bcc38b4d5d8182200c214842b0f5e264404b80950116256c072853f013e04dc2f08343038e274454b8631064a1b4c1d683af1aba1e6a6b3c51316b2182a45ac9e5116a2762476c0e50a8922d62f4864b0c42139c29b899101360254045807700b226544ad807b192a300449889290802101c48a895319b223e445e8463165218d42a2844304360394574801b0a120fe44e885a11b2a05943dfc3c106811ece3df89ed1b3627a447688b5100614843d985a50f5e279432485e913b2139c04b809500ee01644af805d0f3e1e646d18d6719b218bc47a88f91292245445988c30a2a151406080d11ae9359e21083a9003614242d0874706de0592635ccef0a8123b645a88031b3614dc04d8095132a01ec6d048b58f7e27b43d9879f0f5e1e641d68d9b13d2368c6b388b3116a22dc4a4892f122a21e44878d7f11da27942f486490ae6272464c837f0f0a1a6c30486070e2207d417a8c6b139936961c08c989aff21ec3cf86b90f0a0dfc6bf86790ebd359e2b989c90a421ecc40185a518c22762579c79f0f291efe3d987a50cfe2bca3d9c7b30ada1efa59bc7a30eb91efe3df89ed1006366c3d985370cfe2cda3dfc5210f6613f403c805b12be265402e86fd1b4a1efc3698d670da230f26d5c69b1a670bd438b47c19a6a27523dfc8031b3627a44fa87b31b4a14dc6d58d99166e1a144f289cd0bd21a743df8cd90802181c4748949121e32d23dfc9f50d3a366c4f485e910061ecc6d285371b5618bc47a8949128e1efc3b987c11a6536ae3238b3699b3026c04a8cd89b53192430347bf93ea1ecc6d287bf0ee61a746b389e49b4f1c541e985e68f7f27d429087b309fa1ebc4af89950ed627543df87989b4b15b43d94ce59a6a0344672894e9b471b4c3ca4da18cf211ac23484130885367e2c687469b3b0c1c1a04d9b8f5e2af4336805900ba16e42b687630a42016402e85b909fa1d1c3d7807900ee1bbc3ca879d0f820cb41e54d998ada359a6cbcbe50a25364e49788b49b0b0dcc3a34abd8f3e34b2475c92f11d5200e4ee880313e2159c40189f11b0a14844ee85030f5e01e403b895f132a15642ab879f0f321d8419983cb0e8e0dbc6c98abc900324bc4004d959b062cf46c9c3f90b4136166c2880313e2277402c805d0ac616e26c2cd8513a227d44ee85210a061ebc2ac80e51b2636544ea876b075e357a6cac5210f5e2774281855712be265455e83f90b420dbc6c74d938a42340c4ee4d918f820f2a6afcd5f181d36164ee880313e2148428187af00b2257c02e85b90ac62c3c2ab8af9021e037c29883f31b092db62b08b6c9b1705dc2f04d5f9296217c193480390062772432c88310c92d2e5a58c94987b1d1c3488693090207c46af4b4b8bd22d2a401c80313da343440189ed0dbe1ebc4fa805900ba16e461e8d878e9624ac4a489470f2a34d46c34c3d900627b43238c3d13d21b945e94c3d8c9627942b08d64900730f42b08802987b14842818d8b0e8e1ebc29085030abe30f44018077132a15a46274d8f8f5e163c3cc4d8b8872362a6c6c0bb02c9362e61e89d9100627a45418931122a23e44f4864f08461d242b4844d1392362c3a08c5c9b17274404c80950c6a086c11389cd1b130d3c13b4c3d8a42140c3d78c3d1b0a140c1fc85a11b061d1a61ec7af0a421ecc2818c3c9b0b1d1c59ec95f132a2cf26c1c07700b20c1c1858164987b01dc4af89950e8e140c2af810f060e0c2461e8481003d340e281874699ff0e5c18b4cfb8e7e303a401c521100633ec67f89e90a0627d4541892b1292251c69a8d0299ff33ec3d785210a06))) (q (q (ReplayFast.packedGroup 6 0x361a00fc987003d24864bb8920923f25cc48f491d92d6247248dc98f123524564c58914920f258c483490193062402472c97f11c923864b388e091a725bc46948cf92f6233a044c95f0111232e4af88ca91932574464403d805600f2019c957006521d60108874924b00bc70a492385a639aa026c02b0099011e0468046809302340244047806a011a024c035009102264ac8088802f005c0444015802a0222009c0130111007e4de801e924326b400f491f9352007a48ec9a1003d246e4e2801e922b270400f49079332007a480c9b9003d23964da801e91c3267400f48d3934a007a467c9b1003d232e4ca801e9193264c00f407f80fe007a03ec07d003d010e021801e8083010400f403d807a007a019c033003d21d64aa801e8103020400f403f807e007a02bc87500ad002e43a800a8ff721d43fd407591a601d23dcc8d30f71228e46988a28faf241c3eb47bb920e1eea3dac9070f6922ae48388aa9057241c41547b1924e1ec2410c92710411fde49387f68fdf249c3f747cf924e1f3a443c93d110d231649e8900913f24f444f483d927a20f240fc93d103d1fb649e87ec910b24e4442483b927220ea412c93910491fce49c87f2903324bc40c4811925e2042457c9491239124e4a484929027252440947e992921fa2453c949119521a64a48868902f254c40b47e392a61f8a441c95311911f9644187e48157220c055486f910621ba402c8831009203e470880e82f723840bd488b91c2233a444c8e111890fc648a83f085a3245416841e5922a07923b7c93f0edd221e49d876e910b24dc3b7484792861dba422c9410edd1d0e49287429037248c3a14819923e1d0a40bc91b0e85205649087428be723942f944f9915e13e2249c8a709250fc644483f0902722141f84811910e0fc2407c88b07e10b4642382d0854f211415341e5903207923f4c81703c91f9640d81e48fc720540f241a9902606a20bdc81102f51f6e407817a81571fa405540758fca01d23ebc7e300e9015e3ed80568fab1f5402b47bb8fae015a005c7bb00151ee63dc800a8f6b1ed400547b18f62002a5fbc5e917ed2ba601b8ae8952f00e454b47a9804e1ea25a4c5e916911d961a487649b8f010c6e34dcd86123732704c3491c11341e3268d0699d31e846744b0d80862c3207dc03701f50bde04882f681ab009406a4209804e082207ec03701f903e601b80f8846700e41194231807208c2216c03b085910be01d842e881b00a4206440b8052102a023c023008d137604984dc8093008c0244e6f8cf233d270ac2ab1c2939ae04c8e6a95f315ac57c4cad8cde32b2620c0311881313e01f8c4e8887010c22144e38136138a06fc02d01bd038601680e081c700b4071430181320c02182c0990609074e04b81d2809b00f402641d5812e0752582c0431609044e01f8112822b00fc08a4119807e046208bc03f022d093e020824e84930104124411b807e046a181c09906050866017821883a3025c0e8424d80820932128c04104a1092e020824a884300c42104217805e085a10ac02f0429084e01782129c2f00b470b43a980620ea2736c67b0ec51ea62f485ef0be2002c10487a912722072735c2a9060539a61838dd09ccf01a41d54e6588fe1662731c47f0d2d398622086449cbf11fc3484e5d88fe1bc43484e5b998227f272cc47f09a5395e2818556928f251c3a74e5580960502729c68b0c31394618a8853925e214a727c6bb0d22125c30b4947928e24aa726c18306ed392e0db83769c93030c0914e478d6a1adc0354e4595421e12721c28906e91f763ee80749c8313542f24e3f8382179a71ec2a3062938ee1cf87769c730b3c16683249c6f03341cf83169c6b0a2415e4e3399121c5a3ecc05711a61f62718c4ef0a8138be3a086069c5b1a6c30e49139226245446e4e2b81de0ca467885469c532e1c45f4ddd9bba1c3a713c21b01ca0ca2712c5e9148d388e21c8c6697fb2ff403a4c7d98fa002a710c28d05cd224649388909c3f0b1416183249bfb07d46fe4e1d86fe0dd2447c93d111d386e342875e8ecb1a142b987649c331a146034e17815e05fc0714e1583d2085a709c04b026d3846377863e9c1f07bc0f683749c1b1a6c30c4e0b884618f2704c04b0ae604fa703c7690ee5251e4a489470ee93816377879c9c071b4c3ce4e0185b60df26ffc22d0be218c26fec69b0c3d37ee34285670ec937e614783749bef10c42ad4df583ea0c52693c30f1a4d37ce2e7879c9be310046f6c4231bd937be2008ded89aa118a6f5c67b0ebd37a634e8dde9bcf1a1467a4de58d0a1d8a6f1c47d07fd37862778a449bbf1c446eec7751bb72e1c4874dd98836185a6ebc37d06ea060455d4dd58d721a4a363c69b0d251b1636386c4912b24e444a4dd38dde29226e8c23f0671373e32b8cb49b9b09141a04dcb89fa16943c38c531b93166415d818115ee01aa5d8c4370c8522f60e78cc107ae2ec445e4d8b9296236c6c587769b8f0efc5824dc595d60c526e1c5af0b5a01aa6e0c26b04d211aa6dfc5c30bca36f625785409b77019c03483a498570d1c0848c2b027e11446dd8760985706140e881b1035e30ac2ac4dbb8ab615743a2879106752d26325874d169218d26dcc0310c3536de3d18ac89b6b0ebc192491d923a1d0a6d9c20d0c3136c63d18bb897a301045e84d9d8782) (ReplayFast.packedGroup 6 0x328a80bc4db0bbd4056285830b0e8d404e13d835aa023051c2bf500f885e1522806c0f90a91402e0db859ea013091c322500784820ce2802c17f015e037a801c17f0a65400643488789fff050c7fc4ffd8cc62f4a7fdc6b90f113fe61c0835c9fef1d3c068892b178a3552638c38b18e13fd60fb8f9885330e3c3ba829906b53fce06d81909fe3123c55a4fef8ca6089c7f6caa90e993fae1c38c989fd3321c2894fe789f614c27f2c85912a234d27f1c19d014a053a7f0c41d0a613f7e0f587469fbb068c0cc81269fb7069c2e18a929fb317a4326860a85930b2413f4fd79012053a7eacb67062d3f4e00a88e09fa3005448a4fcf8e9e26fa775ceeb01a93f363a78fcb92563f265c38d349f8f3eac4a74fc583b60a5c13f4fc38fe603e27e0c09f09e6150a7dfc41d0c3d3ef642b8bbb02493eee20e852a9f7313cc05285429f6f06642f04fb588023ece33c861a9f63201c6324faf8a0615ac7954ac789da2b1a7d6c4bb0a813eae3e485e09f5313542ef4fa78f0e1e143678ac09f4b1f745498f9b15ba144c204840718ca032463e4fa38fba2a4c7d18f9b15b93e8e06780c518ca100c63e4fa18872157a7cfc5ed0bd631f27cecb5b1f3713ac2768c7c9f331f743f087b1080631927cbc1ed05213e5606980cb18ca1f543d58f938f9e0884023825a9f230e047b44f8f8d72186269fc5731a7d3e3606883811f1722e46514f89902e239c3044eef8ad63bba7c3c1091f0b15a421c855a9f070234048825e9f0309ec3494f7f858e0b3412c4f778e9e24ac5a88f769efb0f9c4574f7b8e9e24ac5a88add0a363cf42048c649ef31f7463284090a353dde3ee87e118ca100c3d88f7589da032c56e440389d6100c2894ec5864e38e476280fa9ee715a42ac4f7189ca205a57cc9d113922be44ee4cb9997204da6bdc5671af53dbe26d85e29edb1ae43c14f6b8ae635ea7b4c0d119322f2418b4f67850e1a4a7b2c4e70a853d8e1c081c707ad3d8627388189ebf07342f04f5d87163d6e06983169eb3005c00980409eab1ac47aa4f578d7a18727aac65f0c313d4e34f84db0e1d3d463f680d49e9f081432c8b1f963e0c527a6c2050c1d37263c387831b92166a6e5c5a50f0e1e0c15d84fd11d2372c7a6818b00d62bdc2cf80af1d0d3d3627e85a51e9715b42974f49880207d47a3c6b90c393d0e0688f429e8b0c643a085110c153d0e5ad88bb10b235525bdcb7b12a53d060688b5716b53cfe33c8b7c9e7b13ac27687aa9e7713dc3d84f398b5e2a8279bc6ad00ae241279ac5630eb93cce4f389b715693cc61028d089e5f073c0934d0997862f143058d0906313cb627d85651e5704242ac4f2989ea22ba793c22504422a52792c7dd11193c8e0fa8c689e43186c30b82b904253c7e084833a9e3b0e2410083149e3722544464f1985ea31ea78ac6b91e2a370c3c14f1789ee13d40a48a949e2b1b3c3c282b7055a18743498697082e132c6214f138d223c463c1878515ee3c22787c4011e1b07d430d4f0b8d721e0c3c2861709463c260c785b29e0f0bd41ea4f05829e03543f7880a9e071fac06a4f018d72185a77fc6610c793bf635c8efb883a187277cc56f08c1047e08f85e09def03543da87f09deb121c2384ef38c8e1822778c5711ddf0d1c3b04eed82962ab2775c7ef0fa93ba62b68d7a9dcf024c04785e49dcb1a6c65987849dc70d1c6044ee18bd21bbc51d4edf840a3b6a76eca530b7a297276dc38116e927864f08017002600544674ed9902e2dc276bc2f512753b56206800b1125227644e888c9d8f0fb425785150a26032c2468ec69ba717a46e94ed395a22952768c5e90dde297a767c74f14c53b360cb80a502de0532765c3470ebd3b262f485ed09693b1e206888d112a1eac2f8842e9d8b1fdc3f04ec38612092a760c69b0f053aee2f685eb0bd200ec65180cb1d753afe3a1885912a53af65e28952896b00ec25a8ebb885e002c44d4eb98812144a75bc5e9115d3ad645785e914a93ace52285bd14853ac63778a549d5f227c2384ead89de150a4a9c38112a53aae14186949d5314c41f9855a9d4f175c2ec80169d4b130c26684689d470ebc1c383d49baf0a3c6eb4ea189b6136455a4e9f88a6116439a4e9d81de151a74dc1b702cd3a6616f82e303e53a5e12186449d2b391c3484e93810e1324748c699055e0a42747c6690c793a36031805f0b6e23a2745c043007e156a744c4cd08853a1e0db81649b7300bc6dc4e858e421c9c3484e8389fe1d1a740c1bb022939fe39f85431cfb33c41944e7b8832118a73cc1bb023539de32b865b14d539d6006800f062139ce4cc8a289ce328040778a269cd700740f884830d3138564de87729b0f27142db852a938b14c40c6852a931f1ebc2d1898e9383043c19d49bd8ed21dac51b49b987ea10544d249b58c7e113432249b1871a1dac34e899917ce1dd24d6c311007e010419f49a980860104322453d8a7a0ca24d2c691055e1b424d0c6930c3a24f60f4893c933b196c3a64999840a2c724cac6491431264e51483471405263e2c485a7055e01aa4bdcc65032e1f724acc56d12ab19b43b14953840a0c524a4c3af07a9250e24083fe928315b449fc6790ec50abe34882af0d3124f6155821292770ebc1138939864a2ecc1ea4937844e09746608046925f080c58949138bc6244c38b49278c9a)) (q (ReplayFast.packedGroup 6 0x96258cc011001e003458c86790d0a19b433f897f22b72384480801f21eb1a7487a5159921e44f65c38d3c963336e44bf8361224225cc018802b0022003c006856708ce1d743b18423087224042f4913d01a2258c1a4834711c225ac102864d072e089c58c8314a27b0e5c18b8853129644f28abc5ed1559252617a89489957139c0688cab1981454e102915185ea4536728887b07a944a6030805f2251452e1c090fea26f050409e81ad03a140a6018802b00c6119c814846a94f70814470436192ee003400780112296246c8a6836100be00b40158a7b226e0c1c4b58e7922a225cc5628963223644aa8a8c745226944de006800f0022452c48d836114f61d1402f8063226e17548a951378022003400783612296246c53d879f22a21e5c2689136a2a30d84006800f0022452c48d8a7b037a45440449155878e39d28a8c793001e3a4a53dd1510e8a017c0318a7b22a744d42d951518f3e1e6457982e5078a453e37a8088a29b1d14008800f001a16ec2de88cf0f3e2bcc3cc82e514f60f141b7914d011129ee579879f0f320b943a2895f00c2017c0318e750792022453d914d899616828a5c3610e8a017c03187710b7244d62b68da29f670e5c2f38d0f0ef50d864bb87450022003c00688e912e6139c1b0891b1f6644d28a3c69d003d3ece183896f12e634d44a58d9310a62d6c4b183471f6625fc4a98e1912cd44d63a288e912e60034007801106c2246c4bb896b226a23dc4b19147130e19fc8a4c5730eb9451e4b98fb312fe1a74273895d12ae00841cb877b1296364c7288ca30a264516563820703fe034c8a1c4092283101c55648f789ce03bc0e788f711762d6a89ac00d001e00441b0891b12ee1d14474897309ce0184031913d129644d440c87a31f6625fc36885e9130619b4377863f0d221a4c31e82db098e02241488483078a17543ce4fb3806200bc7d9513f85ea238289ac00d001e00441b0891b0e8a23a44b9913d1296364c4bb805f005a00ac3b488cf226644d46308963026e1d6409c513d80620044007800d005e0e5c3bd869b0f46187400f869d12fd44ee34d869d0c3a25fa89cc817128944de37b8088958b139c56251358e8a39e408d81b30b3544ce3a281d10356446c2cd5131895e3aea897c1c10bc144b6264859e86c3018402f879f0f0e0d84894c30707490d863cf878712ee1d14474897309ce017c008800f001a25ac8948e7506c21e6473c911b225a2b14483512d805a00ac895c573027144a63cf87870e8a0044007800d0b7616f45798799119e0d84172859b224f06d41e548f7900a23da892c3ad22471bdc3cb51218e8a158c6d1511f8dde260a88ec1af0f31446e0d881d0a233074409b51178d520e643bd51158d7a1aec0355113844e17bc19480f50f6133be2a28cef0c69444633f846aa21f0fec2608442a21b10a42158a9497bf1e143c18619031e2f7a885c8650e8544266e585a50f0e1e0c1d083a3094a01aa883c3ad06ed44162748b5aa207056c2cf51018b76150287fc4e701a222e428b50fd87e6110a87dc5c31d3943e61938acb9596217287bc377055a0df287ac397124d43ce1c38ed6a1e31c3c877cb430e9943b617a865b0e2943ae1cb90e9840a3942873c74701620c3402150e59b9e438e5e1890ea1c30e6c0e483dca1bf0c9c86783b70fb943761e08374a1b71224205509fa13e181a555c1ff155543662f688aea1af00ec55990d0a1ab181c56a894d0ee52d5618b8b550a29434e0d98112a1a312e40d38a92a19f0c9c1658328a19b030c18b50cb8cb21d32864c41920a5431e00a8017007d43162788c7ca18700b40188534a1832d347ec50bf89d215fa85ec0ad01bd42ee7e2835aa17303447ea50b795d60c5a85ac655142d42ce0ee8208824b03440924fbd804a008c5cb8b351f7a2582858c805118d42be2f7881892071f6448150ad900e3f8a855c945110615ea854c86f12a1429e0a5814701a942965ae881aa1470bbc1ea50a189ce284284fcad51029096e102825aa13b024c048871497231b345c8509b9f0608144f15099805e00c47a35097807600dc2a250958fba424e3e58046a123015c456508f88121a7c7a6508d92a62972845c0d10a2d422631787410a810e461c7839118ca1a8c3b9439187221dda803c309200d0e3e1c786a50ee9421e2008cb0a10b1a7c38b5083839e0f6a840c4ed013e2b7283fc5f1044218c283ec6b90cc641ee80d8692a0f3166c83bd0050a6541d63318bc093333f944cc50739f6a144a838c1f520d541be0e7906d9f8e34d2835c679176d41a63e787d4a0cf073c06a50658f8e238a831c4d909b6071c1d88ab4a0c3177c0cd85e6a0bf050c2d0505d89b61244387505b8cea186282cc27b02860d7a82bc0c11fa9415620e905389f615842955051813e03ea827c2c504b9413627e85a50a5d412e2b0852ea09315cc49f504780d6125c2cf50458cf218625f3cbe7062d410e2788540a0830094013831aa07f34d468785dea07b024c750490392061aaa81dc6610ec540e627788aea06f108c81ac4e70a8140ce3368bd292ab15cc4aa4851821215ac42850318d2240be3be85989533159c54c502d87023c1a815c327144d40a626084e2a04f15b47dd500ba0161662812c41d204719d4810c6b10c2d407e3f780d4a03b187449e8696a03724f430c501981a6) (ReplayFast.packedGroup 6 0x45e449a87c7154e007c179839307a9462e8c18745006200b4008800f001a368c29985a5119e179c2ef81cf0b7a462a88fd19b0022003c0069179231e2a9c00f83ad0f3a1b4c8c09183231e0044007800d06c224543a28031005a447c48f8da30a6616942b0856f119e25dc48391a18b7a2f3a88fd19b075a0ed44ae8957076e0044007800d154e007c88f873f0f3a1b4c1b0891522f224c46b0892b178a463c0188021005e461c388869b0c3a25fc3508ea101a62b728c3c011001e0034553801f12ba255c01082f3079a3d6c750511f801e0034008919b075a0edc1da879d0da645e44988d6112562f145e18929231e2a9c00f8031005e447c4b991a109b2461c4bf861b0c3a19f434d8cb511c146868cd83ad0f3a1b4c008800f001a45e48c78aa72302007a8c3c95d12ae2a4c3ee91a0a30324cc3e489311ac21c541e885e6a23f460c8cd83ad0f320ed43ce8011001e00348bc89290e8a368c8c3897f223e205c8c085611241447e2f4911ea3430044007800d1c922a9c00f895d12ae00848d08f9f0d421a7c40b8c651f36034c8d2c1ff06314686724918f12ae00847cf88170c1207fc7cd519d89b23e928cdd183001e01848cd869b233e46843c1919d0d221a5c37b91a386ce0a428cec01100c646728d0d19f063e003c006878d0d260d9c188519fa306004403187850f121e34348919d89921624241519ba2f224cc3e485bb1ebe0044007800d154e007c8c79179126235844948aa5232e017c88d89350f8e302c49588a7178a2d442dd8e4912ba255c010919b05e61c5c26c839307aa0f741d7919d076e073c4678a930fc20c5c18a88090fda03540fd814d09d21ec42be83e30a25467600680550b760c7c8c18e4912ba255c016802b004217542e789770236460466085430a82258c07b813915261f842b7888f12e6144c1f083150f6207f4206519b8022003c0068aa7003e463c8bc89311ac224a4552919712661f242dd85df0022003c006917912661f242dd8aa7003e255c010903d2333071c2f0519785de38e438851838022003c006891b230645e48cad13d1255464e1c387749c930044007800d06c224548c7875312562f14724891d060e25bc3a28381219a0c5c4b180cb123e15bc6d151898df60222840c38d128d39263a28011001e003472480f501ce24844b19081123e15946d150818022003c0068361122a4204724c011001e00343a28e4922f224a45528c0b064e0eb48c4891f1b4615844bb84f30a8646462dd8798a31f0044007800d154e007c1b0891522ab191c32a9154a31b032c18b4e499c9225cc8c4c011001e00341b08f7512293926008800f001a0d8448a917912522a94867832712662eec6058aa7003e1d14018802d1b4614cc8c3897f0caa462448d85a5119e13dc8c685bd1242159448381cf1c914636008800f001a2f3c2a1918b92c6159449051898022003c0068361122a2a9c00f865522f224cc3e4892b170e2f0c49a895d12ae00848c187730ef61cf439f860905420e7c18991850156177c0cf8ea0a30f1d14018802d0a6645e449987c912562e1c008800f001a2a9c00f895d12ae0084017861b0c3a191c34d877d12361dec1ce839f230a177c2f081991d4146161d68011001e0034553801f06c224544ab80210b76069c3ce903d0da643c28c1c011001e0034553801f227700c4017913a9ceb101c289485b840e216a553caa70e8a0044007800d0f42246c8bc892b170e460c69a8e750f22234c3b483c506de0f0c46785a108fe02228c1caa7001a003c00887a1123634d473a88d30ed2233c36f83970f3a1dec2ea85d30d360224746c28d0d2539d6553800d001e00443d08c0f123532e66b7874e954f45e44958b87001a003c00889291972246c73a8977154e25fc36f87970f2a06f41b089151d1a174c0448daf05ba25bc1c3876b0d8e251a746c00d001e004448d8745119e3a34277876922fa25ca73ac6df0f2e1e540de8011001e00342eb80891a6a36bc4694cb999721b7c3cb832d0f2a06f48c185d7011236bc73a518399721b7c3cb832d12d60eb4552832504360c9c60587950b760044007800d12ba255c010897701ea03dc8c0854108461914480822f045a44328c0c745006200b4008800f001a13bc27388cf123e16942994aa799721b7c3cb832d12d60eb4008800f001a00c4017861b0cee197c4708901044e0c945539178a2ff073c483517d970e1dcc8bdcb51115e17ec28951798022003c006836122e71d3c48a51559b7225fa65ccac922e64554016800d0022003c1b0891500be00ac37587950b76175c2e9911b12ee233c277874f19ce24a465c8962a2ef19641028ca0a2eb06f40db8378a2ab02246d79154a2e70f141e48e74a23b446c88e81d0a2e3017c016802b226d45be07281c1026d45b6358861ca2d73d944bb5169839e459e1eb8d6d10f5459637686eb0111448602f802d0056050409e810703a12c662f585ed0f550d86006800f00222c6448d879f06c12df6030802b005e09d413c82d506050d861b0912116f9458e45c851aa2c315ac894c3490ec14486323800d001e004458c891b06c2159c33c86850cda19fc3b0897f11c2240400f8205224223c4683869b0f0a0dfc894831512d62154113883522bf0bd412c512186c244844b9883910b20c640688963068e25ac17a915d844e)))) (q (q (q (ReplayFast.packedGroup 6 0x462400f890122aa2a0c4958931178a35845728315062e37fc2b4912121860d344b982531eb6032c8ef87110e2a0a8c81e51df950624cc3e4893115ca25744ab802107a20bcc7508f770f52179425c862ea27f23444b1896b227e477c193513f8022003c006885f10ca21ec49a83d522e60044007800d0ad636c4890801f069244fa8efc8d112c600b401591dd81ca15a409c51db80be0744468896300c20044007800d12360eac8a7856911a2258c4b5802d00560044007800d224204e407291db1a2624528edc39711a2258c4b58011001e00341a488e1064e217c60d887b1e0e007a8ecc94b12a2214c42f87c7062a324c19151898df246228a7c96b06c20044007800d075a0ebc4698375229e1e728ebcd4510f1475616d8692a3a70a341e1837ca3a30e5c017887b10f2214c5c383151536081434d904512fd473e09c811b1cf206e43cc51cd876e03dc1934f5b872a3d6a8e5c1c1027131b61d78c6ca29f0b7c8a751c992d614dc1b08011001e0034072811b03660c9c0dc83af238f0ddc46941ad805a00ac006813d028206b408d51c58bd224028e1c66f0ec53fc61d5837699bb0a341be48d18022003c0068cdd122a25ac08e834f005600bc0e7874f125224d455287c71fe2246c468832507b6086c174826f11c20bd411389871306339c8e0c5bb1af12346006800f00223fc448d8cdd122a339c468891f2316233c2de91bf924223de27d85611b4523464b583b512ba255c1db8011001e003466e891519ce073c3a789330f92179c25887d711a224ac5a888f716b613a42e551bd8b7a33027f8c011001e003466e891512d61d3c49a87c712661f244958bc5170e073c1cb8e37062a326463b83b5076e073c4ae89570042339c3bd85e709623fc266ec011001e003466e891b19f646f448f4cfb872e034418b885710a62d744a58cfb0a2946f666e91bb8ada46d266ec00d0022003c66e89210ace1e7c08e87610eba1a141a551b992d60d8402f8011001e00341d683af11a61e7c3cb87990b9e175c2ec8e9b01120b7c1be4cdd839e25ac008800f001a03bc47b891f2316233c27785bd19b923de47b896a9173034445c8c60a36f1a743bd51b580be00c401680630a62430c27e85b6a3672f9c3ba51b1806200bc323861aa35f02840a651ad8e9e467e6648544a31f1ac4018802f0cee187a8c5c031005a461e2d2918589fa14ca8bcc91f2233158c831c4fb1b453fa62f488f8965f25fc59789829f6f0a340444e498b8a3eda5cdc0f70a850e463b58390954f205c49448e9844e2e6c4ce4361806200bc474896706c225fc33e861a86c30044007800d22f224ac5e28e49123a0c1c4b78c6907020d8449a87c7126235848c78aa7003e1d144ab8021040e418c1778fe90e1e44641eb83b3230e40f448f8c711b46460e2b78962a23325744ab8021039a071c7504fe9801e00340088e49123a45e44958bc5060e25bc634820720c607fc1b089311ac22a9c00f918f1ea624cc3e48b5112ba255c01086050e16462c2f38973039a3fa2831c00f001a0044724891d060e25bc1c0836122f224d43e389311ac2463c553801f12ba255c01083dd0e2a0f540e6906291d30d848bc89311ac224ac5e28011001e0034724891d060e25bc8c78aa7003e00c401782f512a61c44716897e86c30044007800d06c224548bc8e49123a0c1c4b7838100c2017c1d286d311d224d43e39183230a258c88c879d0f2e1df48cf5119801a00440078e49123a0cb488c51859932339c6aac3ad191316ec3ce48e99aaa258c3a288e912e645e44948c0b001a00440078e49123a46148b58c890da645e44958bc5001a00440078e49123a0c1c4b7874511d225cc7ae89350f8e24c46b09183231e2a9c00f895700c2017c01083a50f121a6c387871105de0bcc81e8f6387663d8a644d17912562f140068011001e392448e830712de1d1447489731eba35544b1918300c2017c1d28c8922f224d43e389311ac224ac5e2800d0022003c724891d060e25bc8c78aa7003e255c01091ad0686238417a902d1e3a1c5c1d883b3207946b602f802d0056446409b911b0f3945ae072810922d544660068011001e392448e805f005a00ac88c5185a2f224ac5e2800d0022003c724891d060e25bc3a288e912e63d746aa89632306018402f802d005616ec1d287890d364614369879d065a44661e4833522314616007800d0022392448e830712de0e048bc89350f8e24c46b0918f154e007c38787110bba0bbc179918507ad35563a288e912e645e44958bc50022003c0068e49123a0c1c4b780d11aa905de1ed817707a9469e2468cb0a337447c1eb81751945447e0bc8ca29c93469c008800f001a45e44948aa5223e0c9c072832523362a9c00f874512ae008472491a9235a40f407b80eb12423dcc4b151ada23e45e449a87c7235707341ca83d6a353086c030802b005e0afc111822f0606259c4c1867104e53926008800f001a0d8448a917912661f248c58973234e24a4552911f064e0c944958bc516a239248c78aa7003e25744ab8031004200bc2f385df0336073c0e691ab1c3e0f4c18a81d91f3212f42e190f101f61a6c8d487f4a3570044007800d22f224a455289311ac2463c553801f12ba255c0188021005e1c5438b8e39097a1a6c54991a98c3a2acc34f897ea34f447c008800f001a) (ReplayFast.packedGroup 6 0x447616183d49cf30044006800f231e007c73c911ba132246a861c4ed115d418e34182729fe3179c25884dc9f5300c4017916c9cf31d3c4958b8722761dea73ac70b07b9237e46f887e92d703bc7b2493b9cea1ec2468c7690eed1c763d28bcc8a9713a428a41ad9b2632c20a8c54b11a2258c016802b0022003c00681ad11a6054438e893b12d60f14861493b82a223444b18571127525ae88d800d0022003c0d688d302a21c744688963005a00ac4b581391f5204da4b5d11b12d6219449a800d0022003c0d688d30a9639e40d9879920c61e727d4c36100c2017c3ac87970f323ea40db8ff0a2370034008800f035a234c0a8871d0a9623444b1802d0056430e08d912a92d70034008800f035a234c0a8871d11a2258c016802b12d644aa7d4c36100be018c2ea81b70b660df4345878292d70544006854b12ee018402f811b1cf206e48e491210f311c761b0806100be07440d781ab227e44720a8c00d0022003c0d688d30a9625dc468896306c2018402f802d005624543a78929126624d455287c90f8e1c7488d83ad02a2247c4b58139038207440d585e1238e0dda4b5c71d001a00440078151123e430c48a854b12ee1d3c4948aa5126a1f1c88d83ad00c2017c73c91c907561e043cc4151801a004400781ad122a1d3c4948aa5126a1f1c38e911b1f5205442a58977001a0044007891512d61d3c4948aa5126a1f1c38e911b1f5224cc3e488d112c600b401580e501ea0c8409c91cf225d446e4b588d112c6017c016802b064e039488d81389f5325ac4688963005a00ac1da8e1f219e0f6c07291ca8e3b25ac2a589770022003c00689150e9e24cc3e4892918162a944688963230625cc38e8253069a3ea48b783b504460c928b7c96b0a9625dc3a7892b178a22cc7ad8929154a473449987c916a225744ab802115263ddc5598005043e469c1928329239e177a7d4c4e7005a00ac2e18dbf22de3d9238ec54b230625cc4b589770022003c00689150e9e24d43e389330f9224a46058aa512ce1c741da8e1f064a0f5411791a9072e260c48d91c11f511c764b3896b0a9625dc008800f001a24543a7892b178a460c4b98f5b12522a948e689350f8e24cc3e48c0b035a234c1b08061005600bc38e8327064a03d410d91db23ba0764116831513060dfc1cb8671123609cc7d485bb1af2248c18183c306e93ea6273854108463ea28eec4e70e9e24a4605895d12ae00847bb85c30a82443463fc42518fe08ca8edc3931a970c54462c29b07a91c762a5918312d625dc008800f001a24543a7892b178a25cc7ad84e712522a948e689330f92302c4988ae5035a25744ab8021075a054407a8321239e15042118fa9120244342158a930f7a202444f88c5029a352c38e8796a3a32dd43f2c7e507260a0238ec031005600bc3698dff0c8e193c3258465130e25fc38e861e9a970044007800d122a1d3c49584e70be222bc4948c0b0a8210a421588a7178a2e1c5a88d4b12361e9c1cb86fd062a1dec65881ff03f612443554d4b89ce1dc4423857d1a9632c27d4c031005619c47d48464a39f0eb43a7893115ca24ac5a8895d12ae16ec29f8fdb1962473c7028982a39f255c01091cf0be20f9c63e51cf9c0618e20a8c96b0a9625dc3a7892b178a3d6c2738929154a473449a8c0b16a225744ab802106523d942a285bd1fb6170c40487e102a222648e78cb107c22a5c21751cf819602aa8c1c8d12305471e1d585bd2316233a8aac37f06ed446e0e081d1035e06ac8aa4b2f872a07348b341ad91a2258c008800f001a06b448f856f001a004400781ad123e24ec8e389149277152c468896300be00b4015800d236a1e7c88e91ce835b25ac1d7854b11a2258c016802b0022003c006911b035a471c4c5834911c224ec48d876b1abe474407291cb18d924ee008800f001a23444b1854b223606b48e3898b069223841c0896b075e1e7c3ae867f003e0bd449d9153165d471e030805f06a60e941c0896b075e152c4bb88d112c600b4015874f22ce24a40e08aa5239204e288dc8d112c6446c3a78573131546e614b8aaca23723444b1857312d60e044958bc5062a152c4bb83af12522a9419281d9043647347ad89350f8e302c273895d12ae00ac008800f00420034017891507aa0ba414d8e1f04aa3ddc4b385c304e61504338842b1201152e46889630ad223444b1854b020e25ac1b0806100be00c4016802b0022003c006802f0272070488d81af0356157421187990f3a1b4c8e38c6d22aa234c1be837720c61a2c1d589310dbe1bbc30e91b915ca24044bf8a7f17c5471e2a588d112c6041c015802d027206bc02f911b0f321e740068011001e06ac43d8879175e2e1c831896f1a6a246c3cf9172a0c70d84030805f0022003c006837707561b7c377879f003e418c480515592d60d84008800f001a0f5c636837f238d3f9e2b28fe6a29f19ac31f495f8ed2303a2a5c36111a2258c02f81d112be152c3a3513f86ee44863cf83aaa0c72a0c48a454b805a00ac2a585510271257e468896323b6418c02f81d112be018c890837f229e44fc4c5856b0f3e2bcc3cc8787160a395c2d950638aca418a89fc8d112c625ac016802b0e9e24a455291dd064d44864b591db00be0744468896312ae00440078021001a44fc1d683b5076e46e48a787990f3a24543c087a10da6)) (q (ReplayFast.packedGroup 6 0xb7c8e751199b7225fc008800f001a21ec43e8baf1ac21d4c6e7898b0d3a1e7c48d496f96fa0044007800d12de238284cc011001e003447081cf18f60f5c17a83ad130e23dc8b2879c92df25bc6dc897f0c9a254c5e2892b0ea6262c2b3802f10aa2b9428181511b7225fc2f485cf0aae156421183331c0618ba5becb7d12de0e04008800f001a23844678b7d12de36e44bf85e90eda36e44bf8011001e00344a98f4f109e205c4c584e922f138061d68798983b0e044934b7d82a20f04006805f0c4223dc0b38011001e233c6dc897f11c21934017815116fa215c5e28b5d12561d4c4c583472232241c882897296fb0044007800d11c200bc6dc897f02a20d841028b7d068e4464483897301a2455418e4b7d8c420d84007913f1c02092a47bc15106c2003c041811122d904be088834080c716f47e0402f8022003c0069171122a477c017801f16fa23846dc897f0caa1d4c4988d61126a1f1c4948c0b11ee25cc0a88361025e25dc27380630846151460e80e513060cec21b909880c70044007800d003e0bd46dc897f0caa00c4015806308ca135438b90ed0d361b4c271815100c2003c04384c3097e1e7434a83c1052104be008800f001a007c17a80310056018c097846508ce13542b490ed09c6241c3699083098635fa097cdb912fe05441b08011001e0034211843508724264480833904362d22044c4d508c900be044896f001e0034008838122e224546dc897f11ee25cc0a88361025e00bc8f8833b067224ac5e28953062e259c068823b23ca258a017c96f001e0034008838123be45c448a8db912fe00ac01783ad0e9e3d3c49a89670f8e09e417483d4a13342640a8412fa3be0044007800d22e2245447b8973006200ac26f8465084610d421b89771202139c3a78cc9183902268ef803100560044007800d025e24848b5808909be10d4232516b8022003c0069171122a23dc4b9815106c247c419d8933177647e2044c151077e0ef4044412f91ee25cc008800f001a45c448a874f1252302c27391df02a20d8409784230a8a3074072898306760cf41238437077e0222097c53712e60544018802d0056119423384df0aea04bc09b810522d602242dd86ed077a1e7260ecdb912fe05441b085451692039460e51f982a20044007800d01ca042465b8906a3cb041404451e38e7e30028efc011001e00348b889150c8e1d4c498883512562f145e188f712e6477c4c391e30d06259a8f1c6471b7225fc008800f001a081433489011fb210247cac4071b7225fc102895d12ae008418c88b301a23e528efc011001e00348b889150c8e1d4c4948c0b126220d44958bc51b7225fc47b897302a20d8437e91df11c21a1c10282f512a60964469821b06720efc1de80890de2478a8efc6fd0022003c0069171122a191c3a98929181624c457288f712e605441b091df120247e48f283391b7225fc2f48151001a086c11d86310da61e742dd81bb22d602242eb8e80a3f31bf449a87c702a20184016802b005e0eb48e0826f066e0f044b7838121720f5c4b181c11c25477e0a8836100c200ac01791dea2e345c4007800d0022054447b897306c204748fb833b19f6246c3cf87610ace3a043cc51f782a20eb41e08f9112dd45c64b1857322e147d667d890691ef0044006800f11ee46ec48d879f0ada1d828ddc771237547a63d186df1a5d23de008800d001e24548f48907039e47d447b897723ee246c8c58bcb119d47de0a88361072e459c1d6833aa3eb0034008800f23d247b48df51f38f421e628f7c92b170e003c006801100c2017c3b883ab23de257c46751f19b7225fc0a883610ea6325432c89831ba2259a8f7c3610022003c006892b170e34d446991e706e947b6072800f001a00441b0806100be14dc3a78115125624a40dc81b3170e302c8f588cf2316246c1d583771a6a25ba8f5c4ef0b7a150a097c15106c2017c09781d1035e0cea8f4c05f005a00ac8c7c56f226d46260079189231d479e8e58fb6a3cb05441b0833aa3c705441b0833d0c8a0394211844112ee47862738544a3bf08fc6e891c104dd2e2e5c5874ea3bb16648eac4d10d21473e04491cb8dea174c3ce51c98dde19128e3c3370abd470616b8302a363092c17191d4a3531e743908798a1330f1c1e480889b7342646dc513b87aa1f1c45d4e2d85c2092a6dcce2d131600c40178db9130e19cc30d4db99b720eb489d4db99c5a262c37e8db8a31f0b8c1254fa985ea0e5c6ef4db99b7219848c7815106c200343a38fa906720d041a387570f3215447404fa98022003c031824b010e0b8c16d879d1f521a628c7d18f02a144ee006800f0022246c89d86fd1c5a262c0a883c112de1dac54d89510f8e40b44b3918f868a19ec5be51838eea45be5c38878a2371d4c4988d6119693ea62c984829c5b00c40178e2d1306198c30d4e7984360d02716c031005e38b4008800f001a39e447091b10e9a24d43e389311ac224ac5c38fa9003e0bd40a8831f12ba255c88d871107ba0f5436a86d703321f5c84c887112360eec3b58774a2370044007800d223545b61258340992724d43e3892b178a0044007800d11c21d240a8821b227e0eb4649513f82a20d8419c834102120d42649c3c112de0e046498c689cf30044006800f1cf2446e1cb911aa23b209c11842cb85964472890c1d90629) (ReplayFast.packedGroup 6 0x1d2c4958bc506fe0c540fa89350f8e010401e89ad0ade241c1a881cf08b20f7417482729a3b0dfc60b4c938ac63a2a5becb7d192d30163a2859b15ea2fa60c0816496fb326c00680810b5a169424188cb1b860ab434b4b5f8d3a2c4a292c18d0b6614a4292846295570aac148498b8c8e261e32189009307060c0b3497f89c6118a4bbc409080e2aaa4b9c00d0082010c323864b12021b743204967965210a4239880e83f317a41b081f912c6259a497c5450972150a0fccb13125e07e24b3cf271526096414f8ab292c708947bf86308e3b03b42a1819b02450d8610181f983f22ab20a8c20506310186077812280bf301428b402f868a1a043b3402d9fca2c72010c4370c8900463798e8c801f1a44236857a801b0034008800f1b7225fc0a8802f0042258c1a188e1040a0d1c48a86590ea624ac5e28c6911a600b44c1836100c2017c1e0871d130e1b945c7879d0f420eac86e8bdb1d3606dc0a883c123cd1c760068011001e36e44bf8151005e00844b1834311c208141a389150cb21d4c4958bc518d2234c1e08929181624c441a802d13060d8417a82590436324c3778645068225dc3ce842301ca16ec2a345d18f421e5a015c7750e7a1822010c00d0022003c010891f023a00b44c1802b123617445d79173001a0044007891f0e3a15b433690288e3b15b438e45d1801a00440078021123e0474015891b11b617424aec1b3022917460068011001e247c1b0874709f625dc8c58d37119d00ae0168983005e00ac4ae894b0ba12576008800f001a2ebc8dd91728ba3018402f8771075605441b08011001e003454d87690ed6233c46983c117b643748e581611f6d00ae3b88db912fe054434d869d130e1b7401580318cd62f72015c6dd02a201841a88667186e18fc12383010e6a112c8da402181a236e44bf8011001e0034010839311ee2f1443c892b0ba223841788c7a804303446dc897f004208145ab8021005e04741298351005a260c0158c6112ed00ae3368031005610e42b384668043259c2e8892b12662eec01045d18022003c0068151005e0d148b9402181a236e44bf895d00422f147ad898b17d500b60068011001e0544017802d068a24541a189070ba225cc6dc897f04a63254495893317762f1406888f71eb62fac6dc897f12ba00844c5c40915661f340248be892af319402481c9025123de1c9820706391c8e27785bd0a811746008800f001a46fc0068011001e1744467802f02a200b41a18907068a2f2c48a45d19b7225fc008800f001a0544017802d068a245464a89350f8e0d0c483918b12360e5c64c83ad0ba225dc8f68011001a003c0178151005a0d0c48381cf1b7225fc1a28915192a24cc3e4893115ca192c2f48361006200ac1a0821b04ce2d2431884230da6119426a8c890bc91746007800d002224d43e3918b12360e5c64c83ad09fa05448f78561022217442ac402d801a004400787231316247c27e88cf1b7225fc470802f02a200b41028347120e139447b89770c9a25744ab8031005600840e785bd16be2c9c8f5854101d203b421184291e4e45ac2b688db08ce20cc33f825905ea007a5afc00d0022003c391898b123e13f446788f712ee16f40a8802f005a0d1c68e890693170044006800f02a200bc0168347120e1c8c27288f712ee36e44bf88e10c9a17a40688b5f0ffe22fc46c88f5039e048c8b5853f0b7618bc36991f70f3900b63918db912fe0044007800d11ee25dc48a8c95126220d44958bc3005e00b42de88cf09fa25cc5be8350805b1c8c2728db912fe0044007800d11ee25dc48a8c951252302c49987c9006200b401585410a86108c072898b123e368c4b1856f08c604e426a8e3e9b470044007800d19ce24524c5c011001a003c6dc897f122a32544948c0b11ee25dc39184e50a82108c49987c9126220d44958bc3006200ac2878b7d120e15d40e78e4108c51c8e47b89770022003c00688e11b7225fc018802b1b46143c273898b226a245464a892b125224cc5e18c0b0f922df44838575039e1c8c2a08ded0bc91c8e008800d001e36e44bf88e111ee25dc6d19135122a32544c5892b17862df4483850f0aea1884018802b0b7616f47ca842308c6119c343872d0e461e528b5c02f006200ac2a085e508461354231875b08c944d647b8977002200340078151005e0d1c4838da301a2073c4708b5f0ffe048c07480ed09ce36e44bf864d0bd223d445f8b29040a25744ab802119ae359c29f84071e4e18d26d1c011001e003448f9135001a0044007891f11ee25dc4708db912fe245464a892b178a368c467918b22cb246c1029155872e0c525fecbfd0775368e008800f001a24542de8da3227f15bc6738906931736e44bf864d005e0544008800f001a20c441a89310ea6262c1a3890701a22d7a88cc0ed0b923d925becdb912fe0044007800d11c219342f4802f02a20d1c48a8c9522ee08144958fd9178a2df284cc2f1040609627cac8f712ee139c6dc897f0022003c00688e10c9a17a464a893115ca24a46058b2912562f0c499895d12ae00842a28b4901da03a41128f271526101c407889f0c0e122c2394b7d89223e525afcdb912fe25be1028b5e91ef2df44b781511b7225fc008800f001a2384326862106c20f042e788f70f321e7436991652312007c1a08109120e446484c837f21ba))) (q (q (ReplayFast.packedGroup 6 0x3f526b2cc5f1aca2792301c74f12562d445e28d730632100430181f50c3627928fdc097012a01dc8fb42ed8136025417689ed0caa2794598846913b2108c27391ac85db026c04c86e516421cd44fa869b072e251c39f91ad084630da10ec2ed043a09728fcca9307322aca705ce0b0a8135ce04b809509ce145c06080d11ae547de0a0813f015a046a8f8c6b913e933666ac8cd8a3df16644f051ed88d243f423551e788860fe434851718cca45c28f2c68123c70d143af516b970e2d4439f8513158e034c8b5877a9c5b0cf4716833aa3bf0a3c34b51d18f7a242a8e7c30d061e24728e2c3c30dee1e72844cb15181642228dfc4fb0ac614aa8ddc50b0a1224728dac4a7031e01aa79dc4f51e75468e0be8166a3430e843c2518b8f0e1e0c1d186c8a31319ac8bfc23d0c7d45e64e880150026005c48e5173948236d451851718cd61b42307c029004e183a8b6cbc5170e2d4460783971a7a2b1c5ba91e31eb645ae15189770922240a8a2c5fd062944b627e912d18a52fb60698f5f17da328a89fc0b91d0144d64e48015002e004c48351158e8a0ce419e81b90229443e235910f08cd02ce05980e0a213062c06f4ce98eda22ba62fcce918bd41de1798ab4979701e403b807b20ee2f2c4f05077880241dc873c5bb19cd410e1f09042a0ef314c08e9076a18f01e403b807b09ca13f42a085bd13c1411e200807900ee01ec82380c10a6613f48d089e0a08f1d4c4998bbb039e048c29f8bcea05310048294fe58d361c0c3c4837f07b92df6323875312662eec4958bc516a2094c4c589c90ad20d0c4ee8b7d13a13e9e2fa8099012a3e9c7f289e90bd2192c64a8b49125624c410d8bc315ca09cc31781f5124a1b4c3638b129fcb1d2459089ed150a24a45528c0b0dde2f4c31f8bdd13ba086c4e8834f064a15bc1d689d90f3a139c8804fa788463e9c4f48fb78dde18f27d3c0950136108c23284010bea1f4404c805d0bd2192c64a892b126224d45e18ae50f8e181c305869b03ea09cc686821b13da18c43698703151610843c4856f06fe31ec4e4400d801a44227cac00d218d2e460068b909eb3003488a4e45801a39125efc00d17bd3ce600690e69b9300346e44f15801a3e9a74ac00d1eb13a2e0068f149baf00346eb407f801a01fa723c00d1d29263e006898e80fb003403e403f801a00fa4d6c00d135902060068080808300340204e41801a3a2a021c00d008526a600689a89b8700346e146c5801a1b12628c00d1c8d2ea60068c508d9300343644ac1801a2b02035c00d00d52aee0068aba954300345504abf801a2afa5bec74f12522a948e68c0b12622b944958b51126a139c4c8808b12b6191c338868313d227b42f48b29102e2df42148d4f076a0ebc549883d110e47ac6008f75064212948e8910c96fb17a43a7893115ca139c4948c0b16522a948e689350f8e24ac5e28b511322022c4ad862f0a8a2d2436b8321045a476c7d2498b9322256c4c3c0d1039e46940948f9d0f9a0122467cba9062d1c763a2859f0f5e1682292c18f03060de2252d14519450da600687450082010c01e88cb06d21a6c29288cf11ca129438e8643120215b448a864b130e007c64a892b17862df42998465125a1ca43c34987801a233c472804100861c743218901094a15b448a864b06d21a6c01e898b192a24ac5e18b7d08ca12844c3471d894a15b400684a50a4a0da43a288cb0e3a1e1c22c853303162a8238ec4a5122a233c47283690e4e007c38e85bb227d1296006836911962a8400683690e8a149429584a5119e100429788e50d36010c01e818b0f0e261c23486471c822b54498874b0f3e2452720c6470c0e3d342f488e10ce224024c3c00d06d2020439484e2919f1ae41b4471d801a261c01f87450086157c490852506d21a6c465871d09de233c2cd859915421a240bf89a90a6614bc4808b7d15da325271fc56f01bd1c7600687450086261c29283690d36010438e852b08021d3c4958bc30c0e3d342f488e1120219c4321471d801a232c1b48aa102da1afc01f87450086157c49089870dfa149434d803d010200cc46488750ade1d2c48384e3125624c4494893317862f146b08c0b17762df42998465018205fc38e91a50632166c1028207119e23842de91eb0ce215040748901085244343d586d7180b3d4c6324b7d801a0104021840108b2181c32191c4931700342fa86fd0a4a0da43a2804100fe00f4465878706fe0aec55082171a3a062c4c585331e9e116413988e08a4b00341b488cb1e710da6006803f00860da4591892086d30034602891516fa007c4c383690e9624cc3e480810b5a138c2d288cf007e010c01e85bd0bc20704292917f1bdb15bc09c4c05992630144904c93801a1d146494c05801a0da42d7807d0b5a07440408b7d09c61694467801f007e010c01e85bd0a4a15b4234868511c20bd409c8907039e178447187c707ba0dfc3cf878486d31e0c3cf800d00fe1e246d183690e8a020448a8c050a661a5c6dcc4970905368e15691a29a3b0acc1814987801a010402186470c9e261a602cb671a39262e00687450082010c2978d1d178a24ac541898b0e990da6006807d0f1230143c18b7d003e1d14465879f0f1a1e4448a89a91202193c3a5892b178a3474299852f1b4600343a283a106d20e8c8234da3801a245400f89010c9e) (ReplayFast.packedGroup 6 0xe6c3008bcb0f4627c44fa8c89872e2dd25e5cae11de634a25afc7dd085643ea300c0fd13da0e6c4fa81cf0c020e5c36f8d3d129e25443e487c707ae0eb4425cc890bc1180607e89ed073627d457087a313e218043a589350f8e24ac5e286a70d52073c045895b040a0e5c71b884a93170f5c1ee82c505ed212e1eb83dd15660b1442582f68f83110c231439b81fa34344f640fd8ff227a42f480fd13ea1a74324860708022d7c0fa86fd013602541cd87a7040a27343e0868508d51f0604c809523f90e6e3fc89e9131627c407e89f50c921d2c49a87c712661f244948aa5126235844958b870d3a2d7c4c8808b12b6073c63b8ce7236e179c2dd921f07361f044e89197207a136c63281a521bd262e3fc89e90bd203f44fa869d0c92181c5af81f51a0e262c4e640fd8ff227a432485f50fa203f44f8879f0f061a6c3fc89e90bd2341c5898607139a07d44c5ce1b17960d144c54bcb813202543428272931710043fc809b012a01e403d825104ce00743ae85670886119207ec7f913d2325449a87c70bea1f4407e898b039e3f924c5c0fd13161fe44f48c951252302c4988ae50bea1f4432485e90c0e2f2c31a9047205227725e5c4010ff227a42fa87d10c5a431c8298bcb13b903f64c5850f0ff227a464a8933177624c45728d610c9217a44c8808b12b6490c3178f5301fa341c58986070e1e1c4492d820707c21364161840b111a224c41287ab0fba015c11880f1190103f63fc89e90c9232544988d611ea62b942f4862f248624d43e389330f922eec4958bc50bea1f444c8808b12b61a6c350878906fe433489081cf241e0b2c64c84b9034e435c3f0910d19021fdc19080fc931727644c586d31c221a6c7174e118ff227a43248c9512622b949218d610e1e1c4426c82c31c2138be2fa87d1194a42e24c5c7f913d232544958bc513b238bc4998bbb16a23e74683898a9f3b27643fc89e9192a24cc5dd892b178a2d443a485f50dfa026c04a869b0d220ea423292330d0d38be4ec87f913d232544948c0b12622b942fa87d10c9217a403d805d084618d431782cd0daa33dc2188e110d361a4c34884830b9e140c92e4e118ff227a464a892b178a03448d2893317762d444c8808b12b6341c58982071f3a3e8c3e681c5243533de4ee84e7084601e403b807b13ba110c2a083fb07f247ba656ce2f0a251fe63fc89d924a21bbc70889f119ee19b44ee863d09ce492c4e68cad13a203bc1948cf124b1492e70889f119ee27743fc89d9040a139c7a04e118dde1fe44ec811d0bea1d2470886710cd227344f68205150a24ac5e28cf29c23026c04a805d0c7a2f4c2198575084211aa682d24b08d51fe62fa86210ff2047402c8d05003613fc20880df0a6534163778d0513e2494403c807700f60174927874709f648c427e85010906176c46586990f3a07b470883caa49f2cf44e8924f16ee0ca2682c5f50c421fe404d809500f2016c02e866d1a0a15b43ae846b08d21e7c20886d10dde1a4c31f8f9724623ce42974d058f463412863c4fb218e277292ed2370b35496e2f681d90c11494e8e886daa4a3086c92889d11c2330d44f68e1113e22a14494893518161f1c8e4843324a62cf4072834124af0eb41e08da513a9494e2198b3d1a824962928c21b186a27b492b925110ca24d45429252a4af086c0779256a4b3108c21c854513b9494610d9250a4af277492ac4392391494619383ad24a2494e4f88e118cda3842928cc3513da2a144948c0b0dde1e7432285bb084610e474e89dc986b1b9461a524f81ca03bc59989dca49b006c06f524b88d20fcc2105249868e2552923cbc50639491624785e6a48717a431852418d42319291fc393207948f6336863ea2a71e1c1bf9152a477142c28488caa473026404a827903ce09da91bc07700b248dc00c828f02c948de03c805b1196058c14852358a0e1d1a919c253131548c603d805d09fa140427f84831616232a4dcc417137148be0d18542a45b139c600522b812e025402c8141027e02b40715229868e1d8a913c9910116256c83bc2ef20ed489635282f30e213b0e19d8ec3067d2dae5b58cb09a0b026c04c86e51a0945f68be840c8f831e641e087c0a44714243a34fad897a3eb256bc50b15ad48865f2854aa3271dac8c9521f896212f4387521d8902166290dc049025148663328a86a42f0bd468acd1507a9485617a83dca42703444e45211839e483e73a85e487b31c0c1ec429f853e0f52906c34104ce0cea905c16306f548261c68316a40f1a744f652058e9627c2901c1752123424426e52019152137286ac69d21a947be2dd85bd23dd47fe665862ea3fb1d643aa8278a3f71e0c4fa4fd5a2de0f5a695c1630b3d2c86128827295c3026c04c8d2a8f5f22bc42e8ad28b1f02e457042ed8e9214dc18f91fb069a14dc18f91fb05da180c1cb89f5164227b41c089d5072a0e4c1bf874d12522a948e689311ac21ebc2c791fd0d363f528fec6210ff21e222c7cb2113da0dfc7ea869b0c321e24130858f0f1e18fa7eac74d12522a944988d611322256c8cb903d21e21c5c36983cd1acb307c31f47af964227b44c8895b0f0e1e143d7869b0f2a465c369903d0e1d180e3a68929154a24ac5e28099012e025458f831703ea03041398e2702710bb604b809505da039409c80c10c0627646b289f5072e)) (q (ReplayFast.packedGroup 6 0x1a6c3e88ae123f51f46096879f0f46481c4fa4603a2de2522300c0fd139215cc096438587f23a420a8c56b023504b60a889d1025a27c45e5874b1252302c07e89c9012e025403c807700f60e1409b80e5021227748f589e10c021d1c59e8d8309021c72300c07700f201ec07e89c9025a025c04a838513e22f2c30088cf0e9624a4605813701ca05444e8810913ba47ac4f0892b16a21e844f689910116256c27284fd247627640eb860301a6032c3e8869f0d4224ec3ea47d181fa27240968097012a05444e881370212277407289f117961d2c4948c0b0a8a24bc4958b5117862644045895b195a3aec25286088c0703f44e4815113a2025c0968095070a04dc08489dd13e22f2c3a589291816039403b807900f647ac4f084fd13b214764958b5119450e164f8807b00f201dc0a889d1025a2f2c3a58929181624ac5e280fd1392025c04a80c10a3a1d1c65e838509fa13ec09f89e113ba153e07291ea8a3b0c1c6628316870b147465e41518c02233c1c283af13aa0eb43d089ed02a2273417a89f1063e04b45e5874b126220d44958bc501fa272404b809500ee081412c8b1f0632086c113837f018227a409b81410dde1914693854f02350e160a889cd13e204b45e5874b12522a944958bc501fa272404b8095040a0e120a8c9f117961d2c4948aa502a2086c1928601119e0edc1da8151043627c40968bcb0e9624a455289311ac224ac5e287a113da17d43e880fd1392264404b80950116256c19480e5026e030447b831706fe0e541e68ea11c6505460a889d5025a27c45e585f50132025402d826f03ea180c1d68217124a2c7c1868e1c8c07025404c812d04de07d44f88bcb0e9624a4552892b178a03f44e48097070b0c9c0728adb026d05464f8812d17961d2c4948aa512562f1404c8095075e0c9410d8f2304dd04b64f88bcb0c02233c3a58929154a24ac5e287a113da17d43e880fd1392025c04a812d13aa05444e883af064a0c9c0728385139a0e0418b80c102722df407e89c90ade27621c2c9d1126a1f1c4988d611322022c4ad894905ea088c1bf8383070a31cc3c48ea11b55054607e89c90686254c4e6412d93e22f2c30088cf0e9624a4605893115ca20d44958bc50f4227b407e89c91322022c03c807712b601ec30189d106860c1c1e089cd040a0bd412c821b068203940968109026227748f589e1209a27642738f6502a215142dd85c501961e7437789e90bd2258c110910c9a0b011c12e4603863e27c45e5874b12562f142fa834d0c0627647ad8e1b1a0a19c44f48e2f0bd2180446789f117961d2c4958bc51eb624a4552893115ca1e844f680fd1392264404b80950116256c34f86a11a521f5463280c1019604e4072832921be08b436a87b1084f109c3174d058136025402e8d049c370c7c1a68b7d919e1dc44f88b7d1f4d180e467831f13e22f2c3a5892b178a17d43e880fd1392180c1bf8c170ade330e04b809500ee3b02301c8cf0c020c7c1a689f117961d2c4948aa5126235844958bc30f4227b42fa87d101fa27244c8895b0f121a6c8cb8e1b1986086c13383250c060edc1c98395079a40f438b4e1b81fa15bc4e44cc38c02233c2fa87d101fa2724661878f246214ac297874701b20c341b6836907ea1a62661c5f5119e1f443c48e1b0e8a13f466183769c37233c2fa869b0fa22f2c295852f0802181c2f489e90dde19142198f38919f180446786fd0f4d34e62b7852e919f18044f689f5119e1c8439386931d0a2f2c4f8807900ee016c02c807b07560e5c3a9892b12522f145528e1b0ed21dac18b89e113aa1204147923711962f6c18789d106ee0eb419380c1247634e270dc9f1072e2f2c5c64c5f851e1a4a467cc5f119d35c639e860698bf026c04c869b0dbe1cd2467c9f1119e2f2e4f886470c96195462f89e913da27d46b887f9a32a1d3a300c9f10ff2191c32a86008ff327c43fc8bca9683140c5a04bcb93ea2b84467d1950e9500ae1cb820521d6252c5a2802a8ff327c446789cd1a1a27b42fa87d10f0e0dfc3fc48cf80ee17d43e880fd1392025c04a8bcb06861d344958bc5119e386c4ec856f1d8337b4297850109f6046a70dcd0d13da1d344958bc50bea1f444c8808b12b63d6c760878b06fe2c7c18b820703fe032c70d89770d3e319479e8c009d831d344958bc51eb61a6c717cd291c372644045895b019632b4204840712ee2c7c650839322ad32b65a88bc3195934a67ad89910116256c8d288f71ef5233e2fa87d10182233a5e5c5f50fa234a45e54e11846e0ce2694c0c10e9a24ac5e288ce979734344f680fd1392025c04a8e13028203942b78569150a27644ee89311252139c6b08c0b125e3d942dd85c51a1a27b42fa87d10f2a1e6436983ad1d823d4c3888b2f244d1fe61028dc51509180669489ec81fb03f43fc839713e903f630087f913ea2b8407e8ad5129a1dea570c69d15c227b23fcc6010ff227a407e8ad5126232544f888f10f8e073c2fa87d10f0e0dfc1eb83ad0f3216ec1ee82c510b20c5410289cd01fa23c442c90cd0c02239c60587f913d22644045895b03fe386c1a289d1076e0c5c06080d113b2366c4ee910d1d39180607e8ad512621fe42fa86010f421e7c53f92048c0303f456a894d12621fe44f489f5192a27c43d189ed07371a7469e40fd8ff227a42f480fd13da) (ReplayFast.packedGroup 6 0xec86847b387c6436a2a9c30721b9148616d8f968a3b07c46d142ed83d22aaa098c0b521a50466200846081fb132434c409b80b2005400980171201026661d8094812f02d44ae409580b2004c00b8015135101de50e823f14e1017602c8bd080b7005474a405981fa279402e86470cf219f433a866313e227344f689e905ea2a0c49888350ff201644e8822704b207d430e8401083a116470d405981fa279402e867913e219d44f6866313d219f44e682f515061fe449a87c700b2272463d925706fe0e5c1c089f513aa363c3c4405981fa279402e86630cfa1fe402d805913b210743e0861d003a084a02cc0fd13ca017433c89f100b2277433a89ed0cc627a433e8a830ff224a4605892b178a016c04a84590c3a07d4631821318d2079c4ea83c100ee0d0204ac05913ba139c07e89e500ba19e44f8867513da198c4f48a831252302c4958b51012e025404c80c10272039466c85448133277407e89e50cf227c433a89ed0cc627a428e8a8280b303f44f2805d0cf227c433a89ed0cc627a433e8a830ff224ac04b809500b6016440181090ad2276409c80c101c62fac00c840100f7084c30e405d80ba1ecc4f8407985ea2f1408c407780f201dc03d80e5026247ac4f08c570e8e079c91d405d81362dd4176809907022754183805d13ea1d1c1bf80fd13ca48ec2908ffa85db02641c089d5060e0dfc67c81e921b9046643c8c7a813703f467b89e481331ecc4f880990e9e24ac5a88d9913b2026c2b489dd210e1ecc4f880990e9e36644ec809b0ad227745d780fd13ca185c34d87d081371ecc4e489f10e9e24ac5e280fd13ca034467981f50c3610045f540998f6627c403b89d101fa279404d809508d611a4598840113b21d3c4958b51013210e44ee82ed023235ca04cc7b301fa2794598809b012a11ac2008e1b00f601e44f8874f12562f1420984690132025c02c90fd1b060d3c2a981390182038c18c801903ea2c822a9c1030aa6232c5e587469c3727c44ec874f12560d345f5922b242534a640288ba8f6701744fa87f90f65017607e89e500ba0e5c34d8d290c32185c4ec81f508020c5442b885316ba252c3bb873f0a2536663fc8d2899ef07d467b4d8381fa279433e8099012a01e413b923904a134a607e8bc113c91f0607e89e50136025403d841d100615bc3e048038a6e200c07e905513c9329665283149a4f0dfc58f4d21861a1d1a63cc1c718f11ece3d98d0d8f3e1e0a67cc0fd13ca33de3fc8618998b13ec3a34cc381860c6265ec93d06e932b61fe84828ff303f43fc89e498af0c1c1e083389343006406f47f98d3601748f847d180ba27d44958b510ff227b4658840112221f4402e89f501fa27944e6865b05ea1c4435c86d301fa26844f24af9927a1a4a3fcc92b16a232c420080fd13ca1b0c33a86168fa324ac5a88cb1080203f44f286b901fa27940a8c67d0c2d017602e8d930115017602e808b929634f202ec08b13aa1fe44f8805d0fa227644298c0d15f227746308ca319622724060840118ae1d1c3b8805b00b248ec2858cad02a20f041d58e0f067132b607e89e5012e025403b834702360e5c09c83150eb63c3262bc9dd01fa279404b809500f201dc03d89e123d6039409b813906921d6c7908d570e8d2be602e87d113b22be46a08b5a95f314dc42f88530ff227c43e88097012a272457c856b24560d244e68397062e030409c80e50652089c67c408b8ff227c402e87d113b21dac1c687791296364c4298d41163a07d407e907313c901763e889d900ba01643b885b900f201dc03d8745011627c462b89d5061a0c3c465874f125624a45a88b8718161dcc703873f13c2144c240859908020ffc2e7843319ed315e04589f113231dac840495b8ed60e348d9408b8fa2276404580b1061e02dc4ea876b071a1de44a5885312b6316c4e4495b812e0254895471d870e2522045c08b13921f4467d89d8811734f44a58d9310a61f4402c80e30e3a318c4e689d900ba1dc42dc80fd13ca025c04a8c5702a20e5c69e88b31eb60c5418b81f70196022c09c856b0eb62774843861a8117253c3e489d11322022c03b895b01ca04c408d91d9076a0edc1d789d5061a232c1ef8c7d0f562a4c63284d70bbe1d1403c807700f616ec2df855713c20fe42cc415180b2038c04b809500ee054262bc0fd13ca305e1a390488e3b1f444ec805d00b21dc42dc80fd13ca19ec5e588cb0e3a03f44f2867b0fa227641cb8a9b1296214c60b834919f6272260bc099012a37d413c4151a456054409b471d80f601e403b874501fa27943b4876b13c2275424083070e3a16644e883730b76173c34c89dd0f1a2b146f5834913911f4607e89e50ff21f425e5c0fd13ca026404a820d03de09ca5becd45117d2cf633d893a95c313bc2de857a95b70e5c68f493b8ae2233e1a487628fa336644f8460183de0922096c1ef0e8d03f609688cf0f3e27d43e8894b127604b430080fd1392258e1a48de48fa304b4467879f13ea1f4469e493ba1d62732467c8cf13ea1f4409687b301fa2724300893b1de21d743b08cc30c8e0d240608397139a46cc60b82050e7a315a49dc8cf13ea04b430087d101fa27249158349139a23de1cb8d211a79233e68689ed025a1ecc3c3837f0fa2233c4e682050cae394443d8911242d233e09680fd0eca27223e8c12d0f66))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8e475a420f89f6140427f89211dfa083c6e186b91306325c52b498389f6140427f89211dfa083450981f5041e370c35c878906fe0c545e2892b13391b1627e84fb0d8a24ac5c3898314b6257c528498389f6260c52986c512562f1428084ff124249e40fa820f1b861ae465252798d72187420f851f24ef1e2493ac3a3240b0e8403549e58f0e1e0c1d18b90930713ec4f28a5b13063a6e3d086dd17520e846e1498389f6279452d92750d8a24c4572850109fe248427e874514ae19544c1869b0d26477c36986f51d62310c921878f04360dd40f9837f156f07d458f498389f6295c32a92750e8a279452d86c5126235845d784fd135625d4280898306ea0df41bf83a30742050c0358e9b02ce370c3ce81930da61c3c38882f305de40f420c81cd0fb6030406685350ade27fa4c1c4fb14ae195493a89e514b61b1449a87c712522a944988d611256229c5e2850109fe24844ed89ab12ea0eb41e083c50786289400a84ab13060dfc1d183a107ae0f5403582f3090a0c5c1938175032e42024c1c4fb0a0213fc49083c1144a0eb452b874509fa2944272898306f61e1c0a1878f161611b42c19205156e0c924f2d2750d8a24ac5c384fb0a0213fc49084fd14a2279452b8e1d8d3a381a4f2ca510ed21d1493b86eb0dda279400a8775078a387293bca510d261a6c703527589f6140427f828f12411b763d0918a8d8b13ec3a6864724e229545db863f0d8a294c54286dd14ad1b163a6864709f649c452a8bb709fe49d428089210e8a107483a861b03d208341ba837d142606044ce86c514ad2ede27d927114aa191c28084ff1242079c11c8a130cb22edc529527589f61d349388a550c8e18fc32183c5160949ce14781f2a4e3191c27d850109fe2484329864b1426294c1068bb6853f0a9414f48c585422312937c16700d606d41d0828506e949b65508788a4d71e5c3cc82df09a2004a934c371235d499e348869705be1b847e952658aee26f43bb526381b234e28dad1b5142e194c53351b58c96196450c405980b246d28c5c0592315003602c800c9f2b01647ca4b9180b22e427acc0591eb1391602c8e4497bf01645ef4dc980b2372278ac0591e29372e02c8dca9d1701647454dd780b2375a723c0591c8d005602c801480270164009401780b2005a753c0591d4d30ae02c8c2a9b8701646e146c580b21b126e3c0591b8d314602c8c50925b01644964ba980b22ea2364c0590d912b0602c8ac0961b0164586404d80b20132582c059160901ae02c806a9577016455d4aa180b22a8255fc059157d260e1bd8375036a260a930c4e71db1497e325820716260a9418a525d80b2016c0098017002a010c32052598bd2192c30348678686219a92bc6b30d29494602c85a70b4601aa927caa71505492e15b8216a4770d0c78f4fd180b2005c7e84d7580b2174c2ea8d74a4731e5c4f88340a46f141c0895233a2de464a848c5df1ebe4242918c0590cda11942308573009948ae02c8aa10d250d9602c83a307420d940358ac108f216727e9c059002e3f4a6edcddb0e1d489e265921b8a0616845a08599242f060c74a5213815a044a725c1bd1c95481e113864d0bd2081430588e711e22a9441c8859064a09641e68314a40b1cf48fec655194147ee34b869105be0a428f8c059002a004c00b88d2a3df0ebc6a751d98fda1fd28d7c2dd0521465602c841d1f76185c30d89c5094e0ae40355189898e0fe42414145956631f40648145015545ae0878340a2af006c08a512b8df61e7274ac1b31d29448e1b88696a21b0b9416e8692a1b706f486d50fb8cc618fa86ec4350aad436e0da859aa1a72ca46a750d189b21c3a863c8251039423e1cc82f307a9420663291970fb941ce41d8c64a0ab012c2ba50478b0615ec0d091aea0531bac3ca5011884647227f2c27b05793e9e10d92429f47043403e4f9d869239527cbc68f0b4103fe07f807c9ef7071c81e4f39856e0dd2799c5bd0bbd3c9e2738ef3a2721dca764ca3d1472283c87a8a3a9d8f28e41028a0e9ce739cc5064ec183720f2a75dc5a10b32060c0b24ea980ca16e2750ca3d0d3a28e274ac0b502c92c8602c879916421e52749c3af1fd538ce02c80131f29368e2f48da29c5f17a46d44e1b99f628126d1c62f0c9a192450d4d99897e12542714d8f875216842cc8183094616e26c1c1070ab130ce0e78c3316b535ce0e881d3030a012c09e4cf983160eaa3f2c4e70bd23fa43a188af19b210ac2148859117e0ebc1da83b71eca1f8403a80f515d21ec442181ff0fca0c5267bc34506fa07b41254cd989ce23e43a1842b085221946a74c6392a62f248164c3b878e448a5f5c3c5070229025cec5d717392f4607780d1039e2b4c641812295972b2c5694bcb80b2005400b801312352cc62338469093a1082590c1b916092aae13d869893eb294c52b90f5142527c6171805a93db04442ac49e999f627fa02dc05900b5279634e86df14ad277602c85d91d4e00540099179008200fc1a049d5862627524ecc7411d8d270618589c08b6b01640bf806a8b6316c403385b493ab00948b54361804e0d824bbc02712ed23a632988e893a300ec88642998ed60a624e6c0391e4d272627f8ea892bb260479948cb8cae423a1c7c76b071d200e3b69010896b0fa425a47f987de3b223e8c4d11d251ba637491888f83) (ReplayFast.packedGroup 6 0x191c90e8459088e19e49b68e65007e15749b54e658a163994009536d836a01f4285859aa6d7247c48a9369a45a24829abd21d123e020495984e70c261004323904526ad4d8e992936326924da43c1879126c94da6886932526c64d2427e8a9f17964c949b19349221a13f454f80170026239402e80432392026c2f491f1080229ec48a867f0d0a007c9b3c9b111c129ee00b80130c8e2d1c3a5892b1786181c34e801f0d0629ea9b2c4fd0b364cdc22c852ea6c70ea499e933f26c24d343e88598a6c30ea400b842100d247ea9afc013099234ae2858d2a9da728947698a12a6bb0d7451f4ba5974a25829add329146a33044fd535989ca1424285891f26af300448a433382720ccc0a05355810e0f2a9a9c0b502294d46009801ea69f174c2cc934d8a12142c0405337815e4cda9a5c607213e2b54994894d23254cee284850b00fd4c96992933b2692443400a5349837a06d4629533ba64a4cec9a0c3c3078a005299dd325088e117422c84010c8e4d0430986630cfa106c33c86752676443400a81bd221a00540da81b90aba166c3a284e5221a00540d781b9075a4ce412781f3050e1a3c03587950f4e1e241bf818b0272422e98e8b51178a4d24526908b14114d263a98317126a1f1c998934501a2288c9a3cfef14214d164fb8fef13f14d0e51f8a33217227ea99dd33b26864b1434853438b3a055400a805d05ba07cc3a28598a6834c941d4933d002a4cfe1728690a6774cec99ec1bd036a167299dc019002a01740b282dd0b3e1d140f9533987920f1c00a533782fe05928eac4c923a94cd60968644a64b11fc99252eda5da286202fc05f0e954cce09e813f030a038a998ca3b1b4a2812997ca3d1f22281a996ca4b09ce295a995ca4b1732281a994ca3509ce28ca993c459088e155a992c5d3088e115437a84d2a64729b45398a1f240e28c2990ccfb14054c7e65287c711e14c7642e892b0e9628bc5048ad314b14c6e1d1806aa6331a6c3b95317952e0c9298ac91f217244d2989c06b08f2391a988c1b903660df2987c64b11e6490a90ec50924394c3634e8ca0a0af415c299530b8b4a3db2984c7370e620b4c154867706014c1e658851309d22942982c23925994c0e31e86450cca0922980c67125ff1bbc5e952fd8dde3ff297dc57b110624a2439c87307753dee7bd83daa5f3199431f4eed828e3bb297bc3a908c94b3e2ec92cea5ab2db459985d90bae38ca967c5d700b504060808350a587015c48286aea56f03743bf8190a56b198c8ca4bad820a0d4231dc63b0bb2175c5d687910f1a02548b5c5d90bae45ac12392b506124b5432252b5848e0d0496785551d2d45ae1858013048e45aa5d6c63b0bae17643778797078e025231dc63b256a1e543728bac8c770064961863b078e0f2495b463ba5860c2c3ce863b22d54ad695a879d22564b446e692d50abe4a843a2804106814ad61e383c90f1e4ad495b809501024b7c19bc3370c892eb65eb879925d20eb41e083c7079247c495a801311c2007c816865b17594bd61c6919325e742a41ae52f1861201f2977c3ad25db40b451d42a790a60a9a2e8c6ed0ba143762b090dca5d708ec1a052e9878e0f2400b52e78a62271406f52e582123cb41a18ea725c708ec19f4a878ce210cc54352e186864b6a96fc01708764a8296ec3c902160d0296dc3c925b3041419f514f8dca453a96bc4810d214b5621f8042a5a708fc8e452d182224a92967c12f068245ac95292c7007d04be1e4812ea59b199432152cb9a1224aa964c9330f921792963c43f0c894b1626881bd05ca0052178c8c505e2097a961c10f0a0e157a960c7390e620ad418052bf90421f5295ec5d902220f240418dcd0c764a842af850700f94aee24091faa5730bd46ef52b7887e11040098042a56b091400a8e618df23982959c0170026005449052b18f4e1e62957c65b175a3292758c3871fd63ac443c52ad84ee09d41588302a5571bd43ce52a9970e381a953c247078e0ce2952c6f90df638ca951c40121a94a8675385050abd4a7e1e0879ca53b1b8c17e8734a53707bc0f58272a33f139c8cf874aa53336bc3cb86eb1c654a5e11f833c8e5f1cbc39382bca5274a4c2cd529589fa314c949c59902b611e403550c7872e0b2c1ea831523b6095411990c704114a4642f88190bde353a947c699055e1482946c5090a162402945cbc906294a261a3834500994a1e2b18b529c870e8472152858d0a15b41a28762a507445411b8040a50315b493fc67f166d49f6639903ca4f713fc280841d124249e6106861aa4e31aec3308eff0c7e46240f686989d632e1c9324ca585ea420a614cd3514692ede37b80148d8b0134231420f994a13ec1078a5b0d8a28d41c3874909fa29443d39265176e30a2652c4fb041e296c3628a35070e140427f892109fa2944932894b175e329452a92710e9932963108ca51d621e52652cca50bb6021c37c84cd0f2e191412283ca994b18840de8eb10f2d2ede27d864724e22edc59d8a5493070a2c00a420f89f613fc28086c5146a13f4528876d041e294c652898314ad3bf60e083d69307195449084e50702260c7a7874d142624ac45785e914aa3ac475ac6710c7d329635984fb041e294c27e8a510d8a28d43b6850109fe24843a284e5192e370c1c08c9b055a0adc0f98bb713073d3c3a68a131256)) (q (ReplayFast.packedGroup 6 0xccc9e3844708aa396474385d508020be49288589186235c45e54c318dee3aaa17cc647274a4f143388459088e115472c93c70baa0ccc7438419080214bc06093d900d630c4199840117862f1493586f705f20a0c1738265057a0dfc18b526b802649aa9ecc0db0e9624ac5e1926b0dee4edc03f526b9796026c00a88e5003e1a7492c4e878baa310421083a900ce167c7438e350dee1a543d3926aa7af296c5278b9914154f560e88dec9ae31d2c4958bc3170e35c29e9c77b0eee1dac7504d71a7a234d451c869d1ae22a429e8cd3514794f3e37b93cd85061a4a9e5c15f00f94f2651f8a6b14f229c49c28a74a5e30c2c97853c7a74a0ccc95853c5a74a0ccc34393c3888e4d4e7028e5d199e17543c691c90d260b6c04a4f95a6a63e52547ca8f23254d4e11d833906820d0c9a953c18df64eee11e8644a74b11649d28e6317f61e2439093bb209a062c9dfc3a5277b0ab491553bb87521a429d2d3a509fa0ea436f8690a773156c0568e40a76f260c34953b5850e1a5a9d4c15502be4ea403553b38366057c1a081ed00f904061a08339020200fa7eccaed1fb14e9e9d78bcaa73f16649cf859ea74b4e9c22384551cb20ccc33486df188249447b38683274a29ec9d885d50b123aac9d753b1866646a29d7c0131fa647c47e893ad91ca0e1c7a753a58dbe4e948d485d50b123aac7ca53ab8b364d942da80af27533d9c03e53a788b24e9c34183330cd21b7c3cb87471d0a1a4c1d481f10a5e02c448088e111a6245448e83af1fdd4e9e3418747274b0c24185891b11c2239446983871e9e24529d1c3a926c21a542cf82db1d2a0d029d0c3af14614e7e0db9336a70310a42a04f9580263e5402d83409cc716946204e358026059253dca4114620ebc9c043338666398c71a8a7b263f184c8224a7b94f6128c71a867f0666100432384470842169c29485a524a2117422a86850cda0eb41e183c51cb207442e6809b002638cc5e58fd3003e23946f6869d0bd2181c98f91349c6b0ccc7318e34a73b0b7416b82bc9cc70fd42848697221a2a2c1b885a1037a398a9cdc2890d2d4e6627e8d00a6f70c3410a537794b628c45698a0a9c6b29ec71a83330b4e0f140e892510b4a14a422c845d26ed39662e986f51cb14dde1e283c3075a0a242e686930dea004c7198bcb122a0e5c09c937aa6b31b7c3494e578b9e395a9a2c1b91c6538d653d8c410cea19f422e861308b20ccc25184010c8e4dbc1e1830526d638d41e0834d268a16348ef93589c6b2b041b28e34a68b0f141e083c3075a16e40ad81890b4247dc23f934100263f44959891f09ce4d129b7c5cf26ed0cce1998a7b26d619e49b75395976632929b5c58926d54dbe53d9123066610749b74b939726004a9bdd1692269448e2849122a6df4ddc199910d14f61004323845908ba198c33e867526de142c2c686910dea4dec1e4933927314dbe886840126de4dee1d68401069a0f2c76081af027e4dec43d9395146628448168a4aa72b4dec43d932f272a1d3451f902d14394dbe1e4874726de0c241859399a5663f449cbd22d123d448e00d848122454e56495892916a22a946588ed2a727293c2738a5aa72301fc9b45163949a28240689162a71f0b943ca538d94664ca4600538ba1161cfc1ae937990d24c729a2cc011496284495789fc9cc7134400b433394f60ccc2c4933f037a398c3c9898e9cc7310400e87d1002d17361438e6300290cce53d9379082214a422a845d08b217342238401268a0cca9c3c8e52153007c3b58a90866749442d285a709fa191c19993870d0a19b485482e50f1e0f2c7608761035e04e41a550a98b4a0eb4349827b21524e26520838126e142a6764838d1a6a1dac854835aa70f16941d687a70f2a0b941e58ec1035e04e49c38a4114f2282c1c09168a70f4e1c4fd8a3f072e45a29c3c76b070e1ddc5c3931c8667191c1e483c7066619b49c486f526724e1a9c4ce591ece4e1e5e5801323e2026c00f88e5270b1dac9c1c5e921a94de61d48c4100361424891534594f6115422e84590b9a128c22384010dbe2a2c21085290b4a396436f8b030cd21a0c1d6864726f244341e58ec1035e04e49c0937b10f6252c998937d26fe17a43a68b47268a24ac4948ec7178a2a947398ad31da54e065188a7314f23fbc50f537f9a6a28fa9becd3514714dee42f8baf0e9a28745388ad1145d4de61e483c71796004c8f88fcd1fa12e2e1c38b8a8b9b29ec251844726ee06f42c485cd267e005c7198b2308414dde2819326a6eb08fc3225371948228c45398a771dae287a9b7c30906160202891d1230b410cce1d683c903a21d1c19983090616241c469891b122a0e1c8b45363948e48b4535532591de2b545ae89310e9629346588a58a247060c0da816494f74d8c53d87930d221a4c2c9836d0e8d29ee9b183c5078229ec8868613264a0eb490e8ad701020104021891d2392411433e809b1fa23fbc4704a7ba2464d249b1936f26e24d7c99284010f221e4c2e98a8b088e01748e4809b0f0623942f48bcb14f6245433f8685003e4dce87a88e094f72f2c53d88e4a6e30f0c9b1536fa2464d8c629836f17f1448e9b183a922464dae3c98690a247448c2ce5363a6d610749b1536ba6c6443499284010c8e4dac3e88679037a4da60098fd1002e247c2e79368a6d74d8c88693250802) (ReplayFast.packedGroup 6 0xd84336836b07521a148ef8d71008200fc472808100fa4a344708341240e45e21b5c67906c304041b087890f0613f499983a90d221a5c3c6836a86c33a1c27e9333084212141d4850b02021004323836108a92d161028a1e88ab3a1c999844708aa040432384fd0752142c20091df1ae239645a28914a6671164999436b86d61672999c4fd0cfa1174285874509ca0ccc2008647278a245448f8041007e0d0402f80d1120e0d3499953c582020ccc8ef87450b2e3462275c80511e10d8634191df122a247c470890100fe239401988c91236020403e85e90e964f144958b470e7e13ac2768b51170e0d8428d81790eed4e0e48a807f01022d1603e8b44a6271b7c989536f8b3a43061b58696a08b28e45078a3b240e28827efc5210d25305642f87c7191a2d3e516902d141904060808c150cda2d3a60ac1010f3e372c3c1878518822b0415b9044969f23b408084010c8e1a1460a8a4114da2d3c5394c1582021a14199936f11da19fc1d384fd080230549288fdf1d921dac607894b10a64d9c8608a6912a6286a9b3ca6712a62862860c64727064ed43a3830b11ca254c4704fdfa7163f7c10a4c158d0a116433f84fd080214bc06090c114723b1c51d8a3d17420e5c60a50c1a18229bc53389b1143143069b38a69143608148608952a6cf191c9c1874701620c249b388e4a7071dac9c19391942e43cc514538b8b121e7437b868f060a0af29c2c3af14554dbe08084010c8e23b422384590cfe1a1472b936f14723b1c51d8a33146a17a46b3536fa6de291c5278a49270a292a9b7d36f14da29cc50f8a5b0bd208146b3c4e71acd4dbe3b58c0f1296364c6588a5314aa4e0c52b516394223f2e34e8c1c969f287c2f48205169e254a476c67902010be61c38ed71445040617c81011f96169433a867d0cc6117422c84010c8e4dbc9c5898913de28fc5388a75143a293452c82f509ce0e048b18cb1116222ec60588590f8e0c5418b83dd205a3d8c0fb80c1019607041d889d111da04e29c5cac10b4a4e343a5892b12522d44552938b27224f249168a491422288c9d58feea7231d1c184830b123e32c4490538b89ca142c2c68c01276a247a9bcc7a7199d3f2e17c841d1f954da61138db49f971004323936f1f9629e45268a591962364c4a5937e9f974e343a58fcb149e48b452d53538e7a1dac5078a3b147a23a4510534380b638cc19f45938a16164a05ac0b5007d2de62818b78a3bb06ec0d9859ca1ff4bc43a34e63a6121a4a70bc0dd0a5d147623f91dc835b28fc50e8a7121fe29d2080c10105f2398c3c4837f0f06325c1998a9f1c2e17542e7878d088e1d1c9db86910d264d4c24b827b055a1474035807f0316061c18580b70359067e1af835b033e053a845cf63152506b6200864708b2117420e867d02724d0c0d6908b0e7e4de41ad4e1782022a7c17c8e630f120dfc64b83330b3638142cc8181092e3a5403593cf1c6a06ac3a392f102861004323845908ba107433e93271c2e04e49a1938b035b4eac9e181ad2657287453890ff9dae28ba0d6c753217224d44fc89f70f8e2522080ce63192e1e240d681009d8729546608a048b271d141a0805b27220102080c37f05f2184c19991cb0cc619f408086910b261e72080c50b0e8a4da44f8801523e2026c7e9801f02024f1a0d6c2f91cc6142c64b83330baa01f43ce8e050a06020c27e874509ca1e241bf861306661004323867d08364f8434b81f30b2e093c7618a1d14b2293453a82f521fe282408281bf03820f740d6887a9d87020c7618105037e07049958c0114954cae3a989350f8e300490a8a109d871d4c4998bbb06a23b0c072932b148632dc4ff532b8ea624d43e3892b16a24cac60093e593fa3c6450853e3a42a2862164c35f05920d729f0c68f050e16749d8c15500d5398e73185d506664ec495853df996228d29d8c5d527614f76009815927b74f3c03553d9a3e235a45e54e6385f2107473153c9946a2894769c3af1da54f1e76b91ba9cc70ccc20086471cc6139428591cb278a1bdc9db933aa78b3f4400a8c01123d4e463a2824106814da63a28e992675398e17c86750f4e2a7c19984010c8e1e5c73186f7002a4da29abca3f143a29c453a90f3145d398e54f8e6306661e6c37b8013002a4d5a908c5d32721398e2e7932685f30be490884fd1cc610846dd8788a7870ebc51653ab875e288a9d2c2f5142d4e8e04a8e971351484617c8e632422402c1d48459209a030423c878906fe11742238193274a0ccc32385d526a6395c2cd93ab0d0e06ac0d9815f200a1b4c03e813f03ae0d0c85b898913de28fc5358a7114b228bc2f4831710aa213c5728aa50c6218bc6469361845e4d6e07a89d0a4230be473193a50666191c743845908ba48443c4904d0f064d940c583a50f1a4ef285bd0b70ea54846731840108420ea403385990b3e4e7c6c681651d2a16ec0a180190ba6173c9b086f70d2a4e8c3c4827b06fe074409c9211147e29645268a2f1412139c1d788bca4231d2c49989350f8e1f244948c0b125621a45e1921126b60ebc1ac5211945a28ac51489f924224962743c33327850be69d2833305f213f42858c4108420ea403380690d221a5c8fd8e870baa4ac2743c165130613442ce4d718d220b7c34b42f9a78a19c49d284010c8e0be49e44b45968a49aa17cd3a50c8e))) (q (q (ReplayFast.packedGroup 6 0x34e2a2ac2b7056609baa29caeb0e9551462f48ca0a897140ca25544fa35a10a454b8328a89b0abc94a530d8d3a1d2c548930d12561cfc5a88b870a2a0c4c3bd544b8a12142c941544993f634d45055447814603524b3c9670f5550366328ab30fba22a40e3940ca88b1a6c3bd419f800a076c0cf544398a250caa20c30d06f530f661e860aa87f3d1447a4ca98b3232a42ce543d8b4a2feaa1dc4e71445491e923892a9d5731443718eaa9e8b2f0c5e28f45115d1e2e93a878aa5af0e041ea4e1186123842881cdd709fa4b5c48a86b718a212049289102a8730eb434d92f4990f146c28980d3190d50de27e852aa86b4944905859908f216d48c254338dc250cc00a52bb803a4aeaa19c6e3276d50c63a5892b170e4df2105c20b050e0af2a17c481055d50b669a8a3aa85734d4469542985122b0296bcdd725ae24526ebc30d1bad3ce61878f38a84f13742ef5425838e178a94ad25125293e5e2408f96a84745dc5075421808e097aa0fcce713f550766738a0aa8371ad423c84e10832168c2545419811e02441ed541785121a4aa0ac0131fa5504e257862ea4072b0428a85e10bbe0a4c90154118d6611e427085a909514c6ea088e43263550461bb837502b65022a07c9330f9224ac5e181cf248a179c2469258a81b13742f3540b8126023c2f35409851201aaa03c69b0c1150164958b871c75500e01d80390c695006560929299fb11e425440df8c8e100467e80dea7ff10243538606a7fb07342f34539897214e41f5842ca7f746142b79004a7f3039409353f7821e10c402153f595062bae5758c68a7e7274431753f19ff232340ce80a5152d4fbe5168f0714194fb62d081831eb103a607489d0a5730e1c95c53eb970e4dfc53c53e98bde18ba9d0c55f089a15629cbc1830b414e2e0ac859aa6f7140c30e8747127a07ac1858aaf12294dce1c6835aa22717c488953639ade1d32827c225209d4d7e30880dea4d72c5c18b520ba4a2314a7e8c3c507820f0c0098fd0a39f4d7c56b4fd1875a0f0c1e2917901363f447f78fd2a2b7174c814514b877e0ef400a4ff7861e482a7cbc43107fd3ce60b18ad721ee0ddc2d09251031e12642dc4ea980263f42743c307239d2ae63718e8c91db3ce410946e188fe1b843484613a1ee4942210c0691d510d863d8883e86673a1c06f41018a12005c0b085a081bf0d841998f971572040430983a901be128c210850906c23e5c2d08ac1052616ac00d845d08b2111c20086471cae4e6c74a8165035649ac54586d322b623b499280e302723fdc5268a591412452c51f4ff7a71a1d2c4958931126a2f146b08ae50f8e42747a9931f0bd22cfc31792431fee48b44fe8381179e326463882cb21ad3fde5218ff713fd4c7e524922d14a949ae98f84209f2f037c25181010c26108428483611b1d23b69b18a528c27184c20988ec8c2719d430980df06663e5c56083a10cfa4e2c9cd515b94ea292c9968c009f2f04041b080df09460ccc2dc815b031e14941bb879d0e8a3e5a6c2cfd1002a4e5c95949219422089c5114101924210440804921a4d60d8406f9373066646a42d2925109fa10042088685124216446c24921924243dc183830f2646456c47253738cf249aa999d3a114814c7e36f8a8aa4d7037c1b0833324d61694958526b86660d848d45211808600fc2ae5205943629dc534899914790d862ea85d301be1624251920524220d842105211a63e161a902c0df24a217542e98589273604046188016a3ab43ac4a545878b0e037c2c491d51ae247162ea801692430c34142837c8b0f037c199810108b216242c384010c8e4714902830f0d2e24547208289124249449cb52058b0e1d1a8fbca4b14ae28b46558a0681bf037c1fa851ca267288c63a89fca1830ebc51c4fd9840a284274cc789082a4812686c23b05cd1cde26184d10e6d1476284900b0a3a0d866b88016860b1e8c6d740df86c2040406f93e9060a34341998101238a3a647ec40df860a0d8408083331bf21e248608ad70b364a4c01f807d007a010c48d815b05120dd4183855f0f3244cc3aa875723ee037c483852f19f6247a860ce99066604046fc8fd9860a3a1c3928901003e246c33c88e50d0a4dca6c2cd850d2d3a6633f83059d0e0d8408083330c8e0c1474c8fd924221004860849724ea47143929382a4233a1c74c8fd90666040418291c50802191c9088d2b0d221e343c59382a4233a1c74c8fd90666040418291c50802191c2ca878906ee0c3c9c14fd98d060ccc0808305238a3a647438fd8a38b477c2ca8d189bf30c346fc4fd98c8e10043928fd8a18343042cf4e998c260c141b0810106661004323841d0a3a3a6268cc30d1a313a662ea872524220c3474c47258baa0c3c0b191d326bd0c167438361020210042cc859b266611fc18287250d062b5c0b091c5002a3f4404d801f24d62bb45414725860a04041b092930512166c0b0859908fe3a1c19984010c8e1a1c9f583750d264dec39282bca7d72b5c57a82b71fb23a666eb8e9900293f6648a88e5120223843a982051fb10c1633e810106c24a4c14486930c264fac15e872505b20c129f5c10106c24fa657a8746a7cf08d417353c7846e0ce413581f2a78b05841be533386c2040494990c587421e2222aca9309e643121b5c4cd09a219121b0c101066610043a284fd0a16) (ReplayFast.packedGroup 6 0x1faa11c5a724a23d647ab82ab0d254fae23f82aea70f08447ab4145a70e085432393eb14ee26344e189f314e629b452085e92846293c3a58931125224d46b08ae518161e543698f53248618bc37a9313146237fc117941714b6139c215842915d23d942e281451525505ea0b8798a8474fac52093870c8e504436986f5262628c43a58a7314da17a44f989c3131a191c498892915ca2a9431784232846296c215842923dd4c4e3cc82e52625508e2b08e56a823085445a49a588fe26929f5c215270e1e643ca941705ca1b4c1d686470dea4dcc1e4874b286224ac4989411170e2b94613942d27d6490c2f4876b0c5e274c51a8a21085610a4574541785ca140c94993a1160a489c7195411925624a45c38aa529124fae3b98777070e3a820a2c1450d42328414d8710a75b140c2cd81b32741451e0098015228e23921aac407094a2dd41aa8d4e959f11e4567539792622a0a9c3c2150f4d4dce00b801323e200549c352f58ed64bd2654c067094e32a28ffca4f18c2296a141c28314e146a61e2807d1e73142c79c42158cea08520bec1ab02fa38d2881c921064a288a78ec38d23e133f66348f1d1ec63d740fb8f7695731dac9b94725a21a1b2e34982ed0c3914b656086cb2341085610a852d19fa35d455c87271b5d162e6ba86ed0786440c392830f0b1533f667e91a89f0347fc4a54cfd8a5a08541e183c51d5233f48ad461388fe184c9cb8a9e9cb311fca264cfd8a5a08541e183c51d521c9c37042158a5a085467e8d430ba235d267ec52d042a1e846a18d750f262dbe16e92570b122fea390c38d124d184e62886e0842b14b451f8a79070e1dac5388a6b0bd208545268777128a1c843098cfc8e4329e452685e9147e1dac1c38777128a1c845b78df319fb2964273881696df1c843938a79147e1dac1c387771296217c3418a1d26d228bc1e483c71cbe3aa2141d369145d08562968a3f0dbe08545b782830f2d33861c3876b170e21a48c9835b0d363e02141c52d1aea29c41e38a2f050621749b4868314390a0e29693ac842b14b46708d750d061c9c2ea943306661b7c1d38215131e14741414ce199c214b439393eb10ba0ccc39686df147e29c467e925122463d9c48a8683143a39649b48a2f07924cfe1e38ea899fb147467e933ea75b3f2453c533fa67e314a91cc30724714a663698cd0a4730f0494c9238a68b005400b88e48c27173c9a2458b8b16184a9d3ca3114b63f4c505536d92a628429a2c50329024e848ad91a90dda4d129b2c3c70f2d4c4e1e48bca88ab2f141c08f63115e448422a52938b9e06e49d04fd3839e0182296c52d0e4e3f4c6d786df0d661a6c323874b12562e1c3ca85d30baa34f45e551658786375c03f4fd38a5a1b7c39386b30d36191c3a5892b170e456c3ca85d50d0645948c98fd314f5459651c8a3b0bd2508a3c5d3650f153f4e61d8bca91c3004c8f893ad1fa51e2e27e872f8b364cdc299452d8f161cbca1e88e10f161cbc8b292930a3a1754a1985d306661a0c9d39433042a0e9c28e84fd00fe4db42969312a6db0e9c36f939d0f2d4a4e36f898ea2cb2dbc397c7a122ca0e9c3c583330dbe1a0c94985d30baa50cc10a898f0a3a4e9c141d41b09fa01fc141806b0a5b056406d852d032215bc0e9428385061cba949c78b2836459427e83330dbe4a4c90e859b267f4ea499b9184a52746a43c592510f4245941d386830dbe3d9c10a872f0506191c3a9892b170e1cb4891947b1cb24cfc0094e5989fa0ccc72c847f089a16840578530a2cb1e84470c6830f1613f43238753282e24ac9289293178a1c9428e85d5286623948b288e08f171a0c3c5451d89021472933cd3514411e2e323875312562e1c5e292670f162b0464b478b8c8e1e2c3a9892b170e2f1493392bb26da51eca1985d523524cfe1e4933ea6db1d4c4958b870a161d1c185933f94f6303c3b58ec71911367e349869103e2367a3c5c6470ea624ac5c38bc524ce0ccc99f87a128222b043c5533f8c8e1d4c4958b87178a499c9b6947902b64cfca1983c51a314cfe36f933f0ba617543928693051a005c5e58fd311ca0814644536d8dbe4db48ad8fd10f2d4db69b6806726254db6035815b26da46a499f83c528654db62c48e84a67f46a47e8847f269a1682933c6df1ece505c9b687a122b61e543cb85d524ce162464b5267a67e005c00991f124ce254c472536da82e1b7c7b38215074e4db48ad87950f2e17549ce93af802e52129b6c421282e0e9c36f8f67042a1cbc141936d0ba617545e58017275d4db690e91a928f64db473254178dbe505aa44c76b290f0c9c5105485802651ea195c929154a0caaa41c79722b64ce2a40c5cf0f29250e2848942a8ff30a452d547d8baa4db2a3dd42b123542467739090a8f31b7c03584790d2151de1e29341002e51d6009891ea8e7296c7f58a34a8e3040c01f52698f2249a42d0546f8b9e15a49088103274151b606e8d3885872b946b086d724860b0c388546b98e23192830c6d70e0241845495469819625da7cdc5e91f35519e55085ab28cb2afc3c34f9b962625dc3034957a00a14ba28dca05130226dc4f385a51582292414980d118ba469428d8f9b1e7a10243e68956a8c7366427184c50d2151861448ff6a8bf16a493a8784a8bb3d7c4bb545b89fa51662b7852aa8af16a43c14d3989fa)) (q (ReplayFast.packedGroup 6 0x15dc1aa81930e9624ac5e28b350e7e1cf44988ae51ac22d446348c870b9a4eac9e183af18024274514899f094a28922e6d0b70e9624d43e3892918162a944988ae5125621a45e28bc307ae367c42443558e9624a46058aa512622b944958b510b9a0d526cfc1750fdd321e89081ff0c62299a28dd48922810ee63a5892b178a2d443cc83c92672004ca4791f08417051456086c10526169419a86f70dea0854323878104160ee43a6892b126a2f1443487c70a36321c7f28e34990f191c3a68933177624a4552892b178a2d4412993a101ca38cc0838b35191a28a4511899f130e27e228dc74d12562f1459a893115ca35845a886d31472268c51d8a3d13a628cc7708a211e8a3d4c5638f5b1bfe25dc64343b9828a2b0436083330b4a1bdc37a86470e8e0c2418583b90a361d2c4958869178a0c2c184838118d2009c6c292f109022abc82c85a08a373e5c01f93a08773234c7cb9140841705143c08ac10d82169419a87710c8e15dc39e820b0e9624ac5a894890a360ee49d583b3158e4e721dcc74b12562f1449a87c710d20ee228dc1450b4a191c3a58933177624c4572892b178a2d442d586f70dea1b4c129874706120c2c0718c690a36009c6c2451b95821b04199864725e212044a185a10846113422881b3035618bc09c851b14cd36163a5892b16a2005c6c292b311ca2324019948c999b108c4a143b9a5ae0e0463482e903ea0af413d868f20be0d62105c73f028a1e0419a8ac10d820ccc14985a50dee1bd436982150ee2191c2bb8f97274203947198193021a0444083803f0e9a075c105892b126224a41748b51178a52246b08aa5166a2aac19383b906524eac9e190c1007242748ce87149557288c5ad89f8866b05143c58647066a1e543ce8b2f0a061d2c4958869075a094c6cf8ccd22822aac3c4869306fe404a666cb2f0e9624ac1d685030ee215dca448ccd15572a843bf8aaa999b15dc3b8874b1256522443483ad0f121a4c8868ccd06fe36ec13d82ad235e064c1ac806b03ae05b43f7c74b12562f1459a8c690e9624d43e388c5283242dc050814f101620343f788210f760824a4589b7149251a498f4d9f965e0eb42818771078e0f246668aa10efe367c55591409b3f1d2c495857729122aae3a5892b126a1f1c434838107ae42dc0e080c10322050c2cb8aab06b133363c486931cbe260c1568290965f2b042c682ae866b051466689350f8e24a4552892b10d22f145e18d9f0f160cd459791411fca4c9c7ff859aa64f2b0436093269fcb45049d583af145628a47f28a24a71b0ebc8bc53278f2a1e743c083ad1c69450651c8a3b146628d47f2c5e924c12cbe9d08df3264e03941d69486866b051466689350f8e24ac4348d9f0f16191c3ca879d075a0f1c1e48335165e166c54f81431ff247c2597c3ad10d22f14560877d0f020a4c5978e3598d20e0496b81f506b60ba47f24b2f96a228e44b689a313a628cc9c693291d722b1c86c8b2f2281367e1298e3512522a944958bc5178605143c587710c8e15dca4493271b3d21261c092d710920b041ac539d92562f1439f949118d24eac1d78f5b180228a44cf89cf12ed0d5639f873d0026026c959917911ca2324019891f06aa36126e4cdc9158216ac9de8e449b3f24ac5e285770ee2522449a87c71252302c552893115ca21a45e187950f3a0eb49ce83cb0326436c560877d1b3e448c3c0807d013a52464958bc5166a31a40fa89350f8e5064149892b10d22d4439f92d707020ba41eb90b7057a05d413d8359029e202c40687ef0f76522c5338eb91491522e4948aa512622b944958b510e7e1cf4a01948b1802100c20487b5145208b4192548b948e503c06a539d875a0afc9ce859b0286212659a8c69118a506439f873d25ae0e041eb90b706b205d40ed827f108620fc41d87d91042212410482f70d3e181c20484051492269c5218a23165247ba9cecac10efa1e04791939c86ab2ca41aa53278c8e4c9c7cb93a11be64a4c0728ec1075a021c1938a2b1452288c4cf89cf1f223d6c1c089f9216e51bc06593b70d363e6a71ac1450f160854323879d066a1e741e483c7075a24d43e38929181624c4572892b178a1cfc39e87710aee5224a45859b243a2a7c732809b1c6a005495988e5003e23240198875123e31a496b816d165207fc1038f6305de3ddaa45c79d07920f1c1d6879512562f145a8877d1b3e448ca458013291f4acc6348d8511ca23240198875291b129448f548b925621a423f85a10d2a050c13d838106b10cd69d083351a0552265e28b5117861cfc51c896d1476274c519876f1d72497c7ad87ba8f1713f42d2859b0f1648742cc815508f22a849d44e5f8dea397aa3cc68902aa16729ecd19326a70c945105227899e489a362c5750d890516a0886d326a629cc0a2867d143e191c3a5893115ca41fc4948aa50dea1bdc5e58193148227cc4c6935f042a51e452d947b1462089c7f783290c6e0ee49ad5353828a19f4a0886f70dea1b4c10a86470e9624ac5c393d928f64d4c60754858e8e07ac03e821302be10842cd547b87924ac29f6d21d08424fb2a3cc5031f2e4e843a38e330366043401f85a103d61a2430e515d941e457451042ab89fa4fb435e8f5705562aba9f6c481243a4fb495d543589fa4e1ca1a544d8bde17c463e89d11fb615029eed3b727ba) (ReplayFast.packedGroup 6 0x5140b786f70dea3aa40c98a7114d617a410a8687147e29d44f789bf1312191c28d8a590f1616945608dc9149a0a4c36084e71fa60ccc40d8743115e427c488817d1112216443288f5081228bc7ae8b2921011e2e1c086f70dea3aa40c986d30bd227bc4df89890c8e48742cd859921b633ac0aa81b308f21a240eb878b00d60ccc51782930f6e0ebc4738a4d20be27445fb862f080e102447a87b1178a3d743ea4dc994b228fc1c08a6b0bd227bc4df89890c8e16945608a4d0d820ccc0be8fff145d33ae90e93cb0b350d8634d8333015205140b786f70dea3aa45388a6b0bd208543438a3f14ea146c1b08ceb243a166c86d814303661edc3c58a4d145e3f4c1d7886b1ff133ae0a2816f0dee1bd475480a90a3629c410a8a750d0e0d8452c8a3f070229ac34d83330d421b4c2f486470aee16940be8a4d145e3f4c273917b075e3e2c435887b11ea3fe41ad905f01a637fc160436194b228fc1c08a6b0d360ccc34f86a10dee1bd475481930da617a44f789bf1312191c39f8361243a166c2cc90db02be06cc236891503ae1e2c51783af0f6e293482f88e713a218bc47a8bc5062a3d7430287d510261ec2473c2ef045e0f549218b1510ed1e2e978920c86c3296451f838114d61a6c199869f0d4217a44f789bf1312191c2bb85a5149a05f451783af20be404c1b0860505de44ec658417d8b4a29342d586f70dea3aa436986470e8e0c2c97880e30902250c2d08423089a114474a817d0c5e04e447a8ceb1411146e0a28a3f275a4e8408385a5022228245268a2f075e3e42054c14502de1bdc37a8ea914e229ac2f48215147e29d43238a790ed61a748c98387129625146f488eb16722e84303947b01510fc6069946882df0854343814514e2191ca08878b0a361e741d685090a1624542818a59165e13945268a6b0bd228fc53a89ef137e26241c08f911412012c6e4816f145e417c1f890ad11ce2a82856d05f0bd21e247b38dbb00d6239e0b688e687e3075c2f485770d361a8434f87890d261a447b393b71b7609ec236806b032605b43ea8c65100e1ec420383f0a0bf03d406590f887e31ec40a783f09b93021c23f93eb10920c0c34c928f06860bb4137451b9b92166423c859b153e48740a290ad028a372454f94110b361a6c51f816f145e0ebc0a1921d0f1629345388a6b0bd227bc4df89890c8e0e047c88a090a36296482f83811fff0ebc7c580cb1ffd42b69d493dd1d51146e2f486470a364e84a3793b701ca3a5434d832702da21745e18bc50c0e2c4ca348316a0bf3f4c818c86b06b93ffe7c5901301a625dc436d3251f350fc61ac842907e221b21b0c3af0bd23e2c80980d312ee319482f883b1f8905be0b783609b93504456086c11ece0a4c2d581450f1629345388a6b0bd228fc10a8a7513de26fc4c486470aee372481893eb24564f3c240827b1d5224540b7851b013a28bc52c83af09ce0e047c580d320be25dc7ff505f87020ebc9928cb10c0e22c434f8aa51672319464690ad06b1239e7cd88e7264a205c4bb9012a0b3101c65850138e7e17a47ffc3151ace2154427840715ca2a9460590d29fcb1dac1c39193075e4bca1b0d33f0f3902a64df8989145e0ebc1ae835b1032076c7e283e501520d827e9cf6114b137a617786d71bd13e561d792ec9dc328cc65b89fa9b3f29bc693ca2d26d2286a643cb910f12187415b83a497d3288451a8fd313f52bae52489a713ae290c6a78a22909302149aa47ef878e1e7228dd2931be505be1e4879c828b051410a816f0d0e1ae49af861d127a1a5c0fa86470a3616346938ffa8b9b3fec2cd82b7030201aa28dc145042a05bc34386b91cbe4d7c30e81f5127a1a4c37b86470ea624ac5e2820b126220d4557874725e22bac19aca3b147a283c17a915c841731a48f8416f828a191c0b7935f0d724e1c30e8ac1257607d41068ffb0e960e944958181178a166c2858c6911a505be3238145066a1bd437b820b09fa140c424874b1256142c284874509ca1b4c10a82530ee215dc5f48d850a3601f40b7878928f22a820b7c1d703261d2c49a87c7125621a45e286d30aee0dfc0b78fe506b60c541ae82970b990d5e05082c082df1d2c49a87c7190e0d5c3f7816f07ad146e3a5892b178a2cd449a87c712522a944988d61002a4e348bc851b1192007c472891f1eb63d4c8ed8c8d1f623f8a6c2c6f51b0a2a84344859d02aa06047ca878f0f0d361637b86f50f061e243c78dbb241a38cc01f93e1278d2fa651c8ee1291222ba424c4fd0e9624ac5e2850b0a061424560858d0d824ed4469807d10ea3614634451b8e9a24ac434938d1ff21d3449a87c71252302c552893115ca24ac4348bc517864e34424420b866a1b4c10a8253028a1dc432385770416166c90e859902861a243a383330f1202ec1bf8be903264eb4978807d03ae1d3449588690f6e146c6438fe506b9321e39e874d12562f1459a89350f8e24a46058aa512622b946b08869178642dc42493ab27860ebc1d880cb213a28ac9f98a248f6f4feca1b43b9821a38ca1aac4d90972177a105c14515821b0414985ab0b4a0cd437b86f50da6085412987710c8e15dc10594171c8a1d2c1bf82ad125624d45578bc510d21f1c1dc851b06aa3f941ae835b0b9b0c5485b81db014205c4160c3d507ae0b040ca87b686ab1d2c4958bc5166a)))) (q (q (q (ReplayFast.packedGroup 6 0x288c4fe8feb1f5f2ecc6474ccda326251459c83870ed60ebc7f2835b014246e24d6ca47149626c450845119836144452789ad13eb29dc520838113ea282c1a4834726e127d61c081cf1f2203441d7831714622f141a28879242a287a4d6c511183602a43b18573141629041c08a6d14e629dc32485e9149e02a47c880d1039e0eb41d783170f3a28c442a8857178a1b4c5728bbb10f232dc09483dd01ca011417482f506760cfc50f874525360c2c10d8d8f135a3334319451198364c9489d919d13ea3ebc990913b0a2246727d7c50318364c9489d8faf0ad60d242ac80e522c5144628892f399f627ea288c5e9070e1dac69a92f312961a7432488192366144486a513b947629bc5338e1b13620d2450c49f5a33a27d45348a3914a60e1c45c8a0306920d1c6c249f5a33a17a4993834922763b2434e876b1e4e27d2993c5e919f627ec3c5c76b0f1546765198a4714963ffc3b58a9d068a0d244a893ab233a27f2992c0a919ea4c9270dce1b14914c960549325149233ec6038a04a64b02a4992876b146633ec60389faa64b306c0549327264a17a467d8c0714054c9660d80a9264a4c9e519897113ae269c5238a4314960e1c2f48649153a37a44a5894f12a2301c475885310321f243e389fd174213c42798c9918e2073c10381ff18fa3d8c81e8fdb0bc94c96603878aa63f442c9b452f3940e4f441c680d117cd037e06f8c0e8c1b15ac467431b981e0e1c779894b11d6214c3068511063542864e885409edb0bb434b4c5399ae282a3c5cc0f1296206427389e881bf17a489c40a98152037c3c584fd1b9616943aa852f18a614ac0bf8aa106651e2e06f80a90f1642843cf8f6ca14302a43c580df0f3e3c549af90a0a5b728d45218f9113fd1e2e05486850f154a4e7c88a02a33b1f1c6d2515193a24a4c317478b81be02a43cf919d0f322bcc17283cb036a1e2c58bc79f15e61e0c344859c8f1702a406f879f0f16467457994171a4e1e6417283cb03260eb436986470b562b04722829306fe2c5c5078ec722a12c5e6938b1725734bb4958cbc926cd2c5e90b89651336272c5088a1702fa2834509905f11ce3e2c06992b103fe37fc58b8314a56317a44e88da3252735dc47a85c316a23e6290bced705ea28a48ffc2052299349e50d8a3d14de29a45bd8d26a33b037c0548af30f3e3b8c3db4dc9947a0e046e4515da65e292a3dbc79907920b941d687b70dea4ba499c8013226a3e4448f50a195820adc7ab4f61a14a144a75fc5e91d7d037e054867901be29cc51d80a91a6a252c429868526cd037e054867901bd264e8ae87948f6f1e643ca8c3b07921eda06fc0a90f161a1406f8a4114da287c5a2938914da29dc323895305ea0e048a68855178a0eb441a887923961e643ce825918f61d5c37b821b14164b6c5e540df8f1602a43428f6101be29a46c28a39071a1a1450b856d09fa0c7c9be894b12a20bd442987c7062e0f7463d80c10382280c4c9853108ba050206fc78b01521a147b0856d09fa17a4850869d1d921dac8c98387129623ac06f8531018246ca8bdc53b2521401e1d793f09ec31e2c05490071ec2140c34293a101ca4e248b1d1631d92428434e9193129623ac42f8d07191a28327b0d0070f1602a43428f61148229b450f8a31044e2dec8b94f6181521a147b091639b0a29a27b0c0a90d0a3b2489d869d1ec21c8651987211421401e054878b200e43e28aec6f5262544ee2f48a3d265a286c3b58ebea1ff004c47250078152140c9d08567021e04442ab843508622c8471992110eae0f1c80350f98c8e1a148568a41138627cc53b8a6d149e287c52d8b450bd2139c4a982f5070221544278bc5229a20d45728c0b10f20ecc1d8825f165231ec84a50ad8d0a42b44be89b314d2278c5238a39142e294c9be83870ed6139c4a5895110323e2c60687c7019640b47b190d387625132856c6851ffe428434e8f6111ee283a7b0c69d0d0a464c3b5894b13ea17a47b050a1947a266450d4fff9496458c5194e95a3fe282a6edc4a70da1372652b8a4b1172281a6c2d391147125fe021808112fd33ae00a935097ef376c3b94bad80264d123dbc6f523e10be652582f914211e2e33f80a88a37222440d42ab83ce01020bed0a1142505be3669456828b166490b85a0815302a49af8145147e085453a8a7102de1ae472f861d070205f450e893d1dae2abc3498697145e1bdc23c937b1d52110c1e492f10e8e13f42859463122a1b140f38105068105f635c861d270e083456092bb122a47ec28584790b9905be054935f042a05143238a7902de1d14284850b122a05f4a0886d30dea1bdc7548a1d147e1dac53a935725720f2434d861d03ce0ce45d6834082fb19f4054416f842a0514054935f14f2504437a86f71d5205bc52686d3147e0e1c3b58a7514e227bc4df89890c8e1ddc4a5894d128a214c6658d61244a05f452c84e70cfa287495c907f0d463d7418b88170faa032c2f787b082fb085494992b082df50d415590ff26ad02a60a2816f14d608543438a7514e202a40be87450a1213f4281850b149a24541b0891503ae296437b86f51d52064c36985e9147e27bc4df89890c8e0e046c28a2f075e239c82f89d10c5e23d447e8bc3178a219418a8f5d064a07d47cd821b0d3607cc3c48dbb27c10d86560858d0d824ed20bec3610152) (ReplayFast.packedGroup 6 0x17148cc422b8dae08ac3184f798702293452c85770c0a1ae4436c6190c2e07d4200831510ae2d74658460594ea0e045268a5909ce29c44f789bf131229fc535886d01960c5c42a884f10ae2f1456a8ae518162d7443c8b290a2e3d8c3028b130d423e547bc4605840e18141618f7890db0e04273886d10aa213c42b8bc515aa2b946058b5d10f23e6c5948eb91ec61a8463287dd1f2b1b5c165863090db0e042738317062a081c0ff946910221a7c4364811870231945598c550f5610a4408887b1ec611cc47d86350c5e0b2c407c6d5152511ce444880f0a82170c2394811885230346658811165211ca6fec2ab01523e5451d8a3f1466290451a8a3d072e1d3c327892b245a2e1c20093d30ef637f46444f95855615dc7e982ab1f2a1e9c054857707021d3c7e6892b126224a4499893514e626344e189f314b629dc5e18b51178a21a46b08ae5154a302c3e384e70c9e31a418b8f5d1ec607d406591510e7a2ca44b38a6d0c321a6c4c98a3122e60ebc8cb822d23b63dda4b3c0cb09ce3ae492f81ff28d2015c63288a512cd454627392610bde17c43da880d029e434c7fc4fd3931226fc5388a4d14b229e41cb84e71a6a1dac4a58945129e365c6c98fd316721f241f38ac70a2a17a42f887b90f6a002c0698843101a224c2068055091a0b242f38195029d404e6a19012954f17a45538c94a0271bf4155901313a628fc5198a4113464ca456e874f125645265c38c0f13aa3222809c2ab20263e52370c6b10dc1404e37e80a90702404c3a78fcd125629cc4c689c313e6296c5e18b51178a139c63483171eb607d4065914917ea29b28a4c64b1d72497c79b8f9aa02702a45388a5914f2139c69a876b1b2e252c2008fd30bd240845354f95949a3f345274ec3a272303a6d0ccfb070242e453c4089880201142118088962f3b0c51549f5948627f46478a2291cf159c2ac93f70aad04b63d291490f4a2fec359878515820acc39986e30e760adc3af875d0696117c139825106c204b23dbc7a51e2a1b0c3c18ac1056e0acc6d084530e750aae155879f0152239c76587b691cf0aac054879f0eba3e542b38af30f320b941d686d30e920f2c0c981b5162e16a42d58ac11c8a2a84149837f17be15cc8ae89f525b628cc4738a2093eb457496d919d13ea239e2738fbd1596417c7c58a05138e265c50180d30bd21924473915103fe37fc809943ea33b288c52189fd1f3b36945d98ad29f2b350c15549f594463e444fc451193ea293a155cf950556140c28880a90ace15642ab80e508623e740a28747066202dc90881eb03de186c30c84490d361af4344879d075a4704139938922f629bca16916f25d945ee60a8a3d1442283c8b1c397044e445617a8938982b464c4a58c1512a13e7615585030ace155c21885110152140c2ac86b10e8e186405b81eb24213e561558e6f0a213c3e67d8a069cb7396c5214c9189e6324208cc94b128a364c8448cb108460462565c0d11595386e2b98f9c8ecf0d243b342ab855629045278a5b0152306c4fa87631f1a15cc5054d8da39a2a4a155c2ab285a25443e38511183629bc51d8e1b2092305c1a48f951455312e6b88f6c927f1dac607903f1abe252c2e1917a919f33544fe486f8ae6233a155c2ab146614444378c1725e521be1558397146a28cc99489a3183628f44e9896d0a2202a45108c4b19f63e2c4fd80cb209215cc1a4933f141e011432882f5044e097449c882f075a0ed41db8b1518161e74a2692988557306c28880a90ed621bc49f8c171b1a13942858509233a0aac88a92890f6e1d64887841b0c2a518c72f844308d136369f6874706120c2c8fa493f870e306c52589a713ae25c4437876b0a223c3c49f8347068a27f49f28d8d10f621e4272885310322e1c86685ef0be21eac1c84f0f870e306c525886f0a2202a42b98d8d0a16142478787590f6f1edc3ca4f0f923e4a0c88a93e503ce21e430c8b87288936369f6874706120c2c48f486f8ed6306c28880a922c60be490a893f10de0d246c684e5005a3c3c6cbcd97181d36360548c4b0e8e4fb41c3876b01524d7c99281431b1a05640c18311153e00540f586f70c3250e43ce53258152168423f8c0f0886252c2308d9310be1004992535fa7da02a4a4286190c361a6c200877b1296364c42f932599624f22625cc4b09c61314992533f88d211ac87e84cf264b21243ce52158a22306c17c91630ae621be4378cfb268921be3b58387242a02cc285886f074e0d6c1ae827b02864c943ce91cb0dee4cfc9aacf9122694cfe437876b070e0d740a18117015206fc0ea81890b3a1a2430b840125b632c45f2cbe5181d4c963c786990d2616347ac8191035e074a90ad215075a1e74992933f23961bdc9c65345875e27e299fc0a902aa057c9f68f5900fa1d1c993c1eb0c314c961d6879d0b36168424c85b90996062437b8747271a06fc05b8116a42b21bc1c3876b22ba0d740a1921490df1dac4378951181d48561c3876b0aee166c2d084990b72303c0b6894b128a25446c98b390f8e0d6c1ae92db158e139c40c85f1211e0b0217cc2f9227646e61a49048a2774eac89d51638a2202a43af87990f2a34fc1d682e522760f2c0da876b0696458c272850b0a1201f4106919d8c32186c98c84011b2d458e3b585a10d12303c30c894b03ea214c58e513b9486)) (q (ReplayFast.packedGroup 6 0x16ec390906f149d2dbe3db831a825b145c0968a550baa174c04d8a3b1492139c9418a7316de1e7c5378c590dee363635c879726d61e0a62cca3b1f1a2814273928314e61e7c04d8c07987628ac1d7876525712dbe524831b075a0f1c5158bd1187e2812408c013002e31623f2c3470ae6305c87c876286371e8c3768796825b145c18d812d1022301c5208a3d0b7615dc2e985d50f3e47c415f8b6f146a28cc9f089d312da268c3f28765141e089c57f8e7f0daa03dc4438a92980f28cc2dd9329186627ea5b7cc3b1441204628b812d16de0c6c2dd85d30baa36344088a5714b61e7c9598c0718762892603c3810f3e3b5c3b28a12902315dc6038810a15b1ae43924c07980e3fd63cf8d3e980f144482448119022301c70cc79f1dc5301e1a390f9180d20461c08e190f3e42b43b2881122f22834892921690232fb41c084e7075e3b5c82f89cb12ca266ca0a8a17057e19247fa8ac309ce46741c08317062a0fc40ff82071021467634f8eb916b23e6a856c7651a4d38662888e1926e1363628b831b0baa174c0968b6f0b763bdc3cf8d8d02de36343cf8ffea1171c54459903c9fff19e435c8bde9b1b1e7c6c692db224a4aca6c6c79f1ffe363283dcf8d14053ffe7c68c3b226936361c091f71f7a3e34501864909ce271c4cb9135268a27e415f8ff51aee150436a88bf118e2f0c5a88865270e36327fac64909ce10ac214926f10ba217c5e18b5110f64e1c8454ef794b63e345054b6f94960c6c52785bb0f3e1c8469f8b6e9d970d246f54b6f8b761c843cf8b6e98b3005448f4c29862a0c5c0ff8ef696df3b8c3b293ab242e2842390c79f070227f439081cf05fe22049f242ff8d0a478a096c517063616ec17f8a410f4a2dbc09689fa96df28cc66b8a34825b19fc09647b78d624432096cecb02590bfe28b8c290636174c2ea87a305fe19cc3db8b370ae6316217fc517063630a461f87a30baa174c2dd82ff18b117465b785d085ff0e0417f92b313fe17441d68f6885ff1e8c33f8fbd05fe3fd466b8a029feb139c37e8ed3109e215c6058b5d0f921504773842b17f63ae49014ed38702316c4a989f685ff1e8c5fd86b30dbe2b0417f873298b3282c5e583811ed21bb462c4c298636293c61487b78ce61edc59b4c298b76291c6148c3f8cfe15cc59b4c298f4a27f40e7872123ca28444a98fab10ad1c869d5919c86371c8418d8a35023328cc2dd8bed072e30a451e8cd713f6305c51086790ae6174c2ea91f1057e34fc824878d0692283c72782f5044e138c49c83b702321dec34d907a823328f45078651072e3e2c06589d312da268c4a581191b2620cc42986d5066a22cc7fa4c29947a274c4d18ea114724f4c324894b11d6364c3c5cac71f350c6e39085bb1ffe1e2c18d93cb1852252c42f8c17209228941a48ed286371dac941932d09ce13b44ed8c291356294c61f894f0d3a0c6c9a587c928b93ffe2e9876b0e4241bc17c8a4b148e3ffc34e8649269642b42b98765009610043c6846708d6479c250c4a109c541be2dd906f13f90be660b82f88e431c8451a8a3327ab16ec66b89fb072e174c2ea87a323e21bb43cb82d727aa4f8669f8a38a7ab19fc3b28733141e1a6c49347218ba6175439087a30f1634fc3c5928309ce30a4529894b10a6254c3b2817c8e431e8c36f879727aa44ec1e582d71a7e291c33f87330d361d9439053d58dbe30eca4192e928e94f2e273928291f313c421488f8a78f0ca43158544a77b46343d853b3901620fc7f182c88e2712f42588712a75b0e3c4a58d9300aa139c5638ed50a254e76632918d0f554e461d98ff8a70f3ae49af8ab326f7034c28a535f8d42081c58945178556145c51f4ccd804e333299fc741289942460129090a42f0e0490b532580964f52758c3531d61398e3588e6282d300640b452f3a5e24bca8b5c3c722d54c5e360939aa6171acc64b527b8cfa49ea96ec30b25b93a2e9858e8a97af1bbca408ccf17ae1e542ec805d0c8a025416e8699221a126c8c4526f864e03dc07a9316a103183c84041f98c9a07e222ac03908a9428604790a0894b00a42524aeb92e22baa015c6590055276601d89d8985715cc615497f807a25fa0b4d26f02d1446e32b911a9bd319246f442c38c920b0a979c1b5276545ae37d916a93bb175c4ee422b8be208aa8a3c017228d184e2e986128b2714242c9527b89f649ea90dc5cf24353c2e7458f0aa5db169ca364eab80ca3aaa8b2c6f722c93e5e2848f96a247448c90e4bf18ed62fc2931c50124c5468e27d90dca27f1694a1b41ab8356468a2a8c551227d36e61fa8db880b30aec02c529995663194549822b0f554a0e3b591391a69485682e840c9f4b1a840028a83126a1f1c49987c91252302c4988d6112562d447e085c520c23e941d882ef0e2a17741ed51f585360a8c63b85dd0e2d434e1d981c722cd404e541892b178a31a40fa89350f8e3d8c4988ae51786193c1c090b701a6032c4d589db12ea3e542138f8f14a53de626c85de884f193c92f8f9b03fe1a7c7bb8c650daa109c3d54dfd811e02441ee4517a02637f415580a90aee26244df89ef14e2293452c84e7070245447bc873d0bd217bc2f88a6b0d72186430b81f508020c544278857178a2ce46058b5d10f2145c7b180cb0f6a20340a790d326b945460698f8aa143071c2ee90a09fa7) (ReplayFast.packedGroup 6 0x14b452492031066217c606890d194e19447d98a10994f1d2408c8a491e2a329c52786d50dae44cc50882f51492485c08e8a11134e275c60b8a231242473484a825ca42f0e5c97193e4a2671d2408c8a491f6746e436989fd2696288c7d98d5515a53ece4fe8a231d3a18b4899490d8e9204642968a4924063c545278ca7121a485c3288a11237227f40e7935b0e1a3eca9adc39707ba4b8e89e8878a42f17142e18853134e275c4b8921713fa46e45089159a2b232d290bd2e3072e073c6c08e3720ed36063888d8107b924364868651142246e43288a11242e4d2e68083452895485e5118c0d10be27f489986251d39343e26d85df1a1e34f2486cf15194e293c1cb8ccb121a284465a8fa912321cf43e3863127ca305c490490d9e2a293c1cb890d242e07342f088d9170e377e69e8ca78d36424472f907b207e2042486cccb181a275c4b882f30d4a48946ef890d0e7a1cfc84486310a862ca4214821b01ca2ba46534f158f3e05be78a816f24e9485e1cb921726431a8c971c4db22b21c3a90bc2531002275c4b885f515661f643e688230092485c51183070782305c1a289fd0676073c9fc52179996214c18a8dff0411480e9018a4a9beb19cc42986b11bea1862653cca71445480e18287a322b641ec40885d50f31072e0e585e0a137426c4e551e7a7fa2aca8f1cbc316a24e1a858ccb721623d92653c307194d43968728d06a36f073c02281268a5b14b43a481190f3e161ea338586a3230eb48c851a985de1c428cec03b006e00e46774587a8be1e0a296c52d0e9204642c38e5b21222f2c8c5c3c5207d161e29687490232161c72d90ff9e1e40fc5d69091a1220c3c0b191d2a07f058468c91249e1f0f0c9a083c5002e43fa2c3c52d0b0e1d2408c8f0f136e279c52a8a6f072e1a743bd894b1b26214c6588cf119453c3e787869d207e022a892c0830baa04048d4503f8d3a23ac6838cfb207e284c4ff90f98ae6258a81fcc0d1b2623ac273937b158e425c81f4f0f94ae4cb41cb8f0f12961dec34d8e5b21f244948a391318dee3a32892c0830baa058479c8d19003e04062408100a1f30f0c1e291469e1f0e5c4dd8d9310a632c478785148b0f1d2408c8a4714960e5c72d8587129646da848c6f7051a4594837c4810d31161e3a48119149241bc39f86490d3a17a44758c0d199643ac6d48a110802161a72dc5d3239611fc37a8b0b269a4d3c2d084211bb621be1b886948b0f29243a4811920f6161c3ce8f390da61bdc3178811084605844a18d19123d161e2dd85d50b0e1a14511886f1cb541ee1e19476a0df19241cb85e91486269c4eb8971153a37a44a588eb199643ac5d08a1103fe1c8451183c1068a315c10d86310da64a7c8e585d50b0d40fe1cb869d0c9246dc7cd89510f8e37f2787c9eb19e13bde2108dda8e43332c42f91cd103213c427989d10f6218bc36a87e08a5b1d2408c87210f4a14b48c54cf7860e0cec67b83409b2f214c6144d8d90be30348e68325064e4d842a04cf187e20c52390c74902320c143d1915b183617544088c3f0e41333607b935a998f2b042cd42d584f209d416a82509907073c6478c8300c132ae2c48ac10efa30c262cc651143d301e25790908c0b331c66045878d0a0bfc1a287630f224d0c2b9823b067e0ce418581148a2f43cc5094119823229c42c385e914d628fc5268a5909ce26fc4f789890a2e16ec1c085d30baa35d437b82bf0c0a1ae49db93cf15824aec985891514ea027480a8a2f075e3b5c6038877109e476c3d483148c0b28fc6668a788b0f04645268a5909ce28fc53889ef1312145c2dd83812506174c2ea8d7514f20afc30286f70d724edc9e792bb122a027480a8a2f075e301c427831503ea3e3c2c3861c980f2a9460591cd064a150411689d096df0d0c97146058232293452c8a3f0a2e15dc273928314f22dbc2dd8bed0c092dbe6ba85d18dda1e842e847678d021d9a3f2c6850eb904b662d8a028233145c096811914aa2dbc52485d30baa1e7c62c809b14de301c3f28a66980f28ec7c68a050bea301a5b7c11914aa29242dd8a73147626043a0873d181e252c81f8ccd1b263034898854093d333c456945118d723e3c17cc2ed0d2504662ea85d30bd20be45b781190f3e27a42888a390fca47c24f4ca530fca4aca288c5110f3e17a465583810fca1e7c2f48a69187628a476b8765142d14463cf85110bd241ec3f2c6b90dee44343cb45119f1a44d208ccb6f05f217542e985bb0a2228d408c8a408a2317c42f7873d0aee27a42888975135651fc1c0894b128a25443f2885310be2ce43e38a25062a323463683af118a07349de93b28a2327a42f48ce50a2241245364ce58bd233363a0873d181e365c81f894b0052364c60689d90a8127a63908ef7057e27a42f885ef0bd23c3c672906d207e265c4b081c7039a4eb481e4b6f85f217542e985bb18b22dbc52093d514692dbe3d185e916de363418d83c71a7e29b45298387075a17c42f785e90e821cf44d9897d13c628a4886893f0d362fb46cb91b3005a12346664d8d8f4632ae0098017002a34fc4724c598f461b7c5fd86b326d61e5a5b7c72106360f1c5b78c5914b52dbe5b7932098b3282c518838119551c8689a8cfb17950be62ea85d30bd228cc52388110dee2dbc525872105f2293c3cf8d8c85f320445b782f88e43))) (q (q (ReplayFast.packedGroup 6 0x377e0c58ffa9b5720741044d55a85a29ca695c05b255931661a28de4985b0d146f54987930226dc4c38a0489531e24254927497cf32dc4fc4bd1856e0862580c2d904ed0eae15d83aa959f042461649d58ace1f92486c78124ea11e469548df80ba0cf2436c3490ad63792182c3052735211e5f387768e0f42945ad46278b2244949594591a12200549a0903e8a5b2b3c03543d98da2376c580421d8e920464296821d1e2a42441ec83c52566174c72f847f0dea1e5435e870687b342448e5903f25650c162c88378843b14b43a48119043a3c5484882c7078a026c2e986f527d611fc3ca869916164a3493442c7a122472c81f809a843b1d2408c852d043a3c54369890d060a0f641cb8847058e189c2dd85c30b8a2c0c4f589bb0dfd0b1e16382cf059a24e2313c3971f161b4c273886d10a6217c6068315239a425c2a0862d0c4e0c9440c83ad0f2e1c243d188d913d62752436c6d311b63f4c2ef84d510da1c22423c8470ba6175484887bf80b6005c71991791d0e1efa436c9bb0f46398a423cb03253e28b2384cee70bbe12cc37fd1d10db10f662fa83d90daa1b5c36984e7072e45447c580250dfe364c42f8c0d0e12024c04788df1bf91c262739097239a32c41cb8f8b019600948a887e111221c242dd879d075a0c941168f990d4a4b8c8474709a08610342488d0e8dff0e5c36b887b11b6252c6fe8d3d181e1c0c38086ff0d4a1a8c39e83d50bbe2acc8ce8fda87b31d2408c84e70e12364c5cf8cb119f62b1c20083d91e1a271a1ecc709181a425c6c986d50dae1b4c1ec85430a8a16ec2e2929f13a22aac0eb867923723c821ecc3970fbe071c7e981a311b2238c5c387c707b234f2384c6d50dae1b4c46d894b1fa634f460787010dfe1a94351873d0bce177c8ce808f039a16ec549929f12d22aca182c6d30e1229dc18287a31606456c2ea8bca8e13270c4f9898d0da6139c1a985770dae1b543848a3110da217c60691cd0f7a211c94888190c4e4cfc07a854490db1c245188bd1141642444e189f3131a21ec46d89112372316450f82f510da16ec3ce83ad078a0f6c5e585dd1b56397a436cfd317da177c91f886c97a303bc5e88d5521611c2618383c1202a488c6eb891a8e0f2c2c312c699269a49a210ec749023214b478a86251bbe252c486821d0e0e191c3848c588e0f252c383831f0bea263450f89f3138619e47de8a770f4630fc1a5875e9f7b244443d8cb505ea1c547de88b910d93ef626d8393072a4b0a436c4d909b60bd4639915107aa0ed43ee886d207908763a481190a5a3c543128ddf1296244446d887b121a087462c8cfb2036194484a4c5998b24c4a10ec74902323ef41cb87771fa61cf467d901b043a42568998c17187e28b210eccfb072e4c84912821ca0374d844fb421da13a139c8ce82f522a23e2c38a83dd004a032c2ee903d156631946bb8f950f9a10a447e80470f5620e410e4fbd9e2a287c518934b0cf20f045058fbd14ee1e8c8ad87990baa48e27dec2f5196a31ec34d837f2036154a383cd3d0d3619e43834e95872e3c625ccc78906fe483a436c8b31872480a3e2c3b505de0f6a384c7070d3634f2383c39710d918965cc890d1bbe252c46d887b0a5a1d2408c91b91e2a1d2474a86251f7a265c4e3913314160e5c69e91511fa61c1c38486a50d46177c1ea8ab30b861f1274acf151d2a4d6c45d880519f64252312c1cf01a2139c077806121621ff45528c0b0a8a189429f832897331d2408c852d121a377c46d8911129646e45cc4339860e0ce29a5cc1714612e662fa8f15173222fc46188c716a22b94402934b212a33ec4cb937097333c542738b99116222ec58a880510b2485c9a59095072e303c7e9873d0c622ca462d8961138e27e48c68a9697333c5433d8b9911f62eec84a8c25996234f42008c2497333c549b584e7212e17d490b934b26e233ec0e78b9914ee42544f98a311b7e48543fe80ef111a2a9486f5371a42e2e7c8998a0b13f24c846588dff158e3b529b5c6fd060a1e8c899915b19f63ecc5e5535b98c23a5290bc42927d1480e3e58c65008e080412f4f0d982e273a74ad34b13f1377e3a481190a5a3c546ef8801121a3c3474a8651242e287a74ac9f3131a217c9ad8a1f1d2a305c5189203044e03d4194535b9002485e8dc90959416034465b93a701ca0c1c1e0834506753c366ef852d121a0e5c4298d931962100484a86471e1942566c98ac709ce303484b8cb119f61f9c1cb8ccb0bea4254990921726b617d476a907f1bfe4d8660b8a0ca6b7332c90b89f720fe3b5290bc42907ce18ba84ac4010cf6214c7864e959b263a526efd095121a14b43a481191e2a377c90b93138c8e29dc18287a322b61d7c5e58c3f0baa0d2c9898b02a42f364c3238853072e32c42008f0d9e1a0c52899ca07060a1e8c8ad8fb3226942562969095121a44cc6c987e71b262b1c61f89eb1436480c60b8a2ca407332c83f885f044e473431b8325076a2742899c749023214b44868f15100244cc53b8a0b060a1e8c0688cb722b64e9c0728bcb0782058467b51339b2633ec6588a07080219cc8105095921a14b43a481191e2a377a7d9c5d5078a1e626efd1b91002377c53b8a0b0f4603448f293a69bbf19ec6c98cfb1962281c653c401204124362968749023224344a58f151bbe293a486c7490232) (ReplayFast.packedGroup 6 0x5047f58411202a01fa813d3a518f6280a7f5c53125ce0c2c056833a82833fac208845d00fe03640a04feb89fa263c2954fcb9a0202a27e3c4fd014a405497344eb863e0f048488d21239613aa493c5d3238902960ce879f014a249c27e90911a4240fc5568bca9f5f0e5c423492789fa249c2b68679232939666488c64924f15b4052819d0f461e7c27e90911a4240fc1cb8aad21fe026c0099147002e24fc021849d0d0a249a6d4c8eb17412ab62e986f51cb124fe0098017007906160e88185031214ba275d1250f7d0cb60098017003d02961968aad015215c43b18349033a1e8c287879f023a02949c4432d955a02a40ce87a30f3e13f42bb84eb0ac62c3c072813124160a4c8ca832d148228c450583af039e0c9c42f887b18d90cb62b18dcb129625144a8832d15b623ac59c87c7018214c4200893f147628f47508e2f147124fe49f8ab91f5e0ebc34e8a2895730e5c5d38ab917e207341abc1db06ad24fe5038e93145913ae0ce879f1f6613ac2b68aad015213f48ca44eb833a1e8c7d48aad015215b427e916312ae01a449f83ad1602472c22184e3093a118402284011f5e28d451d8a2113f628e407781cf0bd236a427581269f5f0ebc5158faf1451343e9c691f0927f343c7e383872326254419687c7004a37f47f583d7266227e44ff89970bba24fa4abc4fd241649444ab4d8582aa057c7ac9327062134aea0a91791dae47c2580c01b003a0c4474149f19a5627c45804d0f946a28844fd80ef039e4fc2556c19d0f461e7c5568d0f0ae2258c9c44d0f8ae204742878963014b029460ac67921e902966938ec90ed60e1c7e583af2572361476b85e90d3a2a744b2899b1fca30544a580a511d6206468783e51b513f2e5158a291f9628326cbc0d90a61343e1c3876b232646cc7f2894b02e2365a556c4fd033a1e7c3d185bb0b9e1e34556898f204d2ab65568a411462282c52d81cf191e3eac4314aad89fa3ea48b18fc712da268c4e98a35147627ec51c81cf0bd219246878d3d129625441968adb11d630343e380cd018631dc0ff860720862ab27e3c56d1f8e28145018faf8bd23eba7e3c1cf1f8e464a8b1cfa91d421a745018a531e0a28a287ac4fd21e715b48ca4fb3948228c41d78bb69f5f464c4a58951065a23ac3e380c10a6210046d48a031d2628a27d4ca07145a295c51e8f059f5e3a4a0cec7e50339372e9be839b27a12ede5208a3114163e7452d45879a7a0cb64a5885319fd06760ce831f18760cb47d983c123961efa196c4fd033a30ec77892811b960cb43cc87972396175436991f11796026c0099415002e00543b5801f0ca23ea45959146865b30ec2c380a90ebe0cb43a3458787920eb42e9879323e22f2c89a8da5058f338443c419da50213f40ce8fb30b0e42446908bb723960b1c5e58013282a005c00f90f5165643fa5dbc19d0b0e4a045db87950dea458a5dbc5d322c506766e5928127f202a42ea819d0ba61e5c5db90f2833b4a046e593890a1e15dc1d6856d16561d847648d2706964ae408e8d850d3a4bd44ad917b02e202840ce8f04a7f31d743af93f78ae20d2a879c7990f2e472c2ea86f71796026c0099415002e47c48bc90f3003d4fce2b89128a7e30c9c5d98ba6a7db280c5148a391906294a9f4ca0514aa28ec6418a2aa78b4d9c51d400d801a44fa3f2c56d0fc92cae33c8b2a8de71bcc8bf49a58de226929dec50909023aea9a5c6f30d312e4e1928a2c8487087412185d5078a3812121c21d0cda090a23dc05b00864722121c47b0ba608741218b932122004a121c30d002a4d0437d8242972711ec2e9821d2122005c9a5447b843a4f845c993c5277a08743308b93043a4f8423d8d8f8dde025223dc21d0df24d34040847b15e6363a5c9c21d27c2142c0b18b92a7c30f0c89553c5a78a00549b0821ca7ab4f9452553c5a78a08729e5c49f09c54f169a593c5160a44ac00b53c58df210f431e53bda6c20052852ca25214a15029d9c4cd09a218f29d6ca57265a15029c3c66d16094dc616d82df0c7d4dbe5298a2915a6280a9b5c2890d6e1a4a733c0671ccd4d8623f86f116150a16142837aa6b719b410e4b05a5c60174582863e83ab07540df534b8082010c321447b887a11ea57ac017002a3ef2121c63f048607b49e2925c8b532bd4182c5a924ea2b042d58aa105120c1257acaf50e8a4c6c35f847926de1e2257ac74728022bd4989c6c10f1139a61a28e68a5c7190c4f8863ca5231bc404c52698996131c31e4927924e5052565c3c507860eb483d87bf17964acc5659134a2c70f141e183ad26821efc00b801301362f2ca0a9163003d483e3288cb495970e5c56551d194e629b453b90e5143d456e2f48b591b510ae615c8216a2670a247ac8696a163213c18a50a5a876289284ac61b0572185a79cce5702c23ce468c807c9caf020c042810085570d24736421d843a140c2e782ab0ace395c2ac843516421e7c84a90911c654256042918aa07f0214892501b80ce01943684fdb92fa26cc4f18ab49f7b010c01f855e91bf04241a388df1e3d08ee17e823b04ed3e5e5208a1f26d228c278ac5590aae040c2188d211c813c362818d8f0ab23e5ca3842d98e761cc416c83009bef39040898df69d0f16ec66a4e6386fe30f2456c8ad09b912762348467093a138a6cfcd9f147937ae5149369142d)) (q (ReplayFast.packedGroup 6 0x107420883eb14fe100427e833308b21a6c82680c128de4fb49f48ab9990626a6576874a8e43169420883eb0baa174c2e7856f25da2a843c183330f1a3f2c9db803c87d717542e986ef27462ae44d48447188d0ee65368be314e504ae6928be0815b02b41f58e9d224a169492884fd0256301405490950e4243742b083b90ab11c8685480a5015a0fac8928a7f09fa04ac39085a51d3a301404e925105261b4c37a8f81002600ec0c9901516be26244f78a7914e22964504937f145e10a4215894b01de2a5c83c4c05955a462c00947218ade365a095c0ad07d6449492884fd02564b9c2b08e49015242541f584fd015a04ac97385611c923db405291251d3a1694928829314fe3c740c990a90da63e0401d8423128601f40eb8a7d16be26244f78a75147e29ac53c8a7114b24dfc517876b0bd21a744a5894d05861c825afc74b125624c44948b87178a35845528c0b1aaa0e7e8c393d127a634d484e896d146a27ec5108a3916be0e7c602518794ee26344f98a6d1482296c5058a3116be3d4ca354f8194fe46143a58a6b14f229c49bf85e91f0146164958931170e2b946aa862f0bd244fe51c8d3514d942a605283eb0b4a02b445a507990be0ca263ac74b125624a45c38aa51eae34d451a89fb18ea28827abca5b141631d45184f1d9d5200545e591f1002e42a45d64e49814a02b41f591251d3a494414985a5155a16448c591351d522f2c04d80170f7e4acc3a788750066007c077892b125224cc3278bc5154a1f2471b8ad3219e0eb47249467207a168e3699180825702b41f58e9d224a16942d19251014a13f42b785311e3a02a48ca8f6d09c63d5c6c1812a9edb021423f8eba9eaf29fc05480c109c647b4230804b0846110c24082af0da63d5c6e5cdcb14e93d5e3a5892b12622e1c5e28ae51aaa368c51c920914d93c765568591231651a274ec5a5014a3a2637b88b4990f0d3c138412b815213f42b7853108c211ac06c812b277a156422143eb815a41e21c8ca39140628a45298b5f072102b61f580ad0b12321c92885a728463d647ab86f71ed9321e0528c87015a0fac5f48e3f8baa174c6ba937317952fa637b898e92b71e9c61d40ad87d6321c2ea85d3014a13f40568d7517963c7482b453d8cfa49e2056c6f707d613f48c2939f09020304295856f014a321c2ea85d30b9e02b43a380b100fe4edc53e81eb0d36186c3238be90e9624ac4998bc5177626d21ecca73132228ea056c6f70b9e14f41f584fd230a4e7c7448d9909020304295856f014a321c2ea85d314fe51141ec80b1015a377c8e28a75147e29ac53c869d12b5377e1e392ea87b313f4295856f230a401471f83d900fd14f63778ab907d614f25f4ca3f12b629e24dacbe924124e9a1ecc06507b24eda29ec6ef09fa14ac8c28747273e02c4240807f03de26d21f5cc870baa174c2e785bb014a42443df85911aea249c02d8bcb00264acc021801f119221d48e4809b150624a460583eb0b4e49442d1858912fe44cc2b790ff226a2a4439f8cc087d7424404d8a8312662eec4948c0b154a1efc27e852b230a15bc060913519823a7403084f307d614f421581c5152d321e2ea85d30b9e029427e85a5227e461c2b791cf273e1204a3694771bbe321aa3bc0c114fe51bca3ad1c5190728fc5178a5919062822a37ca7d0e8e02c41b451c58e9624cc5dd91c517d151b63a386ef01620da404a93a3089a311aa2cc663212941e627e945920f151a600b897ea8cf1e9c3cd5463838a40f2a2fc44904e5517638283dc9d130fe47445457891a177a8bfc67122fd513621983fea6df28a4860936ea8972e1c01554458d0e01342324e3f89fa14ac71f9184a87f254c50e543da3163aa2a1dd36b25294ea690e85990b3611e40aa8c5127510be635882f90c3150e67e9807496bf03bc8678b5ea86f057c2d0507989fa41e2862c5a50d82431247cc5ef11f150d62f48606a85b0d0410d8be0a82f29cc51d8fe5145550463a7892b170e4eba9fec69505521cd29fdd1c514750e3e1c7916f211d4fe68e291f0a5734ae451d51cf8b4a175427e9091239e348449383690e8d4d161db8a96a0034d748008c98a6870f0418f8307253e43dc37686eb02c21efa993cc9515db2bb492c52b99f9a29ca8e2c38120ad45ee6d28a40a2c729b48bb8a1ea24b1bbc3ca80a50b4a1e9a87aca770caa29b27f5ca77196a287a7e3c61106653ea637d88b48057464c51c802b141d39663d0943c9b9729ac53c8a1d136228fa6c5c7a70f2d2ae62e985d5012908f66c58e58820308f497c40a5814a04042e78b6c820315b4052866d0eba1e7c27e92b512b24a042bb81010dde1d1c31e863f086610dc19781ef008202c405b85310a5e1124928898f052638141d6805d035e04e45db91630b0e372c4a2895115b62ce43e3839719322ae44fd4c15a68a27ea581c9531425040605284fd0e8e1bbc6909091061e2ab44d48927020113ae0e78a02833b3ea453b41418dca2c0a052c4fd014a05042e78a7d11cd0506052819d0f461e7c27e856d250a30542758141068e1d5c9448fc71f96472c23f83ad240a40fc2e985a102863faa81fca1f14da318c5204feb872e4f4c4a2895116721f1c5f883d7039e27ea7e5d0fd09393f1e0528141068e15b47e34141833a029427e8a7d0ada1d8c7e585d30baa1e443c681852686) (ReplayFast.packedGroup 6 0x29402082e70dbe39642bb858b2122164460290ff24ba2f2c959809b10ea00cc4648c9512e617a41cb8929126626a485b8b1f18161f2435386a91ebe3f040ff8c6518aa1eac648842908e502b62ea85d3014a010417386df1cb2149c05685a724a21c84a11858918a250bc75586951aea016c5e5893f05da0aa413988e0815b149c05285d50ba613f449280bb0082149c2e780a505ce1b7c27e945b187602b417082d70e721ccc34d86b1069e14cc29580c1022a112c8e48906815b333c81080ad0a6502ee29380a50baa174c27e80bb124b4fe46ba40bb8082506c05d890198a24f6a056c0c1015a320a05dc5d50082506c4808791124900ae1a783a70e9e24ac4998b87178a2eec4da80c10322165434c8d7105b61a6c05d802b14f5255e0ac8ff2924b516c29385d50ba6173c052804105ce1b7c27e90210a6603049cf80db090201fca19898314fa311c9f3869b120f02b4120490189fa1cac17d94330a3a01ac03f80db0a65149e2ea85d30b76029402082e71cb2162c8488591180a249c49f80430e9e1194233893309aa15bc3e48c6f2269148e8da874c88bf012c6f6439f947e29e4504937f22de36921c8c23f17610d361cb90011411057e0e8856f02bd0cce025827285cf19a410a4241947e29ac5388c1d143908ee3a79163289624aa0f7c247186906b61e3824106120d0209dc13b1bda012c1a641658686012c11d415fa64a0d3409d41158dda0bf413b80bb08be1e446d640bb84e2249417340b185fa3432056d3fb28ea192c9f6405d9bd628e2020c0b10082029427e80bb00ba43742b08559021a3a24009405d808240540b280a5015a02c402e8401083a02ec0208115072202a453f841909fa06b436986f50026064c0af85270b360a4c2918fcb03de012c63a803916bd06b605d80a5016222d20b2c0a5017602c47444115a122301202ec4fd224a38143778a9f2692017205dc0b1008213f42d2859b01761d1a089c6591435017602e8b05088e1912058c5d30082175400980a5022a256c0568401083a174c02085d50026424408a80a50b9e05940588a7f07221d2c4948aa50225067650f869d1435044e0ce8a8f26de1a747d940b18ba6175400986f709fa1d1c4c780b1022614ba0b2c5d30082175400986f7131e498a08ac5d30082175400986f72122173c00c80ad014a16949318115073e06b420e8a7f0b4a10043a68a8f12561a6c5e2878906660dfc0b2845b062e0304826439fa02a010216ad02714d10ade63d89fa82cb29fc1a78165035b28fc52c8a09145e0ebc7ce4165951e1a6c3c4837f24960b540d69044822b13f43a380b1209a044e22284590c790106020811309fa2ab47b64113814a02b420e804113e229fc208840109fa0454089918b00fa29f41c882b702ca15842ab88b508461b4c8c2874c856f13f40568113022a462c02089f1014a15bc6c182b6872329d45358a790d3a24020b2c4190a4e0a4c0c9841d14fe10043a5892b126224a45e18b87178a35845728aa5181635540b286d3072200e41cf4391a4863d5c534897d13c626cc1c84599869e09d2293d3b124150ade054841d14fe10042b78fcb0096372c0f7c74d12562f0c5c38d55227e17a43058ec71a6a2d120b2cf670d36496489f4113808202b420884fd03de05942b092110ab229f4089416583de045405280ad083a01044f88a7f0822100427e8165056e005453e89830dee1a4c34d8a8f12010ade53f938283df045402080ad082202942b781ef24223a2400a41ef815a1064976806b0ade029420e8115008227c453f8411080205940548fcb007a012c00a8dcb279e1d3434d899082cb29fc848859121fe026c2938ea8822b0294056841d008227c453f84190822100427e85a50b3604540b0815500fa06cc054806b154229f43c4837f05660adc3a381ef02ca40141a7852f04e215846939045265606b63a5892b12522f14552831526de4f241028a0d191e27da0b2c0a909fa169420e8a7f0ade34e42ac80c11f9642dc02581ac822b13f402085a50b32166c05689f10832104420e8401014a0594032815b25da06044ab87890d361a242b08a7f022a241c5478a7514d629c46bf8d24951f1d2c495892917862a949b7925914aa28145158c8f1475059603590c502c927c620884fd224a38143778a9f26922c1422393a28e4317542e98be90029010605280ad0802107420883eb00821c8453f85d50ba638fc37b807f276e1a6c480874b132324ac5e18b871aaa496451c899114d9240653a8a3f14d629e45388a8f1c5d1c8653f85d50ba642442c890ff1aea026c293cbcb003e1a744d44041814a173c056841107d6107453f85d50ba6100427e85a5239e1c847408aed120e0d3c55c852f08b601043c686f713e21e1c04d8d2706fe34aa020c5a509fa100420e8a7f157214bc22d834f08321044293806b15421e249db837f05660adc4808041003e01fc1378d2a9573030488493ed27d21e2434d8ab88a4f104420e84010a4e116c617490794fa234c0208915120e0da41a08381075a45a2617ca7f069e30bc53a8a3f14d629c448a8a2f276e0ebc34d8d25a63a2f0c7174c2f8e9624a45528c2f256644d46878ad322f130be3a58929154a24ac5e281d300fe0a2c9db86990d3616540c8837f062a07d4617904526de26a49b34aed814a173c0568721239e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xebc1928327279218ac399c97507020c5418b8f632026027c213867d14a5169e01d8577005616ec2e782bf212204643b8874b1252302c49987c91dce162449a87c7154a24ac5e28b51173e169c397c42b085247bc7b2838121720c5c7b187219f821f7a2d3c74b12661f242dd8f5f1252302c7b2892b16a22e7c49a87c7154a2f1415f8a2b075e0c9407a80f70b3300ec1c091db205a448463f8f768b2b15dc01585bb0b9e0afc84881190ee21d2c4948c0b12661f247738589126a1f1c552893115ca24ac5e293ad206a429452a897513560ebc9b48325064e3d7c116858b875e0e0418a83171ec6476c04f8f770f521b543174589a65225b44d18a3b146a28842a08543085603d407b89d1152617c4443926087d742442e7802b02fa04645258a49150200ac2dd82bf0b9e290c8488a330e9624ac494893507d62f1460587c713ae25c41c08c69062e3d8c0fa8fc113a207fc0fb8a471422115633e8f8e87d724d43e38929181624c4572892b1486275c4b885bb2112150436a873f0e82115431a41ef934e275c4b88a2327561d4c4948aa518160c94193822d01ea03dc4e890890a821b5427891ee82fb00ac2e790910b7605f42e8858914b2293451f8a7909ce34d44a281ef07d516262c584230ba242442e785bb0b121646120874e8b171bdc74745898ba21bdc848802b149e28cc1c3876b128e1a6c34982db186905f601585cf212217542e985bb02fa1e9c66782e1160a44348e486470d36108c2c4874b14b2293451f8a7909ce15041c38e290ef516264958241170e293c8c98a3282fb00ac0be8a4d0b9e29642738a75212228fc37b85bb0b12091c32290fb084629ac2a38a1d1586254a2c4c02b149a173c52c84e7212228fc2dd8a2f07d621dc2c48547143916268488527147d151e33886f28a4f0ebc81643eb98162a9452c8a2f0a820ebc211839f983e47220bec74f073e00ac2e786f7212216ec4948aa5181605f451e93ad08464724804821b27862e4a0bec929181600ac2e785d50ba616ec1f586470cb64b8c379817d0846150450943eb8b9e1bdc84883eb146a151c51282470a4d151e2e78929154a0ebc192821b0a4f18fc87d8a53047b19c411e445798e60e0c81e43eb9252302c37b90910b7640d421191c920124f0410d82db0d261ae44948aa5126220d44958bc507d636d4514895314190fae5078ec722bd0e7e0158a4b0056115c8488a330e9624a455283eb08460e7a22bc6470cb61bcc50843eb8dee4724804821b14464eac192439f8056424451985cf1486269c4b886f70b760e7c9b8863f0d26091c34d86b9144602ec523439f80561bdc84883eb048e0e7a1f5c929154a00ac5198a2327560c9410d839fa1f60d3633881fc817724a4605854109e21d042a389330f922a944958bc30c0e02eca2b889308150bf650f8a0b02ca28c217dcf5f1fa647e2173ca332276293a120c92b12522e1c605903528fd08f652c8edf142508ee51f9329146a08d65b9854083fb29345198a471dbe28420afc4f3268a49ba09dc42901ee03d494c89d10d4207f465040bb875e03d4192925b001502b655991a70bbd029627388af28722112020c967216d00ae0af925100821b7c2d38c511ece50bc056802b014a396427e8235047601f409d80bb0ac204342ac413b8f3a0eb40d783c91d8204ec1cf40bb8f3a0eb40d783c91d8204ec5db874f125624d405d8b870f8e5124607947301de1dac510413b8ade036409d423b814a0104173802b015a057c11a8e590dbe49442d38c5104763d9ca088ea88477137c23f93fc846b010436f943a82bf13f454f80ad0056010436f93a91cb22f2c0528ea90b36050c3a7892b10d2057c8f88d7f17e1057e27e8a9f014a02b401580410dbe4ea47548e5917960e5c732921d002a38cc3a7892b178a0c5c060831503ea00f402d82e724ba166c94a934302b6057c3ce85991fa102b6020941b015a169c48040bb925624a45c38aa5064e499c51840ada122020c27e802b0b364cdc05d904b015902ee27e802b0b36050c90e80410dbe1fbc84880831cb2029451f8a79145e1dac1d78527069902b605d80a50082396427e802b0b36487436f87ef05ce0454848841d0802020c99b8143283613f4293852f0e9e02b4495892902b22f0c552807f26de50cc34d9259282d04560418087160a381205dd091010613f4015872e815b314403582fb1d3d00ae02080ad005649442c48eaa815b02ec0568411083a100405280411cb217542e985cf0b760b9c36f8d7524ba004c5e58015256647c404d8bad12e621d401988c90ed61d3c2f489a9168e24ac5d786a70d5207fc11e88ae8057010405282e728361b7c015811525da010436f941b014a0b9c01581151876396405d83a7015a104420e85d50ba6173c0e9834f12ae0fac03f943313061a6c34c8595032203049f693e90bd208ec6d682fd046a115c13b423b8476090208acc5100d60bec399402b8f22010472c80bb074e02b4208841d0baa174c36f80a5022a149c0e9802b0b16255c48a83eb2866260c9f3869b048100ae2ea8041015a104429381d31cb202ec1d381150f2210742e780a505ce1b7c27e858b12ae0fac03f8a7d0055162e020941b1201149e93192ed288601fa08ad41b0e560beca19806b00fe4bb40e98956817702b4208841d080217542e985cf0b76) (ReplayFast.packedGroup 6 0xf1c1d682bf0aee0b1c04e8383145a28844cf8969139e28a454986550e961476495893516a21f1c75c847ba3360bf21c1c5c30b8a139c3a7892b125224d45a88869154a302c3e38b9f212e466ca0c87d715261f74406814f05e20c9414a831b18c90a561c183d5052a0d6218dc74f12562f145a880551f32076463442fda83241dc559838307a90bc63a789350f8e24c46b0892b16a228f451c86551d723e7c55991f50d423282163c0870df60b8487d84e7078e0eb431082bf010601fc3228b0503ae108c323917f233e1d2c01b8c27125624d45a887c7058e28844e78a2927de2a4c75c911f07062aca163c74b126a1f1c4948aa5126220d44958b51006e03d4077919b283201d43f0882d0f9e011c192823305e23e62120c01b0482191214cc0bb014a44ac1708299202244ac1e38a2f27c228fc6bc8a7509ce150446387c70a8e149c50e42998e9e24a460590112069091e915877d2715090628483f91d7502ee052912b078e0b7417083ad1af21bec9f0862100560afc52689d7134e28cc5258a2321f6291c3a786550d8e02ec49589290b8a170c5e18aa50fc201d419288291212496c11986db223502ee4d389710caa2a143639011017508563e782f52841029601585d30baa0294493805b0026005402182152392087210ac5d50ba6029400a89270026232443a80330b9e4acc01588110b7635d4120809b048e04ee0158811013600540098043119221d401984e7007a1d3c56e892b126224a44998b5115ca302c3e48cb11eca40d47e08f5f0bbe3f4c200904328ae10ac26a84650c8e085400f813b1daa10341158f24848f1efc8f880ad97da1d3c1c0892b125224cc49a90d321722d445e28c0b0f921f1c18b8f65206a032c21587df01f20ec43fa91db015904ee07a842b085203dc54b8a8312622b944958b510c9e139c2f48eb902761b5c9214241814a174c2ea8015124e004c23d417d80b64722052c0a502fa00ac10e86f7048e48f20bec241014a00ac10e81ad02fa333c3cf831b21220afc2ea85d30b9e16ec14c82c705fa51fc5128a571426109e1c3860285fb0a6401585bb0b9e174c2ea82bf2122029410e817d0636333c3cf8241058e00ac10e81ad1a6a252c4a78d93181a1f2465885df0802135481b923085f700dc3ef42c79346274c51e8a35058e108c81a88bf181a2d445c388db1ef20bea163c66d25c50a6612080a5005608740d6817d199e1e7c18d90910b9e16ec53b8a5b148228c450f83af0532108c81a88c70f8e40b214cc02b043a17542e9935b25c50906052802b043a06b40be8ccf0f3e0c6c37b90911466292c5278a110482091c31f86611362291a120c02b014a08740be8ccf0636292c0d68a11212228cc3cf8a4f070e1bdc51193ab058e25220d6c66f0de505f6015821d0baa174c9c3416589ce24ac49488af181617c481a8ccd1ec9029601585cf02fa02948488119058200ac2e7817d212204643a7802b0b76173c15f909102fa0464052851d042a15dc0ef831f02ca4ae414c892b125224cc49a8241170e302c3e487c70076108c2158f65035a194c69a831f1b420bf20d6c0e5035a3b9c2d3831f057e36847b187de85331d3c67389d3134624ac494893304822d4460587c90856328c7b28fd30e4105962bb802b0b76173c848811903be292414c864b0ca6291c50886b102ca4a744fe84d50e9e073c9644299805642445198d69149d077e0ef829905832d94a3f42998dfa0afc14c92b90b2200ec21584290e9e24ac494893316a22e1c55287c9173e3b9c21342999346274c51d874f125624cc1208b510f9210ac6588fd30bbe1ef4a2b88ac83bf290c5278a3314460e1c3b593ab0e9e50144958929126a2e1c4348aa518161f1c14c835b06ba0c940ef8fb90581147615f87a718764ae40f7851d0c9e27ac4dd898514ae28f451693c314ee33943b58cd88a3b1d2c4958929126609045a88b87154a1f2401d947f085610a45cf8ee705f6109e8f783eb9a6a28c217dcb9f147a29047af8cb11fa6177ca2b903d05f61a943bd41ef9486292c54081ef146502962e890910b9e00ac0be8119014a191c53f86b91f1e4f3c0fa8ac11ff608ee1bf8b74814b0fac0be80a50b2a00ac2dd90910b9e04643a589330f923b9c49a87c712622b944958bc517860afc213803b0a3a29544ba823b14ad1476211803b078e0c7c3a589330f923b9c49a87c71252302c15f8f6501ca06b428e842b0b4e0e047b190b90fbd169e273874b1252302c04e8fc100fe017c20089428a3b1d2c4948c0b1eca039401d831f126a1f1c4988d61057e29bc1c08f8d1ec642dc5028fc116de1f7c50c84d9097643b2213c74b12661f2477389350f8e24a4605893115ca24ac5e28bc3275a40d452a8975135608ee7af838118d23d8c85b81f5019608ec52986b91f1e3f1c30e423b8bd2109a052c02b0b9e05f41f58595187632ac2dd909102321d2c49987c91dce24a4605892b0ee20afc2bb9329134628ec51a823b0a8610ac07281ad0a3a28e42f480a48a3b1ae428e901511a516562ca8577005616ec2e782bf212204643b8874b1252302c49987c91dce162455285a7130a295c5378a2d278610ac214926e8b4f00ec2bb802b0b76173c15f909102321dc43a58929181624cc3e48ee70b1224d43e38aa512622b944958bc51786169c52a8a251ebe)) (q (ReplayFast.packedGroup 6 0x287205dc0a5005602ec10e866d022902ee0ef80a508ae0f1c09a802b03be29e405280bb08ae0f0c51f8d3512a21f1c4a28b391296217c1c3876b05ca22d452c8795075a140c0418a2f06ba3a4c0a18a090b36448c12387b7188202a41418a1d0ad2012c786846b0e5250ca22bc7990f3a1bb43d341df814a0b1c05d813514b21bdc6f981df0d7244320efc0bb026a29640529091147e28bc1d78503005629340ef84570aad077e0528591026a02ec52c9091147e28bc1d781df14fe02a453585030056108c2c4855901ca05146cc83a908d601142c58a1d009628240e78c848b1729c45178283044e21845728be08b13424409a80bb14b228fc51783af0056293422bc56905af3e4450441df8dee37cc1709254826b077c37b80bb212204d41608df30f6e1d3c4958b87014a424409a86f703be02ec1608df30f2a091c95c84571a6a24a4552892b17861bdc6f98795048e02a416b82e1075a140c3f78a3114da29ec2f4864b064e03945a08559089e112c139929d03ea501a22bc92b014a1bdc6f982710f2a091c95c86fd12da268c4e98a411472192c8b6427180561b1a123c1150e4e44320efc0a50dee22d409ad091014a164437b87ef03be02a42c48a7f08ae140c6f983ad05c20b5c29f8135145a1d2c4948aa5064e03942ac8569265d04d630180a52122164437b87ef03be02a42c48a7f08ae37cc1d682e105ae14fc2818247014a1bdc6f982dd05ae0b841d68503015216243f78083010e075c9db922b0d3605b43a3874d125624a449a8bc5154a1f1c09a874d12562f1459a89350f8e24a4552893115ca2f0ca0c8271133e28a41c0918d1f3509c6a0c82bf26d20c94193803901ca2d04211858a826b07ac515936726620c9c94d827101ca04d42ac4603814a42442c886f70fde077c054858914fe115c6f982e105ae140c51d8a390bd2091c51c8083010e4edc34d8ca10e8e07d4763929b04e2012c1a7453f8a0600ac0548a4914461d347f7892914222a9419380e5168215642b4844f1b11115e052859103be4244054858914fe00ac37b87ef0176290c52b8a35144a294c52a874b075e24ac4988929126a2f0c5e28ae5154a1f1c193845726760294848859101761bdc01581df0152162453f8a4314ae28d43f78a2514a629543a5892b17862f144988ae5126a1f1c1d78929154a0c9c22b8247848e14fa2cac3a91b32149c82a8460848f1bdc3ce879505ba091c886453f81064ef403f4457875e3fbc50985e91356276c15f8083010e260c915816d0e65077e05285910dee1fbc84880bb2256045417082dd0c8a48ac349816d0d3610e432382bf12ea26ac52b8a35144a1d2c3388931126a284c6b087c712920bd422b8d32817700ac29b853f0176424408c40bb8a7e00ac05d80a5212202a40ef86c70c061d3c4958b51194e32c214ccfe30529077e29f80a5212214dc01580bb057e15dc36d85950dfa1bb43f781df25721bfc14c864b1f9a28e214cc74b12562e1c9be874b12562d4465884091946139c4948c0b212e17142e18b9f12661f24552893115ca2e1c69a911713a62884a0687bd0192229414c944e8dff27cc4c689c3148229b451885c30b8a192c37f85468b2b1b6c29f80a5212202ec15f8a7f0e9624ac5a88b87173e355437b87ef0b2a4f4c88f943109ce1d2c4948c0b212e24cc3e4893115ca24ac5c38bc30bd24ffc5948387222e3f4c4e98ab48b2b139c53f874b1252302c84b892b170e35544988ae514ee27cc5208a6d146217a42e98b29152624ac5a88b9f0b291b6e848802b01761b1e5278fcd1465180e05d80a51d1117563a5892b16a22e7c88f8c65054a0a8465045d38b8a2e6a29fc0bb014a3ea489582e1186902ee052859101750a662e285e909ce14fc07a863508e62a5a05dc0bb014a424405482990b13020c04386f70d72393c9db93cf25764f7499d8cc685330a6405d85370056424408c84e7057e02942bb8a7f0e9624ac4948b51154a302c5cf90970dee1fbc2c489eb14de28f45168db50ba209042a045898aee0afc015853701760a6484880a5023229fc37b87ef0ee216222e8c5c3075e47bc00383828b9f14dc2d34473880e11ca23dcb9f08f62a4a2c4c74b12562d445cf89350f8e24cc3e4892918162a945e285990b12173c04789cf18da274a2e7c5c30b8a139c3a589291816425c4958b51173e14dc03a85a715261d2c49a87c712522a944988d6112562f147ae8c6923c647d45148f77045a36d22d3c8452281162627390970a6e3b9c2a0872f0b11166627389e7147628ac1d78db5239a0e047ae905f070616642a04595875e147214cc0a5053216463768aee853300ac84880bb014a02a45268a81053200ac5198f8f03ea514a2a3c753126224a45728aa5242e47ba14cc02b149a02ec54090911466029405482990b86275c4d38a4912e214dc043874b12521bdc55287ef144627d49d591ef22060f7c221804b0a4e1e7416e86988a4f366497b4299a12202ec0158a49149a14dc15f80a5053207bc163c6f70fdd0a660528d42848310a4215815f15d2150a05dc6fb014a44ac170808327c2090405d8d7905320b1c51f8a750b86171415f89bf13de2a4c04386fb05c243ec5358989075a020c582864722fe287417a8ebd10f2243c1ed81770bba421417e451d89ce1472163c5c30b8a1bec17090fb09ce) (ReplayFast.packedGroup 6 0x7bc288893f0a4d07be34c82af235d025670286ef079202520efc0a51a8604ec01580bb03de1b4c37780a9052a1ae47c7861705da100487e84130e9e1a5c0ef892b1262064c5a88ae51962288c5248a811bfe0c6a14ac0a51a8607bc3778a7f017600ac09d82f1065a1d2c4948c0b12622b9405486d30aee0a544e78a2b145a28848bc8a290b12490c0c985e90c5e108c1b283b1058624d43e386a109ce24ac5a88eb90bd224c457292171252302c2c48b9f0a3a466c94c8fa519450d9605284e7069a1d2c4958b5114523ae40c98a2d139e2e7c19689350f8e2a4c3f087dd105217541b2802b141a08c42ca81d700fa46eca1b436585ea446c1ee86a1039a2aca1a6cd6312850a563b8874b12562d445cf834d09ce24a460585d3126a1f1c5528bc5075e36d4a0c845706ca08a414a43658b3229ba1a6c4e70e9624a460585d3154a24c457289d31476162490b83651a9d0bc6015874b12622b9437786d312e2275c4d38a33144629245238dd30c5e10ac2a341ef827602ec0528473224607bc17880a90886144409d80a50152139c05d83cb224e14b40c983ad1a8600ac53f874b065a24ac4988929126a2d4441a8c0b0f8e0d344e78a2b145a288451485891d7216542938a0d008a11ec17a822504b90d362bb802b027602946a18a7f01760f2c893874b12562d445cf89350f8e24a46058aa5126220d419680a90a5a064c1d68771233650641a6832508ae02ec1e5819314de2d445cf8bc50aee0a541148598869b29fc2738a3b147a28e42c48eb920ee16542938a0f008a089c12e42f1827602ec17886b90a223f1c36542f183de139c0528473017604ec1e583ad1a860bc45168a21145219543a5892b125224d45a88c0b0f8e3ae41a6863d084640d42e189cf12d2267c0c98383a33641dc96b434d83de02946a1813b08e60eb405d83cb05e228b451486550e9624d43e383ad0ce204ec51080a51a862d3a178c74f12522a946b2874f126a1f1c4948c0b154a24c46b080a51a8615dc32382f11b6a0c9c10d80f50c8a108c81a86710706387c1118e3907b6286c2ee871485e31d3c4948aa5032615dc1cf84e70e9e24ac5a88a391d7228f432389350f8e50644948c0b0b22466c5cf8931106a108c81a85450ce2170c07780f5141e41dc1c182f104461f3468241ef814a11cc05d813b0796449c296846d0326448c1d68d43005625c44eb89a71466288c1a680a9088629245408753125624a45528db5064e440c117822d01ea07bc4e885c30a76151c57486291026100485685948a5b4cf459785a0869b0d3423cc6b90e4a3f1c288434d8056288c519874f12522a946da821b069a18fa239c0a50f39115e3a58929181616244958b51173e2a941b283250a8e08bc31685d120690cd6763833486cb0ebc1da80750b9d0a565a88b9f13ce28ec515938514ce2d448cd886909ce3ae482c832701ea1ed42c5880d029e0a5218dc46d12e2275c5248a331502288c1d78753125624a4552832522060c9c11780f503de27442e1853b15d617bc40984011e0216520efcd0f22f247c44088013002a026c273801f10ea00cc464874f0c9e24ac494893516a22a9460587c7233636d419385890ba608bc07a85470636115a09dc0bb014a00ac09d816108e650f20b0c30506ca3aa209dc0bb014a00ac0b081df0276189c239c6f508fe2c2c9a6934f0b4210840ad852c83bf0c7c1e091cb1e721efa09dc161014a04ec37a847f116a2c2c9a68612827711cc1e283ad02c2029405d862522f2004c00b8015013621d401988c90e9e04ec49889290b862b945528479116a077c369864f0e6511e61e28bcb005641ec3a7892b09ce2b740098015002e232401986fd229111ce0b080a502df1e743e1879882c302ec0528161060a05bc9598365878a16a2182c6f50fbe1e520b0c31f07820c1c8e58e4326361efc560847902c216720b7c0a506ca0c140b7878f0b510c161b286f50da60c140528d430ee202ec31283530aee29fc3a5832d125624c44948ae5181611cc1e287ef013511ce0528771017618941a985770f321c843f78e5702c2346403e850b08e51fbe90b8b51173e139c8bc8013002e00545d685890ba623242f49243045e2a5c549888721851c8604d8e5702c23464946807d08e75004486946086cb0294239879d0d720d9434994291ff511ce0528721060a350c05d862514fe1d2c4958b51173e24a46058aa512660cb4273877106a615dc3ce8795075a1fbc3ef8f0f22f24d040098017115a17a475c8589119221146a788a3085211ca3efc47f16164d343ef48ad89ce3c3c437c5e9102d1fbe3908625013611fc585928d0fbf4d3ca00877d05121a52182c0bb014a00ac3ef86f520f6204472b81611a3201f41828ad68fbf029405d802b0e421e743ca881108fe2c2c9a6934f0b421df443746259c0a1bbc1e28795012a11fc9b093eb0c49162e3ea8c650f62162c07a90ce8e732e2464a4733a42e353a0bbc1771ef5162621585888e5f42745cf87110e1e469c83b4721878a1e7237fc22f24851b6e1e4933925d24d4217ec17705f9180e90c823f0b364b84586459b847e4be22c8c03b006e47844d5458b8fba1eac07a892e8b13170c81a4457875e139c71c8fad08f50cb601d8037233e26aa123d0c11451077e1e293410659044e09a8a75022629a209ace77216a))) (q (q (ReplayFast.packedGroup 6 0x2d04160802b0e9e2e9449a87c712522a944988ae51a8629fc21183ad0326275c4d38a33144629245258a4702aa14fc4fe8e390daa503c17482fd1525043605280bb0042010409d80a90a0604646f9879903fa0be47c786171a060b04209841b03d64bc42e68fbd1b0a16ac08681d485f300846f986d3014a04ec6a180bb0a0604640158a7f05f204445a084230e9624ac498893316a22f145728bbb02aa10c416092f106760d041a8821b04a618dc4c38a6685f304ec0528d4314fe00ac01085030176010408c82f916f20394083874d125224cc49a8aa517761f1c77081df191a2f9a0efd3ab03bd0be609d80a51a8629fc01580211be61b4c05d80410a06046421182c10e9a24c449a8ae50f8e0bc614a81548583041c7b94295852a0a646a685e9048e4a4a14cd38526610a5651c8b4b147507f6344902e82ab29245f18a468277029405d80210a06046470281b908722d0208cc01315e9010628194010d820a241d08ff7155e01046fc8fbc80830f149a080171f790086015813b00820464377815508fe4fac34c85210041055609d80a50056010408c8e05075a1bbc3ca8a3f01760254517815514f21e9c670866910ba30820aac0951c0a0eb43778a3f005629346a18a75052a28bc52c84e703fa055214ac47914d507f61c08bc5062e27bc4df80ac82ab217443c8db5205a086c75a8a1c815b2d445e28cf10a25010609d802b014a15dc05681550dea1e543d386e103fa397c34d83d90e9e24ac5c3947f0082464c51c87391a79010652789f3131a270c5398a41008229b211ec47f0dea3db42d081591c8d010664a8929181624c4572892b178a2d445e189330bd2192c273838118d24dec02041fd88fe2c1c9f58e850a4218fa0aac0a501760554056813b02de4ce41e4941082ab055401580ad027602942bb82c10d8e07f405492b9052a08f452042958e9e24ac5a88b87184907f609d80ad02aa02ec05286ef0f2a1e9c32f82f882ab029405d8155012a02b409d816f22464ce41e48bcb0026026c5d687392855055601580ad027615dc0aa81fc84f31b5c37f41fd85824ae436381fd047b139c3a7892b125224d45a88b8710d22a9460587c7173e0fac2c885890ba60ebc6da941923360c9c117822d152603d440482991f3107f627389a313a6290451c874f0c9617a456e892b261a45220aac0ad0276029470286ef0f2a0eb43d386690c7e086c3a7892b12522e1c5529173064a499a0a2c1ed049102b605681450d72397a0a2c0a5027602b437a879d1092350c015823d015229fc0aa8145146a295c5298a550bd2404a0a2c02b065a02946a187710aee07f43a5892b16a22e7c49a87c71252302c4988ae5178a2f0c49980a50dea1e741d684ab1a8615dc0a2827913d629a41c085e920320104634427989561bd43ce83ad0e9624ac5a889350f8e2e7c4348bc50aee40641c08c691ec64b5c8ed9419216e0bbc0658f771526076c404814f06b105165cf84e713ce29bc0a28a6683fb1d2c4958b51173e139c5e189d3147628f451c8eb926be40643ec85a682ab28cc53f874b126a1f1c1d681fd02aa077c96b81f506860ba40258278847b02b437a80a5027611fc3ce884927d61a648d78437193d077e6d289fc815b02946a1813b017602b451a8a5703be02540548a55150624ac5e2823d015a029405d81df012a295409d80a9146a294c2f4802b1486350c8098a5683bf02b409d8a35014a28940ef874f125624a45e28aa51b6a086c0f780a9047b3c8c7c741ef8dde43ea0efc0ad14a6029409d8a250056350c52b86550e9624a455281df14aa17a40548a352026290a0efca350dde36d410d823d0c7d02b60528d43027602ec0ef8095015202b435c8f8f202a185c0fa841303de0a543278653003e083450d42958056350c04a80a91f1e07d40aa86b90c2e100491641ef9db628ea0aaca3314964fd452440ad8276077c0f786d3014a02ec04a8d4314fe1d2c4958931125224d45a88d6118161f1c14a84e7065a2e7c05683ad0db60f2484e91f101362eb42c481459d723d8c1c140ad814a350c05d81df012a29fc3a5892b16a20a545cf832d12622b945e2813b03de1b4c05482f1069a110c1b281451472278c6a18a6903261d2c4948c0b0b1224c457286d3242e24ac5a88b9f126a1f1c49987c91ac22f1418f81550d120c6c0eb8a7d0b1a165c3c4837f203231a4056812d0e5e47d4082939d037e0704922415582aa16842ce850b06c201f20a2d2f10da6350c015924304364b741a0807d020a15d40a28d99075211820a2c14506c247721b2c0bb014a00ac7198013002a164c49f85271d750d363a58929181616244988ae5242e139c49987c912562f145a8921d002e0d3456081930846328ca0582930a8a18bc31b809f0bd2273451c87a918d10bc605280bb012a28ec1788a668637405403e415582aa4bcc550869685e3279c65884a518d10a5601580a51a8602ec0ef809514fe1d2c49a87c712662eec4988ae51ac224ac4348bc5027607bc36980a9149620445248a470792490c6e98f53043618bc211829525e20d0407281050aea27f48db8b30852b1e640158d43149628cc4eb89710a1248742408ac10efa168434b8293028609ec176892303fa0ccc1c089fd06b23e5463890d719cd07be05280bb012a02a46a1802b0f3a448c99c83c90886) (ReplayFast.packedGroup 6 0x4d5446941ab802a005c00980431c661574720850313c216ec01e87610f3e2f2c0d585e10382073c09f913483571da46a340e3802a005c00980430b9a00f407187570939038e00a80170026010c719855d1c8212a448f85bb09ca038c8948c332269038e18f8015002e004c0218e330aba173400f8e410a0612a42dd8745007a505417a860112360d2c0718139038222040d540e381c606340c58786835707040e881ab18da0f6c0c3910711a5180600a8013002e173400f8e410eba191c28189e10952247c43a80330ed20bd40fe8c0f072e0eb41db83b512962534423879710a6358406986d3211517366d892810b9a45e49598015002e004c48f84e724fe15cc89a802113c2176e2de8cde8bab30dc10e45d18ce62fd22e6c013002a005c2e684a90b9f0d9460d44a98ac612a22e6c015002e004c48f8c3f226a005c00a80130f4648e446983811b6222e495944a989f639020e2c473083a071403380690d9a0ea430e867d042507160e28081083a138c01084830d7218742548c4a838b020403e807f083a1734959801f119221d401985a51b8616b44f08293212a1b3ca2c897f0b7a191c33c861d013615bc75481f5226a35b43a988db125624c449485e10396177c5e28ae51816071426d8cc30e4640f4632842904561eaa2e6d0530ac216b44bf45cb92661f242ef85e11256229c3848a9309b6202444f8ecd0b7311c42be45ab80ca0a2491545a998e61f1491f83dc8b4f13ec8ca45a1a20a1da45f2459d8aaa06ec97145999d5e225a2cbd2331d4516561a28e6c8b2700844ef4425970e2d443b484e911a21dcc28982a502f212446328057112624142c98425115d164e003917c8a8f1da42a3458d8b7a151e0108a2682e707340b983dc8a770084182c53b060a290a29fce7114a114ee1828de08a5b33544ff45279a5204a228ec3972365144687b8cf906ed12963cf87e488ff08347c74285861a0a1223dc7850f0e1b046e144798d3e4902239c6c31ab5115e1f0842c884b2c6435544218cde1d7a1f5c1bb06c90f66219841308c90ea60358b911bb10e7e3a283fe8707296c6118a6486cb00842ed434f894e16ca1a6c3050a290c6e3a58a78860b13a42738a5085fb252c6c993068237006c08d42eb85d60ec484142f189de337a173c22715fa334216bc34923850a5693d919484e308cc413882d18fa01d427885c3084a150211ec1f11cd61a4c24d869883fb0e5c17a91d707a907ae1cb9265037f008451b419f89de46f20cbc78d0f1e06fa0adc5570ab6175c2ec80b7007e38cc37b8e6a82b306640cb83268283005c67540bb9c0618c2052c4d51a6502561e087988083067c104402b8dda4d92010c02b014a02ec010821d0dde056477f8141012a01042818a98828300ac21b821c808300840ac802b043a19843778243014a381431f80bb03d609240f3861b080207b43498f590d3618043a3928f0b1a13941e581af224e086c1d6814100820e9c0c880c103fa056c28c8a330ed602a20fec3ad14ee28c450f82f517d624e20f5c02b00420874377815904860294702912301760f2c330863f04360eb402090f9047251f421092db0a421a4c34d82e709ce2edc0ad8aab064a44f442e415b9162364c552894b27b105660158021048602ec052821d1c0a1bbc020814102b20f2c89183ad0cda18fc10d815b28fa08e40f686930d36090c902903f0116214c42f9353064a39ca0eac9ad1465056e2108ef71fbd05667028095079211fc72e8ca9134904ee86383248153293c5198a23149628441c391830e3901060158021043a029455e402180420294054815b0082140c01580850dea11fc5ca8a9f1eda05642dc8ca90d21010602080a901760294754813b0176010475480a914f2056c51f80210a0602945178d3512a20b043e38e93141102a60ad8021015211fc0ea40a982b6010401085030176029475481eb022202541e48b410ab202a46f9879903fa08f42228616847b0f246f986d302222d042118a711a8628fc0158a4d0a0629ac53f85e9058210c450492f1025e086c1c080d124d618ca0f5ca2f147e0ebc754802b149a140c16082d682c321a47fc415b808202ec052816102b60bc4a1e415b82c2010401080bb005650f437a847f172a472c72d8b0b02b6058c1b882711229058602080bb014a0582020c0210a06029402081eb052a489c11e88b485f3293c5258a91148d0a560f58041014a0a54178c6f50dc222d214ac1eb0082008401586f508fe2e548e58e5b1616056c0b18371010209c66288aae83d7010401080a508fe0c140eac435243505561938a2282770f240b74041814a02ec0108503023201048c5816f075a0b04138874f125624d45a88b870f8e51248bd8c0f0e7e2d6a086c239229d010605280bb0042140c08c8041027602a408681b921b62d042ac8ac1088a425405280210a0602ec08c8041021a04ec0dc8b410582108c1e48d43005629fc3a78931126a2b943e381550da60bc20aac021014a140c05d8119021a06e42ac804102762d0416083c90056350c22790db15821b041498423075a02a40c985370aee3d9c12881550e9e24cc5d289350f8e1f244948aa512622b9441a8a7f069e45749988295255a1b5436b940b066a37ac2f494030f7a23542e585df0e0a05da0aac021014a140c05d8119021a06e41e480410276)) (q (ReplayFast.packedGroup 6 0x71200fc015002e004c021805b003e2eb4966809b0176005c00a8013014a3aa43a789350f8e24ac5e291db10d200844f082530066038c277803d0f7e234c105876d07023fe4457831701421ea201ec929154a02ec192822d045e0c9c6058017002a004c01089e1119221d48e680f513a21c8a00fc0a51d52007c28f8bca803f029475485f5002a005c00980bb0042278412988c9007a21d4019805b0232007c0d4874b125624c44948935178635845528c0b0f8e04dc0a087890d360ae40a8826f01c616f48f58723033644d41a19179064a465c8e680f524b60904138419b817600844f08017002a004c6d2819f0f7e234a071c015002e004c071891f008638cc59192b282a30ad41814141802e005400980a51d52046400f81a90e9624d43e3892b178a02ec1bf831707ae03040a08c99226905060e08017002a004c071891f1c66117a09bc015002e004c071891f1b8602947548119003e06a43a589350f8e24ac4348bc5017600844f0813702821df40a888d30eda38d20a8c017002a004c01080e3123e16b424193171b85050609b8017002a004c071891f0b5e391209bc017002a004c0528ea901c6247c2d781d11b86046400f81a90e9624d43e3892b178a02ec01e8e3300b60dfc3c083a128aa0c5c64c80c1226a0d0c09c83cb0aca0d943cc4119802a005c00980e3123e17d401e805b0f422ea4925930b1b860acc83140e38042278427480a51d5202ec00b80150026232443a8033026e038c3df88d30eda0e0456e874f01a624ac49a8b51178a229c45787c70a26082c8ed857b07ce0774244939c81c7005c009801501c6234c01089e10eda0294754813709d202ec464887500661d3c495892916a22e1c45388af154a144c9d7857f0af6363c1f3832508da122404d81e10bd23bb45d682930d7247ea071c0a51d5200844f084e90176005400b80130086232443a803300b6038c3b4891b2392050404d801f150606a456e8f75125624a449a8c0101a62f1455287c708020c948ed822d22862eb435c815081c7029475480e319722f2a071c0e3014a3aa409b802113c213a405d8017002a004c46488750066184c7ad8141003e2a0c0d4892b126a300445388af0f8e15ec1f385f123b6122408c939c82831e8436f80210d661e5c6218c9b06c6495a09bc02113c213a40528ea90176005c00a8013007a38cc0a0891d0f7e234c1c090b915ba1d3c89a80c1126a0d0c3e38efd026d050600a8017002600844f084e9014a3aa405d88c910ea2b743a7892b12522d4455285130282234c3b68c8d064a069404f88af1b1e0f9c04d85bf152d05060528ea90e9e24d43e38929154a24ac5e2802113c213a456e80bb06a606841eb83d502ea066c1b48d4b0042278405d8017002a004c4648875006612e40a08c651c3e1f7225cc0210b7e27821b4c0a51d521d3c49a87c701760f5417483d7033600844f084e915ba05d44948aa512562f145a88015002e004c02188c9007a21d4019805b0e7a0c941938e1f013e472404d822d23b60c547cc81f5097212f413986471a9906860528ea90e9e24a4552892b16a200844f084e915ba005400b80130176010c46488750066016c0bc8393064a0c9c0d2809f2392026c117822d0b7e3e620a0c4e916a2144c45384030912160c82380a10342202c40487b1152608a4192411995ba05e43a7892b16a2144c4948aa5119221d40198c65064a3dd445781e107ce1eaa05dc02113c2029475480bb17961da465c40bb81764acc0528ea9002a005c00980431c66050448f820f16fe046487391348283029475483690f7e0eb43a789350f8e24cc3e4892b178a005c00a801310ea00cc7ad85cd079e0f342f085e70b7616a48f981408b9b00844f084e9014a3aa43a7892b16a2144c2008515178a005c00a8013119200cc18a80ad03ea3d1c5d64369814a0eb47548e33002e005402d801311a60da468740bb802a005c00985cd123600844f08537075a02947548043119221d402d860111a61efc1da83b70c4e1cf48e4809b0e9e24c44948ae5154a302c32f801f03520d9439185bd048202ea32fc7a10dbe0d943cd462781c61efc00b801500260294754802113c213bc464887500661d3c4958929115e2a9460585ef0be22c9c5498c7d0c4b03d49e34613814a2d9c7544601802e005400980a51d52173448d83ad1c66016c9c6836987020cfc1a0834306d24c522e6c0a51d52147e3a7892b170e00844af89e0895313a47a041a9814a3aa400a80170026010c02d86470c9e190c04d41618eda05240e183b30b9203b40b081a8835731ac31b40a5814a038e6c7809a814b173400a80170026010c01e80a503561272052c1ab002e0054009867911ca17a434294150c8e029401080e306ca173400f84a912361e7c3cc83ad0c02184c620851f0b5e39141bf82f507aa3cc443c4613802a004c00b85cd22a6007a300c043007a25fc23186bf1b2912a600b8015002623944f0801f008600f43b4914717ee37bc86a40a5804227840718365002a004c00b85cd003e010c01e86d315e62f2c3b481ab093a191c33c868511ca451ca0a85e91c0e43544a684011ac2029423141ab8042005c00a801301c64acc4f085bd09de15cc2b691351866247a071c567002a005c00984a9123e010c7198e410aba1d140d580e3123a27743df88df075a) (ReplayFast.packedGroup 6 0x370c36791a095d70dfc49c42e185c2093a56bc013020e1572566c673166d2b0e8ea8a9c8a9b219c584854d23852af69108c0e9573369481689f6956b175c8144aad937a303a54fca0b16b6293a547c39713eb347c607488190ce260c44049f1825e279e37a86f70025273699c8441193d26d65ae883688ff19ec306847f135b141400e801b1bce159c21883450aae156c0dd8df688ff1c2423f89ad094a0acc10e867b0c1a379c2b386b91f1e185c1348c4b083646244ad47318f3e275223fc67b0e6211fc03e49ad88723bfc5848867130d26a651b8a33220a27ea4d2cccf0dde34b40de8365026e1f442668c9e9003200409349918f0a36ec4a3498f875e22e2470ca1509d228423d2c9fd09d228023cdca2509de289a159c67f05651cee90384090e76215442b8ad5106a2d74683909926f63cda39dc409040a22cc7ad83190f36032c41888e08bab294c51a8a131d7e2952225ca471466284475f8a4885b322fc0cf42b38d660aca05fc0bf00f9042e3cb81bd0f2900fe085803e80bb214c02e93c485671e943c18785031e1d7416c806b05661cec2b6844b0baa251a16cc7a5031e01a42d6849f05b202641d249878ace19b421c8a9909a216724bfc5671af619b421c878d0ec6157496892a5020e0d2a4b9c5e128c6177a1a7c787069e1e124b3cb9d18763644009491f923e3ffa4adc015093a155c2ae8085246d255e0de8364928f1e0c784878492870c0439a493f808a118a497d1b10681249e6ab8d20924b13441b2487f93fa073c9ea887f00421f246118a44924719bc306491f8d7e1e0c57b84a301c50c3e187807c923b13340dd801292370d0c96c4915a2de0f72486c6170c32312c49e89099b72132c3494907851e185c4518db923bd24066fc81811a31239669087471e420c3c20b807c91c319343ea8f932285237e625861c91ab219c3a348d38c921b54a09870e9193159c43385588d0731f42028ab288b71a0c181444f9a0e304c568427384e6113c22d839e9173442c19248ad89de13a452d8f35149d228e34984cb0d2d2206282850309371a4c34c849b090521d6263869890cf141c282807c908b1e543cb8daf037a004a408cba117b2016a3f7c5410a8a16f473847df877a33723dfc64926bd1cc618792348e3b0eb47344709868a379a04cc2430b621e7c04c44e18932462204cc0990d02090c2d886b30dbe1e1439884e124e902664ea80990e3a1c243b282ff13f2335c51240998eca02623cdcb510f161f7c651409993aa026438e870904860c1461989ff17da1a1412185b1132e271c4b08a0713fe0c143cd87bf075a0f141e180130956068450186490f862d443c585150fbf1a6c6a980ac8f87217445f938124dd1e2e5e18b510f151efe12185b1132e271c4b08a0713fe0c143cd87990f2e134436983650326068450186490bd235dc21584290f7e0dfc56691748f7f3e2c06580ad11ea2a5c921479b940a2b1452a40998cde1bbc69681ad199e06f404c473998662802399c3c50786004a38ec70904861c72390c5d900251c763b282ff13aa27f45118a43060a337a384c5bb0f2a1e6437fc2e5078a1bd400940db81b601f2376c50722ca01f412792728dc30a3ca2046dba156381a365c5ef1e511b1e28084ff00fa14f620e853c8b3b156c2ce85568d87004c124836a8d57198c32fd3b325c509be377826f239102060408a5c8c4f126c8c486268a1726f43ba45098a16142403e40818caa298203fc1bd1ab901f603e808100fe004a313c6890c79184e5b28e068c0310dc74745cd804229422e5ca5b14a227fc5098769181e45bc74a451f94ba195c50a44b994da195c50f43cd94c2295c5038a770b7a073c3b48d1687231d8c9448ea486d3175c2ec84392776004a199ca470caa292a181c333190d0ae60ff8005234a0c540bc8eea856b0f1c1e48391002509be29086988417220c4a241d180963cac0848867036235ca0e2c021038a1a4c34891af00d246220e2c0210d761af48c491af0d31007e2ec85d7003d06a601b80390652267a0d1c67d1781068635c87830c2e128c5ef419b945a28a43248a2a82fb281c3b28a1a82a30f24009412d87020c540968ed31fb105068468a14825b04b4523405d90be20642f4805c826f21243cb84d10f3104660b581d30321026e241869480b70bd432b825880870a246e140178ac610e43368b6d002b3a9424e4013802a005c0098043003e05f404d4033a8ae144a00fce33004227840528ea9003e50543298017002a004c3a8892b006613bc95984e9123e010c5914033978a005c00a8013006623942f480a51d5200844f0801f282a194c3a88205062a22bc49889290eda20d455288d30f7e089c19283cd04b100ce00a8017002600cc48f802113c213a400f9415014a3aa43298c010802016c48d86b901c6187424180690425038e35c901c80b70294754801f282a194c00a801700261d2c4958b872856005400b80130066247c01089e1014a3aa400f94150ca61d2c4958b8711a22d442a581790ed21dcc1528875119213a4600849118ca201c3ea8891114e17d41a9904707c61032019c03300b62f2a05dc6d70b95016e1cb801f282a0294754802113c21da43298b8c807b24a4552822712622b94329863106520c940d185ef0c6e41fc41a80ef01ea27443d59093209d00ce00b8013002a)))) (q (q (q (ReplayFast.packedGroup 6 0xf2c89381af032107ce37a868b014a0b043a281f2852319e407080b3099e00847ac816d0d721ac434d8763069604ec17e874709ca114c30d84010826141c286809d0522009c22289f314e6293c5328a31143e296c32881f70a2622c445b8aa5181635848e68723232e2742222cd3d129a35844a5885f1b26009c0d48445196229245088a230ca208044e091cd232e40f2222c94b1b264c1c5214291872211142c7859719620a446c98651129634f450f459794aa1944509458f8b1e2b6c703458f94e628c450f822705ea144c4da82588a0f1bb43a3445380421af47ac86b10c2a084c49384530dea10d45858d9908c1114e00c801d22ca02949a08b5e888b299456d8d3c8723293c57f8a4485fb0c3418784131e410a465398a4905fa34f208ccea70aad038626785670a7615cc33c80b30d7200847ac86b10d360d2c2e583cd0ebe03844938f210802114c222841300fa0c3c0ab811906ee0df41bf868b10fe1e7465885bb16a2364c39c88d91296381c5d2838282331a6c1d6878f0f222b2c269868d06f60dfc43f8cb11162364c552894b0ef64dda070cb650152165c55540b38d72008426785b11eb2038460b86790ace0cc4790841300fa0c2c3a380b3017a02e471687591876092c1a092dd0782074c5a740e1982e013401084cf01c20cc408c82908663355c53e42918cf21af43588f211f96021c37a87d105221e7434c81c51b3211a208cc67901c2133c01086b10782249c7908fcb07224aaa070c4cf00423d6435d86b90d620cc44338c170cf203841e0890081c3141c070804d0e8a13942d8869b074e0464042812f094232b4947846b0da61004308858f174b073c50546118b1e29dc5398a1f14820bd432883811b01163e1cb8e15129625446c987c70a264f52198c74714fa0c2c03e83310cf23c82198c61107e61d8c198855a899f3d64267858f198a13ec2b183090616271420b8c928b1f163c2674b9b929620cc6714b5f82a634622c7cc170cf215b420e804d221e43ca267c0211eb21aec3588679128215b420e90f306963c8430d84fb09fe03740f4853500b2060c3708b5f08c2462422184cf0d31045e2c781168b97172c52b4b958a2e295a5c9c56d0a61165e5b28b930b2e29045398a0b1f2e0ebc9ca459785ea38542cb894b146e28ec4fd883310be13a4328822719c60ca409085149727283c50f8a1517130ebc75889f68153293c4de80a896f329dc51e8a0727863ac45304517944a296c52a851714692d9e5278a4514663ac44fe4b659162364c552894b1aaa38547cb41f383e6219a5afc4e30986212495549c18ca234ca379c6f31681139e4e08e1100f908d62738234969f0e9c0c84b4b8e8e0c3e186830e96834a440094b138b7a2c4a137c2af04dd2c6e9829302927f13fc2d68dc30d824ed414388a3090521b653b8769162505f6426898a827743e450d813b14d224fc0be413b963628b45a083b5076e05f40108a610ed2286c4368353027629bc4f589bb130a0e5c4238c0f13ea252c4a281f5040207dc83588531106292c2748f5b019620642f7939d0f62202c3f0846f208d2d060be802114c21da450d813b14de2c6c5168227064a351442e4b1b82fa305c5348a1b127f24fc589c02114c124fe1028afe90db286c51e886d182e29a44cc817c90db04ec6cf885d170e0084530817d147a0e1c932417d94ee1e7c0be8a5710da286c2b9813b14de0474771875d1a7e28b43238a691a4e089c39d9207080229dc10285e91662292c2048b1302da3d6c0698e451542215458d92750f0620d4211849f127e096a589c9eb130a1f5479b87cf1626011c676473b916630e484c417d94ee15cc09d8a6f023a27ac4dd89850a6e2d04525932d0f3e05f47718a2d044e1d747fa86470e7629a25a0cb410f3e3bc25a0cff502761e7c3b28d27166311ec1d08abf1b861e0a491c205102e42c209dc13b1ed517ee1028f88852b1bbc6678d2d134a042c1e186c306ca1324585413b804229843cf8a770ed204ec2b98295068e315c81d823f14d20e6450d429586a6298453b8769052a303c4a5894f181a1f244918a570b7a1da4277854108460b5c50d85df09aa48c420e8a6907330e5c6914295945a248c5308a7714ae16f427789eb130a292c14a88bf11b247ac9d685d31ebe17842ef80e501ea108c0e084d5073232c42008e0924610e663b488b11b26220c4a5857b0afe2344243814d07323ec214aca4b14c229dc4f589bb130a2d44212834c827715cc3cf8a77147a008453087690c42303c4a5895110a6217c3e3829514d240ec1558347143600b451693c303ee04ea14ac02114c21e7c53b8769147a303c4a588531b26248c52b84ef12a6286c16b8a4b19620a542fd8ec2965f1e7c3ae4b058cda261a491c92312fd2bfe3b48a8e92ff19b44bf8bd295fb06f45824af58cda0a6e21c8c9d10ce261a14ac02114c2381c4a58d9315ea1a143b1802114c2381c4a58d9315ea25443e38c0d10a61da434289bb130a094c3b88349068a281c5169105039e0e5c1e6819f14962e9c1ee8315219a4bfc14a83b505360bdc5378a69109a1ea40ff8f3b1de52bd62b9856d140e4414525458d8b1a289216bc57105ad261e4c38bd288430d242104aef878a004a576c5e51a6233024f2c2f5044e19441028aff04b21b4c4178797154a0eb456846cf93ca) (ReplayFast.packedGroup 6 0x28dc2fd89671d8e28d444884ef0b7a11ec1bf82b710f620cc4298c0d04be0c7409085428bf715b43b0811d0695080e408894d04060b0c3e844dd8ae6159c4fd8d3714690f6e1ed8a391482087451b887f155a137444843db947228cc10e8a37147613a41598a3d0c921e7c2f4896d13a6268c4c885fb0d362a844fd89a902da03440e78c331b262ac42e087df07b6102483b43db90f6236c1ed91910bc122962b887628bf728f451d821d146628dc274879f1dc62644510869b1fea28e43b28a0f0ca217a44f285fa912328ec51e85f5148221fc7508397153a2b0c6f4894b129a254450788eb1b26214c6658d610f8e43e43df83970c9225b44e989a313f626a464c90cd250a28841db8e370a0a1af4549475383fe1d4c86c487f948200844de47df8b7e06fa044c7df147a0bd41298a390c9217a43108ec721ca3a84520879f147e1a1c865892b12622f0c6b0883515ca182c38a825f011218ba3efc021146e0c7c51e8a390bd225b44e989a30daa1b5c3ef8a3f219624cc49a87c90f8e21fc1ca917708f21c043ee85c1284921fe17a8f0707ba06645fe47df804228e43cf8a41137a2b0a3e8c021146e288417a896d134627ec70e894d12a235843e38d3321c249f226eca3309d21bf44a58945129e364c44187c90a96144c20487d10afe15ec05081712332177c0a684ad09ba22ac40647d18b7a36c451a47a585021fa2212cb51084a152a0e8c3430ad207423bdc0cb06311d4e39f87411e891bb641682328d7b3e7c304860703fe1a0a35dc79f0f2d18560b387468a4f149c28a44f1a8064a620afc4f102bd056e010815a85330a6451d45058bd2234a08cc505023109be377826e8c230c2456745db90ce4ee21b0c361127d09e632482788b97219c47345a9860e1f7a2c7c6ef0d210d861b085088a032a1c0ab430b80423b420b3c4ff0615055e184816680fb055c03e415d82ba01f2087c10f00f9035e06b807c81b3036403e416382c601f205ec0bd00f902de05b807c8617140403e40af815e01f20b3c30b00f902e605c807c813b027403e401b8036059a00cc01902cd05ae00c816a8a0f10d42b4855c899f0f2445144538aba156c2ec85d711010f2635c82fd14f229cc229802114ca293c27486b114ee193c34d874b126224cc6b087c9099e0f24600870f0da622d42dd9456899f1ae43588a7705fa29e4539864f08a6293c3a589311ac21a6c26787110da6141c1d68d8a8a0f1ae43588a7705fa29e4539864f1262358434d87110daa1b5c49a87c712522a947ac80bb13e6270c4c6816d07b60f542838a31072625ec19345078d621ae43d38966899f1ac435c8f5902da008453c8a7714ca27cc4e1898d099e1b5483b85c10d721ac42838a768a1b17048cc44cf8d721ac453b89f3138626347ac816d0bea1a6c53c802114ca0bcc3ea84cf20ee170435c86b114ee27cc4e1898d1eb205b42fa869b14f2008453282f30faa133c83b85078c9e1d2c49987c92331133e327874b1262358438788911256229c274921f095a12bc6a6873d0be217bc2c2840d0f62028402f44538176158405d84fb1eb210744e243c989d2123460040bb8d720bf453c80bb141600843588a7714e6193c1e68bce81770f2418f86b905fa29e401083cd0d62299452d84ef14ee29cc32789f3138626347ac816d0d361d4c4948aa518161c8c59391eb0ba610a412091ef22e602ec06e856f083a271429a850109fe01640c186e100f902ee532892918161c8c2148b27126235844958b5109de27cc4e18a4f01761cba1e4c6b905fa29e401083cd0d6204745328a5b09de29dc539864f0bea28c41e48a4f0e9624ac494893318022d4460587c928ae410c206834d23d63f047e98fc311190f2617e86b10d721e9c34d8021079a29e44c98a6514ee29cc32784530da61e5c1d683c1079229041b284c90d3209ec3a58381125621a43b6835a88a7296c53b8a7914e6193c229874b125243c484484d5084615bc20e867d08c1114e8778fea874f021c0418365058d0bf634d86b90042007c07081df05fa11241d38a6523720a421d3c76914b60f341d34449949e1da452242fd85fa293c5228a430ee616f44a787c92372233a17ec2fd079a1dcc4a58d9323720c145ad89ff16b611162de8a00879b29942de8a5a85fb0bf43b98a5b074f46e462942fd860a252c6c982fd23722a7a1c8c7fb11490c4609d83cc85fb46e417e41df81c2007c33d80211eb205b435c86b10c1a0c440ef85670b290c464c68a77138627cc5328a4f141613a488288bb16a220143e388d9174a32dc61985e70ace31640d285bf09b628c483b85a883bf0084070801f0cf6183434d81df05fb19ec69e894b1b2633ec50087a50ed22a3c0fa8d590c35077e00f867b0c1a1a6c35c802101c226b41298a49148a269c4fe83911c0e1da40e78587128a254406187c703be31dc51987a91ee22d2a148ccfb140107ce1da87e081c3038400f410389de176a070c67b01671b1c87940a98276281a00fc0b30522038433c86b10ec60d2c09d86b927120e5c34d8021099e38544a887c703e6252c42f80a916ca26f44fa81f50c36100465893c9129e1f2428e80c1074e16c47ac86bb0826007c04380830dee120c44086990e8e0a2c16e815b06221e7422481030b7644bc09c41f3945628644a48a3a803f093c00f81f30f3a)) (q (ReplayFast.packedGroup 6 0x9744f98be50122023c21e837f0c321a6c01089df0ed224543ba443d887a1bbc2708be50c3200843138698887b138412e89f317ca094c048808f26e2187c31f81ed04920e5c1ee88791f92274c21e8bda8c3f13845f28e52887b18f430f8f5900fa054c21e80128c3f187c34883f3092e058c8c4425789c2095c7aa89e284af09744f98be51676086c12b8397106a21f46fe4257840a02440468256912343ac48844e183ea09744f98091011e0e5c94583dc84bb094c5f2825d13c6008457f425d97ca09744f586570bea094c0488093213620c441a8833178a21f448889531bfa1c5c84e89d306fe1a6c36985ab0f1218f43488ac109c1097615989ef0cb22f94048808d0e9a24c441a889104b92f965f2866d13dd2f96331864704a62f94498883521352f96028805300da01bc038804f0cc6432c7ed4bdf9fe217825e6c0270f761f545e6880d0f6222bc27a814e97b317a45294a95937e262454a4bcd85464afc5e64afda7662bf25e6c5fd21652f2e01089ae87cb0f947be4bbf881a3c6c2174bb78e9624ac5a88ac718024dec8a1408b8d3a022a5d8c411249a14c25c6c38717192eb626c85bf0bbd0e2e1c582c89707106482b4b438e962d0c38b4b7d885e3c6c2054b6d8bda205a5b2c7f90af52d7ea3287828d9b1eec3ea880d0f620f8c823429d840a196c10a86cd053a2c649014215842a1f525abc01d099511be2f5814b1dda3e7c2378a92969f19e400f8908966f0bb40438db89213242430c4aff9f1e1ae4484c93d0c2e242434b4aef95de3872471cbbf00b50bae219830e81d3236c4718c0d0f8e1c8c07691eb05d603a2577cda912952b6e27f852f0a5603745508e98959f03642974acb836a0062265c6930d2e132c2414abd860e3404741816723be0a3c45184831cce0dd41df83bd00252ac60268466826719e420e8b8302663f9a15ac2b5068a14046e84a99924e09224d4c9a921f52a26043808306ca4f82543d249141627a61e68cd7149d26d65798afd0d7526a62b692b5083a059c0f3861a914b0d1c45244cd899a2bca4d2c369153126860548a6114ae28b44f4819e932715c40c280d90271261e18381091e3e38b4147914b0a0e4b1407e497b8cc2185a3e8c6711899172680285108b8f02a40448cfb14961dc409d8b79068a00b483892048983171c2e487e088cf107433c856d08d6119c26087d092db19c45ee411f8b7a047c8f546cd8d422a8a26bc5bf09ae177a03dc0690d9a01ea4acc74f145d1aae7c28569020e1aac2ab49578f2a1e5c1e18720927f0eb470245dba49a26842ed480f83160de21c7c6d7101d09fe1c788b9115e206440b822f045a21e4435894b109e31b41ad8a9b062e05d413f86a320e5240650080d11489239e3378bdc91a72bbc3cc40ed89de17240768542919f1c848d182c100250b3631a82cd0c5d22de7ea8776916b40e449547218bae1c82455c4ef16fa1502380c0d10a4d197e26e855a8b0f13742ad8557020e197a26eca8910cd0b5e21f8156816b02d40d98018816b02d40d9801a858b177c2f0848f18f107ae36a870123ce41820dfc0a320cd02ce21187228113022433681eb0b0e06fc520887f1d421dcc4a787c9004228dc05984dd0ec506fe0df82d7016702cc5198089058a288492489fb0aee161c1a28ec713521ca60688b5685af022433682d68b0f161c3cf8587011219b40d04587858a28840108a3710fe290460b89fb016628cc0688abc8a9b1e7c19acbd713490b16044866d05890c762648956858b0b1497f8088858b0b144fd831d14690b5e3cf875e858b15cc1628b2f14810b160f58a3d016628cc4e989a30ee221fc1628a391d420e5c54e8ac30b0e27d44a58a0f07e2364c9ef83490112153458242c58ee221fc0598a33072e1ddc4fa894b03ea364c30d8401058a15ac9ef42c581661dc443f83970eee252c6c98a3301120aac658897f146907ae0448667166e15cc4fd82b3148202cc67d8a32816715b405982d701120b1402681eb179a107483a872922210b1616b80b3009a022445581ea816702240f5866101650ade363919483d722d45208397066a28e416b89fb011225b44d181eb1296253c4a888530f921f1c15b8c99058a4a145108adb076e38dc1038021250228dc51e8103207a28d463785bb16d922d6252833585ae022419a88118696256219aca0f14720cd4044824502ce1d1c1978958866b02244088335147a199c59d48ab8cc215b420e846708d610dc3e8489184362cea19aca4110fe2b0a16bc08905ae283c4088a4110fe0e641cb833514712046044879f1dd1140e2b8924c8427079c10943db8cda140c4c3408987b60874408808911b6364c4d4408987b6087451b80890cf213743ae879f148222446c9894b155922461ed821d1352204687c80890cf20f6c10e801f121917460fa85d08fbf19e45e047d189422f021edc08907b61e7c520887f0bf70e5c19a43db9656022219ad07113e90c760108103146d080e3d191e481130f6c9408021147202243cf889081130f6c3f28088824304dc4ab408981124a041ed4089947628e4507864d00420f6c04489fb02423bc47638335112220c423d8bc5196504863cf8ec91481022651e8a3b1472283c3268021146e0474090879f011229045108e1d1d42089c1014121941e04741ed8a3d05ea28ec51c864d0042) (ReplayFast.packedGroup 6 0x1b4c2a4874710ce257c4e187a11baa26ec0f48ce31f1e19f44cd4549978a0c1c0ab89a31f920e041e48a8b15c511fe7e7812b88fe26cc01c803b00421e7c3d189af138626ec324812b1c3911fe01c803508fe266c010879f0f4626bc4e189bb0ed219445cd8c0e88ff003c4d5867b0c1a265c23f89c3006a00dc01089af0ed2073c60788011295003e01b803b004226bc277800f042216f42a48c0d11b616643d189bb0c9219444d9899b2372187a2ccc021135e13bc01b803b042216f42a488bf16a2003c2cc89b30c9219344dd899b25021d944d38b5b132d166601089af09de00dc01d82110b7a15244638865100a003c01a8599133619444dd8c3f0b3b3cbc4cb4599985a06a2108c9bf004226bc2778037007646b20d0cfbf0422370a007c021135e13bc3108039006e00ec2cc89bf0342270c2de8549117e230c4538ae517c218dc4d986d305fa1da400741a18b3226fc3cf8021135e13bc2ce8039006e00ec0d089b30bd233ba2ccc021135e13bc2cc461f99aa265a2cec6470b3a26cc2f4919d09de2f2a2cec59d0cf226fa12dc25b1335167601089af09de191c2ccc7511992425a2c9c66308722f4c32184610c36079c26288670b3915d61f18eae8a7f1ce45224391937a1db4532432d8e7a1da43178a5e83e70f141ba828906ee054c03584851bf205741ef84cd0366050c7258e050042064c55086910f0a1b4c36f879f0a7e164c6e1849f09461d1c27084e510ce0fec3a5892b125224cc4538c0b0f9207cc5378a5f14aa2eb42de8723085e16642be41f3809e13846fc874710ce1d2c4948c0b154a24c4572892b114e13941bb814303e625c45228a430b7a1c8c5e7857f13fa1cf421086310482288a0f9c4e11bf21d1c43384e506ee050c3a5892b16a2144c014851512661f244948c0b154a24c457288a70aea0474210804f065a07cc1c88a2514ae2b1c6ff8bad152e1eb419243918b12187c2de91eb0afa3f0407c839108e107ce0278a2714a237fc56385890f6207cc6a745758e9624ac5a88513005214544948c0b12622b9445385750d8a11849068aab0d56187c48046ab98ba27fa30fc04f0b7a162485f8fc1152e1cf4318459382a649b229fc3c506ee0dd42668df902ba054c55086911c961e143cf86df0da60a240d981431c0a00840c98a630f1229c453a8aa100d60f7c6e1849f094629343a3886707f62964270853f145e10841a0833b0aea1b1413384608a7f013c2de84e9131226fc03584850a7e29ac2f48d770856164c13c924315262ba444f854308e222fc453857c8b27013c2de84e911ea23ec6658b51114e1f24488857d1ebe1cbc2388c5508f114fe1d4861d0cfa07d450e82f5044e0b9c12c873d1062229c85f44e18c8e185c53f44cd851e0a240ae815308ee01aa210c34106760d0c8d8438594c20acc531408f8b1a4292037c06f06922552037c66f0dde024c473806f00420e140478a5b14ca040c518408f870a19bc37788e70c7a108c31f821b00de00840478a510a7e289c0e78e2b27e206b62dd893e811f0e1433786ef11ce18f4211863f043601bc0498021011e06b43cd858d039e178446c8b87114e15ec2368e070d36163a0d6c3850cde1bbc473863d084618fc10d81ad00de024c010808f0206351c29685bb1c0a0eb45a083c51d6202221c2c66f0dde239c31e84230c7e086c03780930042023c4ff8a01141616f4455408f811e28043b48a0a811f023c52d83cd146203bc73f40938c7a13344da408f8e7e1da4528853f144e39f43f7408d94ca28c4505810314b501be377903280db013c01190690091013e2c98385011a276c03789ef009e272c047809309de01b457685e3139e236c6c99285220a275a1c2c9c700de27bc02790f913950bfe3cf82fe811b108403789ef009e272c2708349138e0e144f984a5043a02344ef44e1809e272c0378de713dd108602789cb00de27bc337808f0126164c1c289f30f3e10843af89c7068a02344e78f3513b601b42778aec870b164c3b491d713a504a6189812884af219c21c86aa8123370c3c4407180fa01aa037c4e10e9d01b62de859280a72f1c0934051870a055a027c09113de01b4037805100e2013c029825712ba194c3a684e18c3e24ca0d8c4fb0ae23cb442881b103090236046808f13ae13a4380409189c227cc3cf802100da01bc0288071009e014c12b895d056627ac3288091011e024c44886d315e616ec48a89130d363c4a48ac4e113e6224436986bb075a1e7c048807100de01b4029804f00a22cac23d8fdb06fe47fa448c4e113e601b4037805100e2013c029825712ba0acc4f58651213a187c48b44e189c227ac44889e30cf201b4037805100e2013c029825712ba194448a81f5135224643e389d3872e37f24d4c9eb0122024c7068716922b13844f5889113c619e4036806f00a201c4027805304ae257432882530122024c7c1883312221c5c34d802112112246036806f00a201c4027805304ae257432880910126081434e8ba121c61c5a30fc7c928151386036806f00a201c4027805304ae257412983971bfa21ec41984e11fb6193484d44e1872e37f46fa887a887b1044295425d8dde26a212bc25d13e60244038806f00da014c027809300a2095c4f5843d1fb61a7432b871704ba27cc028805300da01bc038804f087a22447ed443d89c2))) (q (q (ReplayFast.packedGroup 6 0x28044928c170f261e8c2b1859515611c765608a45083a2b0452287930f4629843cf8a6515d219844bd861b114a1a6c0fa8a011536073c4a5895110a61f1c58e8e95174e022438e8a1495d32b0452285370e92300c33c894125122a4a560c7930f3e299467d8c17140123b649e88ec95672994492ccfb1489243660b8ab08f272b0417e8ab3185a259c61d8783063a24943c981bb036e33dc33c890c95672b045138f3f15652b063308a95952a34b2559ca51133e299452f8ab318361e543cc8a610dea271c1e28089070e3c1476b8a011d962852559c5bb14a22cac69f8a45158a280218ec797063a1a4254acafd199d01e61c08a1500f205023c1c795152a1e621d2c7830f0a063c6dd83a5128e0ab458084ca810f021c0418364905318dc4148230952f229c45f4a958dea0542549c41d221e46524e8c2fd169627424f9cad1075a36da4f7c29f02ed270e4e1847093d71b4c35d49e38ac2155a0d0c67d0b5e2e440d049df8bae468a4edc0870dd6250a4ebc6f10d3127563be8e1715410af63c482bd1b85274e5898a5693a3312c30c49cf882e0c3a4e5c79f1d15271e1b28013271e1e624cad3c3134104ce09984668c9b193432b89948c9b286c3268a6e9387227c32149bf8206008452e449f883a129c24f8dc11f7d0f1e71c891682a30f1c0a849bb8cca01ea4dbc41d0346038a4dac0dd032126ce66a8a02935f071c43240f38c3e03cc32f4481935e13f472b848120164944144939b057645d24d7c30f17f1167e36b91a88a1314240b1859e935729642de802114c526a66ff87b117c5269e4948aa5007a1eec71c8636934b0fbc362880c93472b442ad499f9e1619ec48f499b9c4a29224cbcbd914a925de32f858692e729a41598a6c809f187c2c3400f801e013c5e64955809e2a52481c04f120524fe007804f176d1b36007804f0d990a76027800f05390856027821488df003c027846e8983003c02784c081d3013c07441eb809e003c0f542c5801e013c162427f809e09fa1c7c00f009e0e3a35ec04f001e1af2212c00f009e109223cc04f08f11e2e007804f0f151a0e027800f0d050ae602782b89233003c4b947c3809e1f0a01ec00f009e00f248bc04f001e494a48ac00f009e450a138c00f009e09c20b2c04f02c9057e027815e8483013c120458b801e013c2c540ad809e003c0564177801e05da397c00f0e5d0bee02782fa9227013c6c648e7801e30a2278c04f09e1231e0078ed49157013c79b4891809e4b0a43fc04f24052196007804f20ed0fc6027800f07e1218e007804f20c12146027800f1f352006027800f267d1fbe007804f19f91f86007804f1a9d1f7602790068fb3003c0278eec8faf003c58c47d5809e003c84047d3809e1f4a3e0c00f1e751ef6007804f12ed07e6027800f03f11eee00791128f73013c00790de8f6b013c3e047b1809e27423d6c04f21ad1eae0078f3c8f53003c0278f768f37003c0278f988e73003c81e4701801e013c76246f3801e1ee2005c00f00151b1600787b48d57003c63e4673801e013c78b466f801e1ec232fc00f0f55190e007804f152518de007804f0fc1187e027800f0fb91846007804f0f791836007804f0fad01d6007804f00e9167602787ba8b33013c3ec4057809e015a2c9c04f0fa916460278ab28b0f013c632455b801e1ea223fc04f15d10f6e0278a9684b7096c5354391a3be12645ab425b94e217a412d416b836a05aa12dc25b14e10a6e3cb837d036e249212dca3f143a4c7c51742118d32132424d41a98ce21bca095c39110fd014e05a855a8073088c1178a18806b13a456e400f806a26fc5bb800f035100de5b98722801f00d44df8039006a26fc01b8053041e26ac0078f87136d014e01a82108073014c4cb4037807200dc4d58035137e003c4db812b0c7606a2095c039133600d44df89a710ca24d442e8b51006e26ac01089af09d2003c4db91052196144c4cb89b3080215a42c9403b8ce210e42b48586807300dc4d5800f260226da01bc537134e00d44df8b730b2100d601a8c0b007604ac4d54035807626ac01c8037006a267c1948863111204ae01b91eb179500d601a89a70ffa003c4db8037196e49244cb40358ffa003c4db866d006a00dc452859c8077003c4db8d7b0f3e159c01d87a3137500ee00789b70076266c33784390b0e137432f8b09135a3e8c95289a4807700ec4d9865713861a7401c8035004226bc5cd8e06807700ec00789b70cc20a6a01dc00f136e35ec01d879f138500ee01d89af03522174092cb8712bd00ee00783db136d003e23f812b001e26ac01d8125136619344ea899a824b003c4d5847f02563cfa01dc00f135611fc0958621007200ec12d85e91366077c09286370da615263cb8795221a1c8212dc039006a500c47e8839024a26cc12d940311fa219423f812b001e26ac6fd83450351049647e886511f62eec2a489a7035211fc095800f135600d401b8eef024a265a2a4c83908fe04ac00789ab007200d479a86730cf626ec671899a88ff26fc00789ab02561d3c23f8967133d11fe4948aa5007200dc1944053806a00dc0e7805283d30d0c308412b825626fc01089af03d2193c4dd87a113861da4607894b175e11fa0f4c021135e003c4d5812b137e188401c803500762d243a689b3125624c44948b87106a2b9455286370352) (ReplayFast.packedGroup 6 0x43e421bc0210dde18fc31e84370866126c0a2c2db028912e639d8ba514161e8c53b84b9002e165c4bf401788721e8c94392d5002e1e349dd804c8973296c01083cd0e762e943d18a7701d2178404688db056a2a1c4198a1f009a119c53684b9168a1bbc5d1915e8e7700847748d7b149e0f3452d8f6b18a5040e0108103003d033647d88fd111220e43e3893718e60332074c6850cfe03a433686790c8e0b9e50f8a3114ee0bd4539822714da17a44c68b4505ce016c39d86d5106220bc41a932317862f1458a8aa510fa341c18a83190c6a0ca4639869f072a0f8404f84f08537287c17a8a3114e629b42f48b4505cd03a63368a730536296c010801f09de03a43ab8685143e19e45368787011204ac75f4787874e00841e08c57049629f46ab8e0f1a322af40c083aa83cf079c12547558782375a14dc67f14ee19b453986850cf2191c14d86d30daa1b5c1c18a4107820c1c6eb88d48707287c5368b4505ea0d4c1c08953207e21545e283b3106a21e430f825f1e32424a14dc685143e19e45368b4501d21d5c3aa867f14ee0bd43368a730c8e26348e886a10536022481f838112a60ecc1d88855178a358443c871507ba073439c429b85ea17a44c38c57009a086c02d8831105e20cc5e18b151222182c3198df10e2903a64b3866d0d0a03a452083c1060e02543cb829b09a21a2c14783eb125d03a63368ee314e6296c5058021003e13bc5d28685143e19e4536898d0eda0e0c46b8b6d01d1165e1298021003e293c2748c3301a244141e685bf0b82149c45d8de700921f1c1a287cb14621f1430f42af87ea185a13fc021003e16f413f41158cc21bbc70281151dfe35ac72791890d220abc34c9271235e4a7c124427f8f0e169413f80210f46274c17a801f0ed2249436986ef0b2e0e5c607894d12a235843e387150bba0f72492c02104fe1e8c4e987870b4a007c3b485bb0f3a0eb40fe4907830202d23c3c021003e1da454780210f0e3b7433d806f0fcb07d43c9c2fd0c311e1e03785cd0042007c3b4827f0f461dc42f483110d3a192454e8397129625346f488eb1ac22e8459f921f03fe170431b87c110311e0e1d6835a8ddb032c069897684ff16ec60d827e8b9b196452a45a58cb2284a28ec6f30dd909fe2dd8d2d0cb229544ba89d30b4a02241c3876b0b9a16ec01087990f06007c1d6858d2326252c4a8885310be1f1c28e92f513ea476c0508579134609fa2e6c69b0b9a16ec4e9869d0cb2294c2d286190c2e00843ca8c4b0dea36e232cc5bd0042007a2e6c5bb18361694010801f0b7a16ec3b8866d0d0a1e0c5ca45a58b761e643ca83c50dea271a28fc92b12521b2c55287e081e7325449987c912624c9c1619457081603cc44644c3940231c451b443b8876378a142d2470e9905a62d68dc30b4a49d40b48284870b1b4c5f142b194b6294c52b8e1d0b9909de965874c84eb19641028b60811709d4158827680f30d0c72a4061871e43b200fc4c314c2018450a82f5011629943cf801f14ba0e14598847b01120dfc1028079229a28041d78ef1144d0e160458a650f3e147c1a7816d0f0a1a6c52284c314c2018450a82f5070a007c52e8979040a14fc1c9878711d620cc42988cb19e608523c3c08b14ca1e7c28f8787069e060c00f8a5d070a130c5308061142a0bd43c2869b040a14fc1c0808917b6289c1c9816d12f221ec4888c73196a34cc39c86d30dae255c14a8a5e8a3f130c5308061142a0bd40458a650f3e0e1400f8a5d06fe147c34d82050a7f394443d89111a29147e00f8a5d011629943cf894715ee163c52f85e906fe130c530838500c228541028dbb0a3e289c04a8ee312ce16ec29f451f85ea0b9c8a683ad13d5022e28f84c314c2007c0458a5c8a3f007c52e806121d62852261c061142a007c52e8205056629943d186df18361e5c4cc80891b5e21141e084c3144e4b048aa8667109e297c55289f2870b007c030851f14c230fc50092810e920e14559471d830216a2389c3950e7114fe182853e819b1f3c31b406180c229143f287a3019a1e7c53240cd819a01bc52f40cd94c2007c52e869d00c229143a489790c920e5c69e894b129a25444758853199635843e387bf174238bc2cf81ff1806258c9428a01144e33fc8668c99019a1a0c1db85050c8517ee27d8563237e27142db406180c243e4500429184f21ec2030ccfb14ca0a4445888bb154a201442c873114a2018417f8a2680c303440308ad3079e316a148ccfb14ca31843988a50803f1e4c3cf8a650e26291414891b90f261e7c53285fb0e262914148812b0cf2305c484801f12fe1bbc5448a991ad51c4e3c9879f0bf604ac07087130e39038633d806f01c2186430b820d082e239618786148e3b1e4c3d18ab08e2717ec3c9879f02562cf433c88e502ce13fc483828f01c2189c4eb86ef093517ee3c987a30bf628044928a5102661e4c3d18a610bf628044928a510ad60aac50a82f50e3a289c3cf8a65072e25e45228c0f13ea3ebc0fe894b129a253c0fa81f70402034c06583b5076e364c6b087c90f361ce42ef871320921a6c3ab8618924b1e4c3cf8a65072e25ec4a58853062a07d46c98925148a3ed465849258f261e7c5328397124a25ee3c9879f181e29922fdc7930f3e299467d85fb148924964a5885320e20c5238ec7930f3e299438e8a51182e)) (q (ReplayFast.packedGroup 6 0x7440f4886685bb192c14f88c528a10aae2e4852f0a62128c2db818315b109a61478df91cce2d5a127c09f064d09365298ac3142508364fb90e9140504c6126824f05c20b8c6eb40e988e2411a06fc4ad096e2fda054c0df1b6203a405480df055604c407480a901be39bc1a589ad1cde19e42b3802105fa1e4c30b820d04d2106c433895b23122742155c56b0556040a054c021003e04c407480df0a6e0b742cb87690b4228ac4c08a6f1c3a1a741cb8ac31f5e33ec054894b129e27d450c80c101a6032c50285ed0bd623ac42f87c90bf2081c70d86bd0dda07042aa8f6e8b43008400f813101d2037c29b82dd0b2e17a4054c021003e1da427487071de61a7405445978ed213a4533897d1452257c7d78cfb129625144a880cb10be206444187c70bde17c4355866f0fea202c2aa857f0b2e05641db8ba68b2f03ec64681de8aab1fd42df85c109bf190c07d90ce85bb037c010801f09d20b7224ec7a3069b36bc55a872111a50b763d18021003e1da460d86df0b761c842a4879705ba0e5c34d86990ef211b485540df81d2008400f876909d21dc413f834d01be1bf424e876909d2257c4a58945129e364c60688830f921f9c2bd8819097340d456387f90611127615889972271037e06f8c3f02750d3606f80e903f343e408140df81be00842d0801e81bf03a4010801f0ed213a450281f901be280a0fcc1f901d2008400f87690cf60e5c3f289f483f325844ff80e9140a04c44fc827f0042007c3b484e913ee07e40818a0283f323e42f48fe9040a22bc40a8743102e3d842158831117e23d456a8859116210242e9877b26f607e2074c66d026203a209ec3c10f220cd2098c13d249204f4098834d070745ac390434d827a04c419bc2d7066e1e7216bc6f90df64b440a880131b9a4af4433812f05ae157a19bc151056b27342208867066e157a101c6ef0e8e38144e688668263080c01081308407253c3e4827f0a5a177c26a894b027a008400f84e91b26144c2008c0d206a108c33682b5246104f61cb8021003e1da427488d1128a205c10185f5027a008400f88d1129e1f2413f894b181a364c8828309182e27fa184d035173e276479942e799aa02a2101c021003e1da409e827f09d223444a288830afe15ec4a787c9129630346c98817132e40d45cf8f331f721fe44ec413d8ace49fc2b3813d04063164010801f12be252c4a887c7072e33ec16a90e913ed04f67778347183215ac0848c2b027a1144229878d0ab9080e384810283bf02840b8814c8263257c00f410380422d3a074c06f086d033e337883e818b05741bb40bb8ada3792046c0a10afd0056010801f002a023451880c5079a296c27780bb2372337c50540bb804212e400a80c501d202ec48440c5802a03a42b385a7002a3cfc3d18a770ace03144b18a0b174a165a062c015097203a401081df1211026e1a58cf4811b00540748021003e305c5058ba5013629dc0468cf5068a4a2450f8467149e13a4619910501a216ec45d85cb100a1f1c1848123194a3c6407283ad06fe0e041a08e0f1481023600a8c17097203a4046856d250a0134549408d802a305c5058a5b0042007c277808c813703a400a8c171416008400f87a325022ee4456808d949e0f34619401581d200543d18c3f1772306c36f87971416296c04381bd0206173c51884df04064b0200aca6d097229cc074802114ee192406286d30daa1b5c046831f019e33d42b3834525120e0c52083c1060e1d5494f89dd1d4a005414691d30862154c03e8e670756026a067c0e90972023443e8a7314ee031436b86d50da629b432480cf0ada4a14026838314820c1c94f8e831d4a110c00a40cf81d2023443e8a0b14b600844f4408d946204c4505808d0ace033a046c131141612e45398a3114ee031436a86d30042007c4c68ba505ce165c046834d011204ac636887b10f2217c43486cb0fba45ca1a6c021135a13ec4ef8adf061e348400983c3051a0d348e942e781d21d8c1a5813194da12e45398a770c920b9a062ca6d097229cc53b8649018a04c450582e7a1f20b9a1a6c375015e01f473385b71b350a6e6368bb3191904c653b80c5069a04745d284b914da29cc324829b01d2165c27d8a310042007c4c6813108460ee447a88fb11fa332c5e18bbb0f921f1c48887bf0f8a31b452085e11ea634842dd85bf0b82232432180e519021642098c567023a2d4c591895b0bb21c840728131189e01148e9812701121ff45528c8c869b28c4067c10314b5031653684b914e629dc32485e901d2008400f873b0d421a7c3c38555079a296c43e8a0b018a15b49428d77009a108c24e801525560eb41e0903e818b296c1e6898d149e35dc215842919aa236c6c98c0d19960d3488c80cf018a13c243ec573245115563c380e9097229b45398a770c9217a467a8347068a282c50f8b4505ea15545278729153d155667a92890ace13ec4ef8a7d02a212742e58423086215540ab83410436096457d86328f0f29b425c8a7314ee19242f480e90042007c27284ef09d2296c5278cf50ace277c9429289093a2d142118d0911ea0ee239dc4b914da29cc53b86490bd21e1c2b3856d0a761cea3c3c4b918b2474239dc4b914e6296c01083cd003e15b42b98d77149e282c2158cd511b623746c98c0d1ac20d3488c80cf0e5d12e625c80e92492) (ReplayFast.packedGroup 6 0x3d1c39c8663083a1c5452f8a450daa1fba0a7c46112560d4c03c83af144e073c50081c10e7e0e045e28317018224a4605834303a2384c52880e50942150a03cc46112562f1463481f51f9229941c08317126a1f1c4948aa510d22f0c12a91db07ae0f548168a1506ae0bbc39e807908aa297203cc1c102ea0e0400f8a6312f207fc32a80791f8a0d640ca80a1029e202c40688070cde167423c84050c0d01e600f8a630caa03044bc8843107e20ec2cc84790c0e10242028a450cde027c0618c8d1402289c2b7807886af0e0423089350f8e0f5c4958bc5062e05d48ed8c6910d20d6c1ab8ff884ab29841a982548a7f1c5438882a3091e164229ec6fd003e298c327808114be04043018a4521722802250c5bb146e0e0400f8a630e9e434c2e1892b126224d412a8bc510d235843e38a6109420eb41d78a270f3a1b4c29e83dd039e1774500918121da193c0408a150c06297a29eca37075e289c1d8801f14c60e043a7892b178a0c5c060825514c224cc3e48b5121a60bd417983d1142a14f40b69019098629141a1804b231d14f653089790a331ce42f344a187020c5c63491ab23b60f546d282ef00ea210c25080a11f8a0d62250c60d101a187c3f5801f14c625e406a814f0f52076c1ac445b81423f5a12aca37003e298c12a874f12563f242508a6484ab007c5318381144e0ebc3a7892b125224d45e28aa50f8e31a46da83d503ea086c12a82e908b62852250c7a1159205441d6801f14c61e8451b83810e9e24d43e383d505d21acc329449fa3e62bc40a844678be219ba230c01f1d9d11161e78bde87b324a460589311ac23eb490f8dbd21e10e9607b8327034e334a131c5b90edd09761869272838b198c37781a925f218f41e28239038904063318bc10d62097401081ef0a7a1bbc313810104c62d2c748426383de198c20e861b08660e941318640874b097420e866317820f64a2684bf094103be27e84e5041e1d3c4948c0b0a821514077844484bb1b1c0f7c41d28b2198c30d821303dd08860b3852b0a5e106406d806a82f701d443941738ade15840108a2513f2289c69d800d12b1026e4e78ae2802f1ce42f2400d801a28c40b98017141a1bec514400d8f3e026c2b68761002e00341a54173801a005c04d834b1281026e0b98a23015228c404d821d144e13a433c8b2f0ace16340bd41739452005c006809b141a288c4fc821d144e13a455582050e51026e0b98017001a19b404d419b8f3e0a520bdc00d186627e20b9c17b0b1a28940b98a2282f7005c006881082e7003466b89f8802f01bc0bd819b02e613ec2b18a31001a02ec3428021002e3eec20e849f0bf5066e00689f9039e05ec51885470b1a345a0bdc4a502e700344fc8a23043a02a45138a3109d230cc398858c801b00340cd875702e602ec006819b0eae05cc4a08a0d033628a40bd8a310dd619fc516419b82e615c40cd876282f71e7c006c1730ae24fcc3ae8a0d0cfe34fc5168a290dd628c459881730ae200347b58a2b1a7e28a49f98a0d1442307434d83a482e705cc6048a2301521e7c5184173944602a451883490f3e05cc48f8a2882e7288c0548a310f3e00841598a2d0692283417a82050cae05cc51083810a7e1a6c4c84173944602a451882b3145a0d245068657040a1e7c0108a2709d20bd408e89691ed628ac2f4822102e6182c6b388ef11e22f0c5128b5d1072243c4ab851904be1b4c06980470e223d4c3e686a10b2105ce32b820505ea101c204825d106221e412f80470f961f3c32f877b0196215442b8ad50f7e164c0b981cd072a05ea12ec409080e2f0c4b787bf0dd908862f48657040a088402d883117862f14772860883370d2450684611462151c0cd8a2d158628a417a83970eee252c4198467008a41ac12e81f51456194412f44618ae22cba0cdc2b3146202a4511819b141a151c54785d1040a28a20cdc6811275005e4fc81cf0042289c0548a2314524a045168e1d129e1f240cd8ee9002e16342f0419b8042289c51480a914464a045168e1d12a21f1c4a787c9129a35844a58ccb11d61a742b689f9039e151c515819b0b3e2bbc2f48e2f08021bec5068685072e2e9c0ff83ad0e0e1b4c37b86f51bba004c26a84d90326118441484230c651c1e4fc81cf10951bee0548a23250228b4375c547158519ee3a78a7885072dec14142ad9b860ab42d786df2455194e39b8af08b9f0f141e180130dd61acc57884c90d2a0d8c3c242a58ee61ddc71d82a50922240a2e5c8410f81172611783b50649169e49a87c712522a941db815907ad16866e28a828b2f1c0c1c7819987aa06641ee432b8ca6089c195874c8047008c013825e8ad724ac5e28317126a1f1c4948aa523b60c9c64c8593013e407a162c1d11409085608e84a314ce29bc0108a5f130229242b580a90b9a29cc3cf87651dc628643268a2b05ea081410a887b11b624446398bad0b2e373c34d86a1058a1e1401c83b515d5165e48b8e39177a3dfa2b5ca49015229cc3cf811d0946299c53791611432193410a887b122215ac3698d1112ae4bba2b5c2f5149202a4539879f0042373c34d8785128e0dfc6dd83d512ae380425bc6f70e41085650c8a67040a2604475883310a6232c4598f5b0429128e01084a3149202a453984ad8f3e267a251c9cb14e602a452482fd0fbd0b8626d8d4883a3))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf5c14f89e1144e0bbc38181c7095637fc19386430f5242dc04f8f508147068400f8a6315062994051801f14c6003c51b8a6524ea12141d0892b178a25e418a82c1148a03bc6e18b8285830a8c4958bc512523d6c2c388910bd207fc1ac40a3803e298c541864f0d36003c51b878901460d820b2c1650d25028e34d801f14c6003c51b87851252302c552893115ca24ac5e289790da61e3437a89e705be07cc3a28307216e0c5451382a30b920b04528803d014613cc04f93c715190b06160843113c624020d0c01f14c62a0c49987c912522a944988d610c9e1a6c532800f146e25e41bf8393072a06841d986d313ce064c0f98307144e172439c8da687670dfc0078a370f120d8634982891b8629140b2c691003e298c0078a37051a37e45418929154a25e40388bdb0f3a289c2dd87210b92059452841a1872a0e4c1bf801f14c62a0c49a87c712661f244948aa50c9e29940078a37075a0f045138fef064e17240d08a1486b31eac40b41a187860f144f084ab0782289c4bc81a10b22190c0d281c718e61c2c2f141a1878a279c34d801f14c6124434f8a5d1ff606843498a4506da1d1c2728c0086af2984197c6df0f42173c3cb42e5803e32e453142df9bf20c3c1bb837502ba0a344f042458de211041228e60856f19f41d4428b89321a4211ec56f044108e636a886281df03bc0b341b790ce0a3c45141698aa64a7c1468720827b16bc0b440ef803e298c0db874f047a24a411c8771027a03bc52f84e5001e28dc1479341099e21bc52e423d847206dc1b0801f14c6083c39f89350f8e24a460589311ac224ac5e28771027a0eb40778a5f12f246ac00791db146e221c4428587051e4d041e086dd099e289c5308a5d0102174c1c78f52847304f400f8a630e9e08e44948aa512562f1453283ad02560f045138325043609740fa91548473299400f8a6304722e2c51b423992562e1c09e828f26821bd498c8692836f00745a582b6827b007c53181b714ba03bc52f864b047229943a6893115ca24ac5c38bc3027a1e7436986df2486298410d869d174207d41cb825d0a1508e60778a5f04721e845308771036e29742f4801f14c6192c0078a83146e24c44948935061a375c6fc8ae50f8e331436989e706fe2f8c52881930e8e3e5421584e50c1a1dbc40b423996620ada0dbc2b701de297c00e801f14c6375c6fc8d190dbe0dfc0c08a611eb20954327841f02d72adc30e413d856e37e468c81b703020062077c01d0dde03bc7028ccf042207b414391c90c7e0b9487d84470b1e3a14226813d0a6a1df46ed40ef8dde007411c83ad0dde007c69682df05ca2c2c947863f1d0a1e9c377823d075a34b416f82e50d320a2c585816b0b1e108c0438a27003e298c1b08aa10efe0f2c07781af13690b96377801d098e462424d8db9093207b431f813d089a14d216fc087144e1bbc00f8a632392091631e821b0c8e3fb211ec6ef0e8e4cd40f88875047908e610881bd03da0dac4c1413d856e1bbc00e801f14c6375c585828f075a4d0426382110d262f5493491c90e4e08e453087a7142a4abc55080dd1401021e00f808714ca298c16f838314a216ec18f897919ce0e5c3a789330f9224a4605892b178a2e1c60785e10bbe34f46448fd30e7e073424782a30a860c5c2c38fc11f85021e16f8383010e04f4122800f146e0c1c1a0891d23910916172832f047e2854122821b027a007c53182df070629443a7800f125624c451b8b51106a23b430a8a4506ae298432d82f504b2081452e86b9210e18721abc7a1171d0b9609e801f14c60b7c1c18a510b761d3c0078929146e302c183833b01ca35042a1413d827a0b7e16f82b68387070c075812285c739e4987422182ce10f411042df8dde4a7a163c16704723ad215bc00f146d0956a0484ca832b0b940de84d1002501c61468289099a004c23a847d00e105d607a87b0829f0edc3214141a4b60c9205ac67d056d028e90b855b0c6218bc0ec87b10d56473488e407986ea0df41d180b480830c1c16f82e30b520dd44838340801f09541a98079075e289c1d883b308c224ac5e289330f9225e400783d105ea0bcc0208a15094229442f3873903a2130a007c38104aa01e41d78a2701460eb423089350f8e0f7400785bb0bba168c3ce40a3803e298c32d853d142901061e882f3029d003e230892b001e050403c83af144e0ec41d98bc518d20e0418b89350f8e24cc3e489311ac221a412a897907ba05d40208a1511661ce42ef404187ba073c50081750bea25e4129860314be010415182970e220d7c22d838e80831ce438a87170b2e202440f8040801f050403c83b10766007c531838108c224ac5e2831718d224cc3e489311ac221a412a897914ba3d3c0ff8207029e05d41e887390e2e11e434f85fd107622bc16480a3001d053e4bc801682830d4c03c83af08c224ac7e48a6507620ecc1d68bc518d207d41c089350f8e24cc3e4893115ca358412a86fd12f21cf40a7814107ba31dc17a8a1508aa29740ff81950b76005a0cace05032a297a00bcf5f002d065650a8a2712f21e7416392ab0da6004c318821b105208c448d8505104a130c23c414f803e298c3238f8f0101050603c83d1003e298c1c0846112562f1418b81751f9229941d883b318d207d449a87c71262358412a8979029e28540a088b31f1e) (ReplayFast.packedGroup 6 0x10203cc30706820594042887d009a08840cc8307012e346403c8747017215441fb910f0eb20252110c08501271bbc04940858cda02120e1ce4d069d02160b2824303320c1c3a38d57010a38b43ab8b5f07820c1c1a091b104962a841468524810b090c0cc8d57056602e41fd83f7038601e41a3875b25121d5c8ab846316be02149e541c3848606646ab80b9077e1e7c771915680f30594121830700f20ce4146824a834b06640b28243060e249c4cf8aff0e8e1ae43ab866123620cf405c83fd07ee038a0ccc2430332340443381a1851e0e440534199957e3404433828f0aa505960b281798132029a0b2c0150152090c0078769068a0c1c1cb8777129630341e087090676153c521415f8292206481840ef8a56140c29940a78f3e2d7a048c86507ba1f141c9804e8087022451f401f9b860882007c09114ca003c51b8357014e297400f8a630caa024423089350f8e24cc3e4893115ca003c021873d12f2221444380ef14be057c23c8395235607347ca83dd0b2e1c2c31787b50bc5057e0778a5f003e298c021809108c2029c52e800f110e24cc3e489311ac20b0c05186430326071c4f385e108c224a4552800f146e16ec0d281a7253e40aa077c979003e298c021873d012211844958bc5014e2974007888501e203bc50a40f1840a45dc13a831502f211e2077c6ef08c224a4605800f146e010c39f867103524bfc31e83c514a2108c8808e04814f003c51b809114ca010c19786b9110a221c53080ef014e297a077c09114ca1ae4021873f003e298c32780ef142a068c33e8a451ac6185a077c461126a1f1c49987c912622b946b0892b178a007c53180430e7a25e44598061072a161c26d89c1047243b2030c2f50c9e3e541ee8199039a1ce403040dd8b224802051c64f0daa4342048c091072e010c00f8a6316ea1d3c4958b871a7a0a8c49a87c712661f244988ae5178a1dac39e89790da61bbc36f89e714be29840c9869d0c9e1a8c7ca832d0c6244841aa861f0c1a20742c38871041246ac11383ba81230e5c021801f14c62dd43a7892b170e34f4151869b178a0c5c49a87c712522a945a889bd12f2024405183ad07820f145d391ab07aa326451389e1038e387c192824f095644843cd80c78c3e3c0a051c01f14c61d3c4958b871a7a1a6c048877101462944390816e8147010c00f8a630e9e24ac5c38d3d072e2dd41518bc5062e24cc3e4892918161dc439f816f0f2e16ec3d385df0a821bf42478c068123010c74689bc810f19d439a405f8e8217fc02f4081a8ae102a021c01f14c625e40078a3705ca29940218a5f014617d41978a610102031c5428a451252021c0788816810f007c5318a8512562f1442d89330f922eec4948aa51262358452f8087144e003c51b830b0b5603bc5a58dc30122465c20880ef14be021c513801f14c625e4299905701820dfc1ca926d01ba28040e781c30e7243c42f284bd122d03c600f8a63001e28dc1978a6112f217d404080c7148a13943a08091003e298c542892b1786181c20089311ac2021c5138929154a465c5e2885b12661f245dd800f146e25e437785ab1b8614cc82b80c106fe0e5493680dd1402073c0e1851881231a6c37787470b561a4c1b38090818f1d3c4958bc51eb6216c0788753018e1eac23c40f18e9e24ac5e28f5b1786195442d8753018e1d0427689150c0d031e3a9893e81470b9453280a30d722972051c00f146e0b94532804314be021c0518a5c814f021c051c6ef0b1e0044349828f2606131c8c48db91376393a021c2e514ca007c531800f146e25e4051832f14c2193c541892b126224a449a8bc51ac22a943e3859f00860eb41e183c5078246ac4f08a2709560c9c19291db01ca08b405380c7115e13940af8a5125be2d2a063c5ef0c52197c38784db0b0d029e54189290c9e029c07888170e7218a48784043803e298c0078a3705ca29941978a610c9e028c54189311ac2167c49987c915ca24ac5e18979034237e4063816507260e541d986b90d7e1b0452e85e90c0e141420088af07ca139414f84f309da02745288a4508762b7c02189e10a660a342da8378853f17a430481ff0c0e1af4428865f0016190c27c85870b8a515a0b2c0c7003e298c0078a37065e2984541892b178a2f0c32790b7053e0b0452280cb10a2297435c81648583007c531800f146e03bc0218ffb20ae2974200943480872cc43be8042853f003c51b816d1eb62a8452281e58f12010e0218692818f007c531800f146e0cbc530864f150624c46b0859f15ca25e436986f513ce1c3c38882df032607cc26d84d910ca0f7c3218307072a42dc51380c71bfe1aaa0d0c01f14c6003c51b82e514ca0cbc530864f01462a0c4988d610b3e24d43e38ae512562f145e1897906fe49d424281a10da6279c65a870f0e22064c26c82f310ca190c8d5881f111e05ec2d08dff04123d6c2f4860707ca102a0d0c00f146e0e8c93a8abf065e007c531800f146e375c242837f14c2193c54189311ac2167c4948c0b15ca24ac5e28b5112f22aec348827b051a0d9c23a8477002602740c98adf14a21e743a385bb09ca03bc1ec8541148a1ec4214937b0be244840f281fb09e1028e1728a65001e28dc1ab801f14c6003c51b89790c9e2a0c4988929126a2b9455287c70342028c1d683c3078a0f0464c91ab07aa)) (q (ReplayFast.packedGroup 6 0xe5c01780891a6a25443e382d5129e1f244a5885313ea083459a8ab9040e0ec448c402f805e199c3d18a94805f4a0415980150002022410e8d351296214c3d1817901c205fc566802f025905fe15980150002022469a894b10a605e42b3815482f315cc3d182b3002a02a40008089159a1d9c9b68a4682e30084007416589d20004044800d0eda058c46688db0af615fc2ef85e105ce2eb4243814909d617a440a8f6115ca101c13c89c282c7217c40c85e91bd505660008089002a02a41c38d3512a21f1c0aa8de719ea19fc9ea4155815200040448d35129e1f244fe81cf04fe178208dc19713cd04560e689ae81fb0054006800101122de45c484271a69038600a80a9000202249d58b66819b0e0c19b40af8002264204cc79f12cd025e2b68679152502364fb819f1425016614680110c4e4d2a020c6830c85000602c8001002a02a404b849d149614dc4b88243001e1da4020800d06a6303c1cb8faf129625344a2894f12a227d442f8ccb1ac2220c3e487c7013229242e480a1014e0eb404685bb0b7e1e7431b86430da6208444c880903be02bc066874109ea0f6c29c8638819b20642c181dd07de19ba057c85f0ed2001427b809f10320ca42f48623044e4894104408d815e13dc04640af819a02bc63781cf09b6136404840af815e0352066c1cd02e2178c1ee857f09b21c14386874109ea0f6c31840af8fd62eb430f40a782aa46ac1278c9901aa476407d40a182b20edc45b409980de1bbc7ec8ffd148d025e0008015015201644b88243001e1da4020800d06a60c1413f8a43181e0e5c7d7894b128a27d442f8819110647340ee857f0af602844d281de800300043cf895701c212dc3cc4045859609c2000c05902f2025c00082b300b2090c020800d008a1e7c0778f110b1d011604b805904860004020879f0f0a251c1bf84850089025e2dd8af30f3e03843cc40458566025c00683050f3e267c0228a4701322842022c2b30c420c143b8800f133e01e404b800d008a25f45298a17274a089c7c5893901960eb41db83b51a2206ac21587b1019a41fa022c00d0bd2011404c8a1322a23e2c056885d10f222fc48785c9239a2c9c30f886508f2345204cc5e913ca248a04bc9d3027647da022c029004e30f2000c0590f3e2d7c04c87710d720acc0538abf154206240208183048602bc0e1874709ca219c1bd868b052a01e404b84ab15e616ec0f983ad134206340b6869b001a03bc08a811b008a03f4000844f1422284c3c587c2822b0104006805905661e7c5af80a7157e2a84057874710ce1ae404c81890306090c0e184e506f61a2c14a8af30b7603bc3b88079012e12ac1d689a1031a05b434d809d017203f4022ca53142e26fc1138a0315a215cc4308139106a011467140fd889e25945088a1310a22f0c3e140ef9492295410a8ac5140902be550879f16be060c55f80af0d160de4070c6f5012d02be3cf879715e60db407e8096814f02bc55f8aa10dc2060c05340af80b2090c0d040598332038402c816709fa059202ccb4b00b203847418373015e1a5c1fa80ef0a4a400a077c0591d060dcc057869707ea11dc690811501de06642db40af81c201647418373015e149455084a7004216da057c059082214cc295817f0a05016669080af01c201045a58e8302c61a2c34483790576016455f81a5082a105c03586d1042e062c58386e30e361c7c38c852f04a21d7c13993f6834b14cc295818b0a05058e5a58e8302c606945c98415043201aa0d2cd21169604540b180c1034a493208ac115155d069607085710442069400a422196622b6c3c08dc305120de20b1c56d02c62d2a10cc30f07ea4e6a029c28906ea0de4187939b155e0fe4029416388222712057c0af02c60c3c0708dd70512059c10c8691151611dc035856d1389086607086bb02c60c3c11083f3015e03846eb811502ce15b410c4221815e1a340b1830f08220e7a10cc52b1b0e129c14541b589de146c2a1416381c2375c30a4115851a0a24240929524a2004c264912d0a120dcc91140af81c2375c057811520de0c3a08ace8302c60df2057c0e11bae04540da8e83015e0df20dac1b5022a03846eb8167061e1a641fa852b0ae24934802880e836b038429282190d262a842db4115836a045410cc4a709321a5208ac0e1036a149408a41b581c2375c0b38f4a822b03846eb816700d62d2c915936b137216dc29940e1822a0dbc30a811506e2348427e836f1d062b2c03384cb036a279c1088c1b0332038208ac219051e04544519340822b08643708abf051e007401083ab26821bd41088c1b01c3406c17e80e1022908664728e8306da086437f86988433239423e8096834b003c3b48fae812f0f141e180a4808301049cc809683331e7c59840978082025c0b38d00812f025c1e08041060e04f46fc828f1621025e1e080a7012e05966fc8d1903020eac134409780820c1c74180a70782059c04b856d0555025e0b38571159d02564038586810b09745e89313043101e600a82b30c9a25cc5338651142d010602080150152090c007876902ca47a4525807912a21f1c0548a1115860e5c5238c1727c901e64af800e808301041e086ba80830594121819906620884020824b010a0694183887d009a01e43a383bf1b8e004c262846908ca0fdc05c8c411c5a1d645af4041877a) (ReplayFast.packedGroup 6 0x86c554899c81070004010812b1596003c3b48a79075a1a6c39e8a6d2036020c393862714e6192c3a6892b12522f0c5528609064a07d410d825c810700042558021001e1da453c898d156a34b41e68a5b14e632549938929154a302c82187e080f30394689406f851a0ef4058405d800229e45058021079a339a026c56f152500560958015001e00bc3a78039800228247588a78805f24ac49a8b870f8e2ab48bd9448802b290465c8042801b442c6464001805e000408e8096800300bc0418001011201341c0800d075e00e44ff92db193221e47e484a5002900be026800d000202241c0802f10a6410442f8021001e0ebc32c8ad309de0c94037805d140a08b4489405d80de0004044804d001a0ebc017885f064a008400784ef007201741a48079103218ac05d809280f31964460406f80de00e2017c03900de000404483810042003c0178083009a26544a59265002a1e7c09b89c702161b4c00683af10f6369404b84ef07aa0bbc02e886b1ff2052c7b180a100f2280c4b082990bd2192445788f51351025e04189ff00f343e401c405d800202243b68170807301e401c8101005e020c0008089009a00844ca800d075e003c3b6838100ba3d8c4a483d51426169450b896505e60bbc2778097002a06747618fe50db617b42374097810601340cd803880bb00e400080890106013443c8fc90336005201cc039005e020c0008089009a00844ca9385143240b425192b0807300bc0418001011201340108995001e01e4287800d0c4200e400a85171e0a03f40fc805c80730134006862100020224010800f0eda00bc041899500f2143c3cf80a1026e11ec4e3837f0326042c36983af1dae284c2d28a1712ca13bc45e85e9015e22bc4c780f511ea08b401c87b11b4501e604b80790125025e0708021012e003a049c083009a003401785cd01dd01e600080890042003c3b680830a760134017862101261dc405085d500f2112c32c809902c9024e0108093001d028601084ac8127025c00a408380020134006802f0112024c05080a5075e02a45c08f3f069604ec0418a6718c62862041c04d001a02842b384fb012602a45c0834b119e020c0c282bf005e04ec08e8f3f1e6a000404483af0a1e0084007876d07023b5c4b28a170bd202bc0728b7f084611442188ded132603040eb831710aa213c5728b39102e368c1ae86d50ce502be2f48381075e1db4193829b10ba07345e288af0d9613dc473405d809a00340008089075e1db43a4839724ca357c45b8ed71f5e252c5cb809f039a285c429805d09ea239a054c093009a003405080a5000202241d784fb0042003c3b68567005e1e7c00a80fd072e211c09d813303fa030450c8a170a6219342f492a2814b13ec58240a1812600840078567009a025c00a879f165e35ec79f87610c8e0d2c04cc021001e025c00a879f015e1a6c026800d000202243b6802f1a4e08541c08ed712ca284450b88e10bd2427c0b188af131e101c435891110ba23d428287dc812f0134006800101120ebc3b6802f0152292c0fe8a10812700040448021001e1db429b804d001a1cc400a80a9072e49944a5895110a6217c3e3809327560c5c05080a6812700043988015072e0084007926512a21f1c4a5885f10a61a142b3804d001a022427d8b1d062e07d41d78325191a3a8c060821b01ca0ba4298945f1645013602680a9012e0052026c04d0126026457a8a488133013406680990126000404484a30702040c50281cf250a4f8c5e493c48133024c0178a6f14960134017800100420e0c16b9287161e2bcc220843f0222005405281570b8e4a9a049c093250a025c04c8001002a0e5c044876b005e01342b18021001e49944a5895119961f1c4ef815102060b5490285e909f6192486a8401138a14c45d885db217a055c211942c8207013445281b108a2342a04cc02f009a158c2ca890c812f026402640938c4201342b38c59013200bc000801502060752026c00101120134049821d001e0c143b68097025a305c87c844a825b02a400a8e19012f0134049812d068a025c616879f02b1025e0268093043a0c14000808902aa025c5214155800202241c0804d01260874007876d060a00bc32c8155149625c452489fd1336291c0e781610e86205440c86490f8e2b5457288db1f2a1efc00b4155809a024c09680a905fe0052096c00101120874007876d060a04b404b865902aa30cc0bf89f682ab04b405480150f3e08744cf412d800200bc6e48a4313fa05e450840e1802a00042a64093a49201343368092812f3d0c4ff409382aa024c00a404da50a00bc000808901c201344528ef102760084007879f002a025c50c84a31362299a04bc01504fe0004044876d005e04ec1a380972092093204bc001011234d44a28883129a35844a588eb0eda191c27788030afe30440a4814b103217bc2f8866f0d560e3c99092250b2501360968659009a038400080890042003c0c5876d09de025c50c89f7142e073c2f48fab1035062e096804d01c200bc00080890042003c3b684ef012e05fc0bc8a6f1d7e29a20bfca051d7e280a0bcc00101120e0432c8d7c825b0134070802f000202244ff8a1314ae0e0478c887b012e214c4a98a5281c300bc00080890042003c3b692491dd207bc3cf8015062209fc69a824d128a13bc44188030002))) (q (q (ReplayFast.packedGroup 6 0x84095803113ce0574000802100621bd4095800f0ed21bbc4f383c5008229b41e491df1b7237e41bf8a7314f21b7c436864f02d501060008021001e1da401886ef14e629e436f886d0c9e04ac4f383c50da61cf402e8041060e01d45184041804204ac01889e7078a37e40558083008102ae18780c480830dd4144868f00810176000805d004200c436f86ef001e1da45398a7910da193c09589e7078a1b4c39e80759a9a05bc010800f0ed200c43778a73096e296c2148074814b000401080310256279c1e281bb02dd0176010800f0ed204ac518830700b9020e00080210062003c3b486ef14e629e436f886d0c9e17d4369842307722b94498807d80020c6a03cc279135101d60008021001e1da452d80310dde29cc53c86df10da193c369898d0e7e1cf42dd8c951aee4c3c494842b08fe32ea02ec021001e1da401886ef14e604ac4f383c5146201740008021001e1da4518837f00621bbc5398a790dbe21b432789e703261b4c4c6876d0e7e1cf408281111416296c03e930f125624c4494893517862b9460587c716523e5430f807502f620b48b38f070462072423c925a80830084007876900621bbc539812b13ce0f1437b8377028606cc0a992a100d601745188001090a0084007876914b60f7c01886df10da1bbc53989e703261b4c53c898d0e7e0104215840f07fe13fc224807d261e24ac4948935045e11fc1ed8bc3154a302c2a18327015603243df87ac80bb000436982e314f101060008021001e1da42fa80310dde29cc53c86df10da193c36988f3077100c60008021001e1da453c8031008229b4052869107f20174323864b0c7a29ca02ec0010042003c3b48a790e9600044958bc500f200840958031014a1a4c14687210d2213241b283c507f2003c3b4804114da020c18e805d14e618f48e480af1c960dfc3d3866b168a0c52057c307049219ac04c405d80f200c4010812b014a1a4c14687210b761cfc007876914b624a460585430e462a944988ae512561a442648365078a064c1f5827b07be01045368083131a1cf43108b2900ba28c407a847f248638e43d881ff0fd10176183842100b902960188691004204ac03c80a5061e474c39084c909060d947338e4a8153008403e40a5804200c4041812b01431a4c038869080f31e74000802100621a440958693051a0f14009847508fa09540078769253e28c453c84c709560db41d6808300e211b40208a6d131a1cfc39e807914b601f44958929154a0c941938ad30436039407b8a0b2392035c53980bf0b921f84116817502ce204c203844880fb000400787690cf501e643380788083000401880830042003c3b48a7902561a4c348828d00824a7c518807d10ce2b7c3ce8013075a131c03cc0790abd01f60008021010600c4348812b001e1da452d807d07ea0c3c2008a790e8e059c5b5844880fb000401080310d2204ac349828d00fa0f1400984c7075a003c3b48041253e28c40418a790c2e4c0c5398fef0cfa287a03ec79d0083008409580310d260a3434884c90e420d946dc83c50c3a185c04c8677127900c60008021001e1da401883c90d6221b409580a100fa0102050c00114f2196c50f81c501310106010800f0ed2296c09580310d620f24050808315120004007876914f21d344948c0b01664c0a018c021025600c402080a187820262020c021001e1da434d80311462010404cc0011b15025e000937880830004010800f0ed229e487a886d14da020c095873d075a0f0c1e2801309561d348fe8fed126224a40ec8d61154a465c193809714b603dc0208075122e20b488d8232812f0004095807d8f4e255a020c00114f23fbc50f874d12522a9419380e50e7a47f449a87c7118a24c46b0892b1786181c4c68ad30fc203dc50583df080e101452787d501b2117c1ca8efc80630004010800f0ed229b434d8a7902561cf4020831f060e0f0494f803114e6022403789dd00ba32541a189290676302c072807c811300048b18a7880630004010800f0ed229e439e803122c5010600086b70d6a0084007876914f228c40208089143e453c8b886e9186e108c5b8821b0042003c3b48aa518160c9439183ad14b64b3c702408984a619a421b40418042003c3b48a3114da29cc02080010042003c3b48a790c961bf43a683b5076e24a4605808916924c3c25d80938db218444854089804204ac1d6800f0ed2086c190809700fb47ac52d404180020084007876914f229cc3258a3118a205b434d8083131a04ac39e80890e9a3fb44958931125224d4117822d17862b945528c0b0f8e18243038327118a039404983c3078a004c255807d14b603dc07a804080fb05b44c6886725be0c3c04e807d017e245406d8a4e812700840958093012f0d343ce872b1c421c82049c00f0ed2296c1e69043131a1cfc39e8a5b165211fa044c0010042003c3b48a3114f2086c7f6408380020084007876914f204ac39e828f0eaa317c6eb8a310d360eb404186e106fe2aec0448a6d2036458c0868a730c961d3458f892903ea2a9460f825c8113008400e812b051e126c5858dd701061b84007876918be0dfc26383c3075a1d5451886b1079221b458d91c9143e086c88a408380020084007876902561d545188a791bae2c2c00e828f0936131c1e183ad0422317c04186b1079221b458d91c9143e) (ReplayFast.packedGroup 6 0x11b436f8693018a021c0108c350a420b6c0f68069231230dc323866b0492020c05f874b12562f1406b8a4114da254c50f40d7970e008455640bf800229e451f80b3041634d2041c72110ce471c3ce405980421adc02c8083066a1c9c3138b3b0a422c1a041c021001e021c062869b010602fa064c5e9151902fe064861314b613bc05f40c9800200c453c8a6b14e229642f484ef1de5020e000805918a205b434d80c5010e00c4010800f0dfa020c06b8a7914d629c470385e9129625144a888530f8e032206bc11d02da00840078613131a29045368a7301ae02fc64a850f09ee13d44958bc50702239a06bca4f09d202fa041c00118a205b406280870042003c37e80db0106263453c8a6d14e62e94505874f126624d43e487c705ba339c2f3940f0b7e0372041c0010042003c062869b00b21b7c06b89671c0e252c5d7874f010628fa06dc6df075a1e742dd805901b6507c02140db80021b7c1d6879d0b76031434d805901ae259c06d941d14f1036e36f879d0b76021c010800f25522364495808319ce26cc64a8a0481af0004010800f01ae0eb43ce85bb182a4ccc9548ce710f228fc7498a2e81af00e43a7892b126a2e1c3e38e07148228c45d28c6c8073000401c40c981b2205a02cc69b0042003c06b861301b60d3439386df18a2032456f80d702da1a6c062808700421bf45368a3101de016453940ef931a14dc1a980310042003c070c64b0e9a24ac5e192590bd2182449a87c712522a94453917703fe081c45786cb0b9213dc3e086ab101621342c982f7281e12246398555029a160206dc0d70d36031404380310042003c06d861314da296c53984ef154d036e06b869b018a1b7c010800f1512036c31e842301c21ccc3ce85bb16e638c43098a5a81c31b7c30040db8dbe19ac3938d2f0f2a21143cb81bd09922c2c36140d78002314434d80c5010e00c4010800f0dfa29e45358e07129625444298c0d0f8e036c06b85e914e2038433480010dbe26ac7058a5881c300040438a6b0dfa1b7c062803118a229e4010800f0d36381c4a5885312a21f1c06d80d70bd229c456f834d0e4e016602c86e70025036e0b68021001e036600084f509ee13a44c483970732455447381ff040e073c3e0817c81af00040628a790d3600c477940c9a53e05a438e8720818b1acc64d87a117f60cbc36f818f277d02fe0188a73154e29b205dc5eb0bda162a054c92b0c42147c4cb88ae810f02fc197803101520a3436f86b118be021c05d869108da008400786fd018a0f14009847d169613940b3874f12562d44453857b079a3acc5928424818b408c36f86b10d2200846dc84c9255502fe36f86b10d2202a401086750c322cdc81040bb8dbe1ac434880a9017e02ea057cadf18be0a3400988670e4202ba05dc6b10dbe15243d086910152008405d879d0f6e03141e083c518be0dc41b1836d0026074c4338cc508fa131c23a855f0b6209549098190818b1b7c05d879d0f6e1ac405482ed20b502ee35886df0d2200842eb8db92045021e00086df0176032450481cf0d62152434880c5010e000435886df0a921e8453c803101520b4c390879d075a0e5c45b40c58042125425f872d018902ee36f86b10d22008405d8495097e120c33a82ae817700044c486df0d621a4423685f500421bf405d803114f202cc466888b1ab6364c4a780d71499032600089890dbe1ac4348846d015217d401086fd204a293405f80c9017600c453c80b3119a222c6c9894f01af0a9498340c98dbe1ac434886750042032205fc675004202fc064c495097e03161578482817f15a439a82d305520c04025846908d610d46dc40bb81521ac436f87a1261102ce0008021001e296427789ab006215ea057c47d098e51c42af40a98d624d62041c0010f421b7c53c8a090106073c2dd906c814b00c45c2408380020084007879d253e0eb401cc039147d01061fb861c8063000439e8021001e04ac3b48a7900621b4c4f386ef0dbe0f14539886d0c9e010418380a50682086c3188ae5272d01d6082842080bb09941358c5680830004010800f0ed2017401886ef008229b45398a790dbe21b4327873f00ea100420b8c01089101d60008075015e0084007876914f228c402e80310dde04ac0208a6d079229cc36f886d0c9e02c430e80010042003c3b48a5b00621bbc53986d314f226340418a1f007a02a2041c1f5010502c64f383c50dee1b4c39e874d12622b94317842307fe4a8434781b306f1020e0008021001e1da453c80310dde29cc36f886d0c9e1d440008021001e1da452d8a7900621bbc4f3804114da0f2453986df10da193c0c986d3131a24ac4988bc515ca0c6404180cb0346293a057c05d003a0084007876900621bbc09589e7078a010453683c90e8a0fdc30e86170cfa23b203ac0010042003c3b48a3106fe00c437b805d003a1bbc128804114da29cc53c86df10da193c369873d1a3a23a458f8a1f03ea19f4181405d8042003c3b480310dde04ac4f383c5008229b41e486f7061e017468c8075016228c405788670a2202fa058c30f06820cec125826704c21862057c0010042003c3b48a5b025600c44f383c500ba346404e86ef14e629e436f886d0c9e064c369898d11e6020e39e86310c5e37fc11787b080eb0084095803113ce0f1402e8d1901fe3e8c01f811680bb)) (q (ReplayFast.packedGroup 6 0x1bbc8e48c67037108563a789350f8e24c45728e9b02e216ec4e985bd0b8216fc5298655042a1cf40f48a5504aa09e47ca8a2506fe0c1c94f81f313cd095632a874f12562f145e1885b12ea24d43e389330f9224c4572861f0c8618dc446889903d6328492c81f508ae2f8c5a486d30436097412a8007080a05d4027839528ba179a12ac50f08160b844ff856f0b56007a0f5c9350f8e24cc3e484790d3e07ac8d581cd072a39d48c0421594a625d40b881e914aa265c10a8d011449085632a874f12622b9449586cb151a13dc0d2821483d31d1c702830f03d211f43994251a39a03d40d7807883a72c9c21481d301e509360e68c2283973fe40a588e681bb24cc3e481cf281e072c06e85e484932cc46e187810afe0a240a1837a80a329f40288746848711dc348408b8686022a117c49724e906f659881bd13aa49da0dbd043036d08869e18a3c843b138c6cc86f50d29086650389d3179d085e4fd819f146908561ed8b48842313ec825420d80d201fc277812b0c09082e2ac8b210aad069e0d3922e8407185c30e864703ea0a120fec24f01a907e62e08642829f0ed40a741ef926a1f1c8d5856a83db176439089df0ac230c425b93b7003d02d62b080b483d31044a2640af8d2602bc34841d58f8242bc33741d38cbe11e20e4c6510c9e036a026c67d0202012c02641519106213a01fc6651b66166c11f92190c2e1be41f98b0d02a2055c01f8340838b0dfc1cb87890129070e0348cbf1f4106f62b78bb4809f07340e3804e8377054437c8383056906e60a282490d261a6400e86bf099206120dbc4af09de10bc44b889b113e1fec07c8fb91dea15f20d8c48d038e177432185750af506be1c7888f010232bc92c41ab82b2158493a8b53096e07920d2c42d112e226c355822b0c2106864ef856102a2007c3ce86c1279a1c82015c7a1093e00ac390419d90ce06dc3998df88337185c30e867d127903de07b89a6833313a489c88d0832b1c44247871481771d0405d41918b7a0c22050cc5f0141063e0329132831b15dc2d940198aee006200dc5770035062e2bb8d56830b15dc241417f8ee200c454840118ee20042012c0250d9905f63b488b48047008c43f400380060ae2056c0ad16a905e62b48f14804f009c29f41758c1e1af20b7c7690db5056e3a2815a802b0054021416d81ee05d20b5c3830405059601286ec82c70f845be4029805224520b0c029118d04d61a1813480e30a3c038415d96d203620acc5ad219104f6186813c82ab0ccc037413ba1ea025209bca8100dd04d608481e910ce04d2045c04b0ce2022a09ac23f252e0cfc0ab843f258e06542af408b847e14043e8808b23823742099c64f0c6104b60848b6e8003000414141138002044a095c0011355045e000895482230004270410d800205ba085c0010269040e000935c81ff00049bf40fd80024d5a03bc00100ed03be0008c4481c300041a840db8002287206cc001131103160008a2e814b000453a4095800229e2043c0010f4d01fe0008a5880df000452640698002282202cc00114e100e60008a6a805f00043434021800229fa00aca3b169228e2008c031181d003e008801500b2031404386df0d2211b401c80310042003c0178a6d14b60f3453984ef25f63252017c0310042003c037806914aa16f4017406f8042003c76e8a53005f13bc017857a80d300c46b78c9480730004348846d006200840078a6b14e2296405985e909de2064466402f9ada233200ac069005e0d4c01c801504a614dc00880c5010e00c4010800f0dfa32e4018898d14da29cc518864b0bd21d344958929126a2f0c5e288a7115e1b2c55287c724be13dc2e4806f072a0384455940f0916124430581ff0f821aac405884d0aaa0bdc2c08c73029901be27b84e9163e07fc3e0884d131607340e788e680d300e400a8011018a021c37e8253006200840078069131a29045368a730702192c2f490b70e9a24ac49a8bc3178a21a445786cb0f8e497c63484e909ee07fc3e0865f107e21343f582c91316073c853406981ae2d8a01cc001002a094c00880c5010e00c4010800f0dfa29e45358397014a21e400083970eee252c4298a710bd2262418a881903fe081c06c87c1039a05f2017c0150dbe4a7c0378720802b016436f80151d1a008404380c5002200040178aad1296214c5d7852314d650fc51f402f800229e45208a6d1dbe287a00ac0010022031404380310dbe0084390879d075a00bc21a8733002605440dc81af14f600e4323844d08a24e8427284fb002a04e406080690002096a034cb8d15ba28ca01cc6df005e01640108039231201a424a894280731b7c02c8690805f1b7c390879d00fe00bc39980590dbe1a449b58038805f01fc36f8721018a025436f879d002203140438021001e054406d802f0abd036e02c86df10ce228c3488287007312fc4ed402f875a042401c802f0a4501fe36f87210f3a0eb43ca801100b2031404380210e5a01fc62f809501b6042400a40db80421e740a883ad0a0e005204ac7210f3a0eb40108ec108a615a400a407f8e421e741d6803110ce4e8403f80e50026134c23e810f012a32e45398a1f065628c204ac001006229e453583991439020e04a814c8023016404180110dbe317c2c780c5004218043348e8f168210cc39991891cce02aa041c0590b1e) (ReplayFast.packedGroup 6 0x13dc007862102422a144958929126a2f1455287c7166601e2094c38118d242dc0ff87c10cbe20fc3f582c90af2339c8534079966a28d4512838118d2254c6da81ff00f104865998a56808b0074580804500cf13ec66280ed016e2cca022c01d16021d3c4948c0b00ce003c310817102420112033cb010dde05c40b3820f0e46108c13791c918ce3a5c0a281b92456381403388490309048632a874f1252302c49586ef02e203b404e80850e7a1db451a8a210e46085c2b784231a12319c76340ed8e8e1bbc0b881f1266a48ac34c8067098e0612042c74f125622bc2f590d9178a216c49987c910d205740b8850f0fae1bcc3f58843010a0e04164831701bb1f6417090a6810b1d3c49588af0bd6057486c86c5101a24cc3e4892918162a944538171146a2884391824d239a1fe40a68582808b1d3c49a87c71252302c552815d13a628f452b8a2d1d5a1db41c090d31e9e2db46da80f5008901e6165851c80a705ac1c181bb02ae1e7421f92d10abd00be3d08b8f024235e200ec1711d36014c3a284fb02ce00bc06c803900fe029409580790042016400e80c50152075c0428e31117e30345e188db0f7e0322042c0a90bd210ac0b681b523d639fc45f88c3181a18b45e18d6111b63d4c3df804f0bc101e637787551bae2c2c06283ad0e660f1426381a92392036c10d820511c500be029816703ae13ec3a284e51d3605c4107874f125624a45e188a7154a302c03c802117fe00740428a67145247ac06e8722803b0a3c00e8e9b07821d542a98d1913ce1bd493a8abf0366110c20c91df06820cec6cc823701c200bc77c408580a6083c3a78929181605c4391805302ce139410784fb0e9e24ac5e188a712522a946058079010a3a6c0108bff03ae05c4076874f126a1f1c49987c91252302c4988ae51ac224ac5e2813d03ae143c42d85bd23d604c451585e9164e04fc2148f5301e61a6c0948789009e0dfc7ca41318e9e24cc3e481d7125624c45728929154a093460591eb0b7a2f1442d8423114e473407a8291162e12d40d3873d0af5021609e81310109069e2b7813d0096069c34d91df0f12366473d9274834f1d3c49987c912522a944988d6112562f0c1ec860728ae1f52076ca6f145a47ac06ec5c902d901e614781710dde48ac58583a308da1b840a185bd0af90196214825080a701e40ac856113be49d43998d21003e01943608052815309e457385c88107013c2f34081860e05aa03cc08302563a6c052807f007205c405480590042037445f88d91d5a039403c80c5060e0f041d38a7d06820cec125834319aa01a203cc4ef117e15042148b271d5a23d446c885d166217a406c850f0f8647342e4819f01ea05b40a7807900d207fc44786d30ade27540408e6303c9037674d808300fe02a401c80590bd2008409580a501b205c45e18bc501da031418383c114fa3a0c721809d1b8608f403480dd234a07fc0608c8b0c1503b674d80a517861efc2f4817109de036407687231aee303436b88db019103b674d8b310bd205c421182f100d215bc4ea8f31037a342406d8dc30b5e16b43c081f500960a2410e82bd08d2118c1368529226d03760e780dd0852336c39140dd8d56178446d8c0d19963ab407680e5071e3e9c1a040839d3605c43a7892b125224cc5e28aa50f9208540418a5314ae216c0548a5501ba289418383c114fa390c6e1823d0a5904a634d8b9881bb25d42e480c98bc2177c5d684db009d02a60f482eb0e8d020e10a874f12661f244948c0b154a24c4572892b178a3a6c0b891eb01ca020c39e8b3501ba00840548a67019228a418383c106820e9c53e833b04960d0c4d940c9966213bc2a08241033e18c450186d30ade27540de878103c902a674d80dd00421d3c4958bc501062cd439e80c9042a05c44948c0b23d6039427785410a1e02a418383c106820e9c53e833b0436092c129834302524c3c09fc74f1252302c2a08429126a1f1c49987c912562f0c0d781a7038e2fca094c4ef0e9e24d43e389330f922eec4948c0b12562f14502824d10b6073c07682e11b7e21940b1806d07ba04a45a340a99d360374010874f1256020c39e80c91252302c0b8821512661f24054874f1252302c0b884ef0a8210a4593892b178a2cd439e91eb12661f24552893115ca229c5e183530a1e1dc4126885b04a205cc68481ff01e61a7c23c859d18aa197c7dc826281532cc42778541084647ac0728b170ade27540de8f311a12370c3c0813f1431020e0b8874f1252302c8f5892b17863a6c06e802117fe020c5338d011252302c59384ef154a24ac51485c9239a03d40548801115d020e74d80dd00421d3c4958bc317fe032410a81711252302c8f580e509de150449987c9114e2f141a9850f21b2095418383c1068229f41248e831c86086c04e823d01062c9c21480f3261e1aac11c408389de150425a8a05049a216c2c280ed05c2020a12ac17109de229c45785e9145603d45b240dd8e9e24a4605817109de085412a854081931d3c4948c0b02e213bc10a8541084647ac07289330f9224ac5e28e9b130a29a4064873d10b62cc40f4802114de2c9c06e8a070ade06f44ea8f311a12370c3c08a1b027f07d461185df0512012c0e084d5057a04fc136846881933a6c534817109de150412a8021019229ba12ac42303d32a240b881e91a02)))) (q (q (q (ReplayFast.packedGroup 6 0x27b44f3401f8eda05249c8400d80b217a41c0876d01b201fc09584ef115e206c40a887911ea222c56a8f630106200c3df8739001a1a7c23c85910c3e0e3c2158be2801b17a440d888b115e243c47a909f0a0a1c5c43284890af50006003802f00b20074021803902e2143c062800101b6014401080a5001a01fc580804511ea007a022c043075e17a41c0876d01b22f0c5e28869115e1efc18a810303fe0112006c059018a010c05483af0bd20e043b680d909de1ebc40b88b9115e00340af8877109e08b447a816d01ea46ac18b8be301aa1fb41c74051818a00e42f4804302e21e845d482ad192e1b24496818704221db403f820d09de117c072800c805f00740038043007200bc418885d10f222fc03285ed0bd6003c37780a500ce02dc1d38077040a40b402d83ad043638148e4891d00a101de095807f0c4205c403b91c9084638c2033c0430702003c05280830c4203640628b01129232346da851d01ea027403f84fb01d901960078007003a010c0178879106200e40528079016e1bbc1d3806700ca036c816805b075a086c70291c906d60fac028c0510e8a0d02032c23f00c9019e310820500ce036a041c3b1214501e6003801d008600bc43c885d070205c43b680c5075e25246368c9907aa46ac0e0806905de0cd43778079109e2ce4081835b028609ec349922b0efa4ada03cc06901b6188401c850f062e0c540ff803b018a1db403f84ef117207f4119882b0fe100be3108007003a010c01c8bc512a6036c017806780ee019605b86ef074e4724163805080c709ec3c1402f800e00e400e804307022f1418a81ff040e254c06d886902e21db406c80c5075e040c1ad827b005e029403185eb228a17fc37787d90d32136c2368492805f35e43728369005d018e4348007003a010c1c081710eda03141d78103178a00e406c850f115e01160a3814b075e0e0427a85790fb2239c26d8da520ca31ba003c01d02e2143c3b88045000e28e4533876d0702003c0108a690e9a42dc4958931125224cc49a8bc510d21b2c6b08ae5154a302c3e487c718d23d8c031806500ce231463b82a3052e0ec40e780a306be18343f890a680cf31a4060838112fa05c40338cc502ae01cc8668a030aca04244e4407383ba156c00586ab05ea24141c78711032a1aba033c1dd12fa294c2de87231f82156c3d883b1205901967b183810eda25f49278f9509ee01943e080610c6e0a8c051406589de294c3b681d903b618d41af84230af2342c4d940618d56197c0308daa80c728e45e28c6912fa091c514801723b6093c4d1401787021db45e288690d9622bc63483171ff20d6c27b8579028e076c67386c50fe2511a00ac7c10fb220fc1c58592800f018c022801d02e2143c00780210e9a24ac494893317862f144348c0b0f922ffc003876d0702005c42d83170bda17a453793c501ba052c866809f1ff228148f583ad0686265c97284e6800f05c400e804500c60c7c00780210e9a24ac5e18bff126a1f1c49987c9177624a4605893115ca35844538bc50a1e28ec51e85e910b6005439f8065146a001c2de824d164e04fc002800903fe08ac7a9907f154601b4041800309e23f74385817680cb13ec53e8561003e068421886f70231001e39f850f0ee228d403285bd23d6093459380071f7203cc23c869f18aa167413140158e9a24ac51d85e9115e13942778a35002a07fc2b08276802b28ec2f4874d125622bc27784f70d962f0c5e28bff12622b9400586ab0cbe226c41380f1002a08c4039842d059900562778a3b002a4c3c36a842c80cb28d42de872323d609340e9401787023d3c0b8850f178a22bc42d8c69062e13dc27a81ff0f821b143f880650e9e21341c08933126a1f243e38f6313160f5c1d886370b7e005a031c01d008a05c42878063001e2c04010874d125624c449a8bc3178a21a457287c717fe216c04280790e7e13dc27a812900cd021639e85e90bd628ec14c9385070204748d581ca80f305c4457876d00cf28ec00fc4fb02e205642b089df00ce061400f86c103da30c42ac8fa30025019e4ef817102b206142b084fb0e8e07c40ad869908460e12032c1cd037d018e00e804502e21d3c0ae892b126224a44998bc3178a21a45728aa518161f24007802100ce01943b6838118d2018c0ff84ef0f822954512883f01520ebc85d40638e9e24ac5e2815d12522f0c4988ae512661f24007802100ca0e0418b81710eda302c04288af00c6265a032cc0b154a05c42878a35144228ec2de872300ca47aa033ca3d14ae29bc51682210eda2c9c36587e0808b00740b88621008a25f451c876d0702019c05b8a530e9e13bc2de892b12522f144578c0b18d20c5c0ee87231f820fb437985f280cf011400e8a390702003c53481710a1e2c041238a2900ce25f4529874f0b7a24cc0f787c9202d011600e8045016e1d3c4958bc5074e1bbc0b8807909ca13bc0288a3526ea2c0a03cc079016f13ec02940798dde05c428783a70e9e24ac498892912662f14434883518161f2459a807910b602dc3b6838116da254c457831701ba027c8f5820f142601449ba40dd8bd61db43eb86f30fd6210c06e82c8816f1bbc0b88a350e46108c8e4937504363b1c02d8a0e80f3003c0b88a3d14ae254c3918a1b08464b4a022c01d16020114272874701da02dc0b884f509de) (ReplayFast.packedGroup 6 0x5ec3b6924e80a7000400180270e9e24ac4988d6115ca24a460589331496291c0b889711492192c5e2885b00a6290c5dd811f060e016c2c880490326279c94f875502d21c841bf8abf24ea2dd41218fd9021e377a02dc4851ea649d4369816880930f0418387cd071e490c10d8c570682039408489fd01c2073c09382530091014e5238a490c9605c42de91eb027e0394921821b1b3a047a013c003063e05c4000862100a6009c02d874f006a24ac494893301a22d444538c0b0f92280c28680ed14a604d431d405b804e00040018771001e014c37780b702e21d3c4958b5100f6011459289330f9224a460588a7178a188418f805b10b6161c2ce880718aa017c3b680350a1a144c5d681df080e098c2dd929f1c0a06ec078405f80be2a3202dc621063e05c4286896d01da18ec52b40278002000c0138a4680a71394029853a804f0004013800f1495009e3a78929181624c441a8171004e47242118723019a290a013c21b047e016a001c0010ee2003c0b8874f02ba24ac4988929126624d45a888a71ac22b9455287c90f8e000c010802709d201ec03c8a2914d2299c01a850d175a17247ba85130c6e1834321880d01861cf43b681df01aa3f6c3d480c9080608b42de81a50c6903561c98b7503f647d435583e30af9030e3658467115d01e6013874f12562d44022807b09d2008449987c912622b945e280e70e7a216c01a850d00ae3dd4289893f07e224142038ca10d5a2eb4278895d14560ed41148fec804f00845118a471336292452580270e9e24a455285c9126a1f1c49987c912562f0c0e6824d23560e542f383dd175a0edc382870b0c6e353492c889908ad009e3a78929154a17244958bc510b624cc3e48bc3175a03242e081190c3e1ce40f585e7168605d41e883d3049e0c5a001c00f0e9e24d43e389330f9224c46b0892b178a2f0c494815d02e21884377802709d2288c52381551496000c0e691ab035a1782001c4f509ee13a43a08aa5175a000c26d8f530bbe17041e3400390b62a942c3859100ae197c3dc814f120a000c0ff80eb02460502013c6ef001e05c406180d50e9e24ac5a881710a261db403d86ef0c4224cc3e4892918160574007850d00f228a45348a39175a023c52980850e9e24a45528621078e24d43e389311ac2417409088650122053c1e7802716e9023e5d685130b7a1c8c8218033177d01e63a789330f9214344958b510a263dd401a91050e7a01ec3108931106a2f145e1892902ba011405684070f7a216c2c3859100ae05943f988a9120a01e429b80fb011e28b4555829d00762832047caa502460c9c8fe844480f322543a7892b16a2011449987c91252302c03c8bad23fa10bc091808e80f324cc3e489d314ae037403c85de82471a6c3568693175a09ec30f82290fc5035631080d50e9e24ac5a8807b126a1f1c49987c912522a94453893102ba039c5148a690a1a22bc7ba8513175a0f1c04283e71ac2417443280910e2a05840d881e103c60ed416840e78e9e24ac02f88ae81ab1d3c76c805f12661f244948c0b12562d440c88a5280bf1d3c4958bc516a2011442d90d90bd6059418c85f900bd030e377800f0e9e24a46058931106a05740b88a23148e292c073876d146603540618a4282431bbc56f8fed048a086c44092c7169503560078a4b0dde05c4391842301aa4722073c00f149618843a789350f8e24a4552892b10d205c445790d90bd604840738a32824305c43a78929154a302c49987c9001e292c4958bc510b6048452186ef126220d4061cadf0352030a090c5bd239a093480b80ba81cf0e041d780e71b69047e4cd8ce9146504766c987da823316fc0fc4103a68e2922079c9330f9224a4605892b114e2d4452a850d01db144c076851481e328d428680ed8b7a1c8c8f58f33023e06da073c08312920d740a5851c812712f404940dd92661f24a1340c38186023206acc670187086c02d40b78c8e2f7408940a39ebe405c2c3409f870242ec634407b89d24dea00cd2750746106c03d80191a31026e93086cb0be21894337408d88721912042c64717a6008203cc4af096208d203bc6430c3e164423c84091c5d019e2488cb080b728447ec805a80cb1fcc30f83b501f1014643284790e2101162748eb8805f190c06586aa800305c4017800108e61ae420e819b0d26279c74581a302023d1c37b81e70f1e07d4369819300a2031403280430eda0e04022807f09de04ac4db846d0af639444664051814a068c06d82f502021074088805901b2089c12c8831105e20cc5e28aa512220c5445985c90e261c52017c001005e107408084730d723d1c0d1819b022207d4349874d0da6279c4958931126a064c5e28d61106a1f1c59a8c69147628f450782f5241e43b412c84d9044a089c0bd89ee805f000420e80511e8e279c0fa802f0e8a08ec0f9402f9d36040435c81a3083a04447a381f50e9a24c40cd86cf00a2279c3c7913103ce01944948c0b1ac224ac5e286d3136e05c42fa8771005e1d1c5a58dc301360fe41498b3506320e540d580c11fc215bc0b98219011a43b465a84db1121019618393110681014635c8c5f0b56059c6e1802f8d721e241bf9275083e14cc0608202803b354457c40078186039c0914001801e001c052802f0042000400e8043007205c4006804589f629f42b081a1096e)) (q (ReplayFast.packedGroup 6 0x44144948c0b154a24c46b08a2b011e0f1c00e905d0b2100363a7892b178a000c5a88171000e13a42898401002a2cd47a381f5062a0e4c1bf8c690d72044401a80cb12661f242868f5b12522a944988ae5145a29bc51e85c9226200346ff879b0956135c009816503e60f7c187400d812600cc2f085df0966013a003c0010e9e24ac5e28b35126a1f1c4988d61002a000c2fa81710ee229245258137000e003485b8315018207d47a38f8f003628cc3b68f630d96104c0ab8d410e8e117422c867d249e28449ea82f511660f7403981c1013a011c09c401b80063e3c7a386b9060e0f043a38041003637e411791de803702e41a0920d23610036001817100020dfc1c08ffb14660c1c1e08bdb0e8e07cc6fc80bd0306006a003c015000204dc5258a490e9e24ac5e28b35126a1f1c49987c9177624a46058aa5000605c451185c90d72016c85b83150b4e07d47c7806103ba3d1c2f7800713fa017c053800d075e44c4519405f849a017a006ca231486029c39083ad0f3a279c083844708b20032030c003000205c400a874f125624c45728bc5144624a45528a4900b60c540fa8f8f0b4e04dc85b86b9149624d43e38067151a13bc6a08ae3014e0ebc5198061061e01b63698a8a80b700041c0805b1465019e001800102e200543a7893115ca288c52486b914961db4519805b16ea07d47a38f8f00c21b4c34880a11516125c187867d24ea0ddc1d6810280c304cc33e892080bf16f4593819f1f82031a02dc003000205c400a874f125624cc3e48bc5166a24a45528a490b921ae4525837f072a0e4c06485bb0b7a17045218739033a179c0e7817913f9012e0018171000228f450383c10d721d1c7a391310c2e01740f388ed0682011e084818a807f000c35c86ef007e41f200ec7f509bd00560b8874f12562d4400a84e90a26100400186b90dde00747a3402780ce22441c98e3c802b0054011d2fd0005001e0e780070f8a19bc3558637023213642f2401580021d3c4948c0b000605c429d8a430b7a150421186631f6d003622984b70ab9000e007800102e2000c01c8015014a0084011806f09d2012c4188879117e2364006802b014a05c45d6850d00b2017c06c8865004e016c2c980690f9e011c0e880db040a097a02fc69f0812456c022405b89d2073c06884a90a4e31dc102806c80a31b4c921821b13e100360b88bad0a1a036403f812b001a335c5f691eb1e66010c03480e509b60c1c1e0833b068221941a1821b01b6081412c404b800205c40018039002a0294010802300b201bc2748b51178a01ec56385130f161ef434d831506fe0e040218029860e2f6c2a981f300e2279c348402380b201bc27480d9018a02a4015802311b214345d6861f004e161c03b8b590089009e3df8b4d10b5008e03784e9005602a42f480d917862d44056878b0f7e2b1c289838108f200a43de883b045a1e9200ac0030002003c0b8806f007200543ff883110ba21e445f88d9121e009c066807f02562fb466b802300d2022c0894023814a2eb428680d900fe04ac66b8f330bc201a426d81150116036c102825f00460964023861f05961f341c98590804f0294310817100de13a401c802b004e191c089804901de00ec26e80691d0e070a024c4e9018a00ac5d6850d01b201fc095896b1e6647ac2a0806909aa136c07a8423009611942008cb1116222ec441885910b6164c2c380bb1132201c7b0842f0eda0fa40a6857c8057034c1ca8b54804f03140528171175a143401386210072036437783c71ea6014430f808d076a307a013c0c5014a05c40378bad0a1a188401c80d900fe04ac4b58f3323d640d426d80f5084647241e3821b00a201941924015814a18840b884e9007203645a88bc500f601148828ac70a2601a43de8407002a0c7c04580db0226254c17a87d300861f343fa88970102011c03f812b04be20bc41b8c0b0f9214345d680f9201d005601c87bd178a2f0c062885b062a00a41bf838103ae17b402180150c12191c08986ef035218f41e284330155005634d86ef0d2609ec3f4821b043e18fc33880da8007009c00a80030056003c0b8874f12562d448828a0309d2144c7ba89330f92143401a8a67164a24d43e38929181624c457288351ac22f1418f8a690042002c024876d14720c1c1e0805314a6042491d8341142e4e9410d88b30c6a09641f081f706260182029cbad09d2144c2de91eb208600cc17d822b02c101264988d6102e224ac5a88b2514ce24cc3e4850d1eea13a42898a6900420124005c5ef0be21aac005838f11264852024c17109d222ba015c015004e000c0b88771001e1d3c4958b51008a01ec59284e912661f244988ae5106a2f145e1831f004244142868f750a261ef4203885b015a017c39e8ca111562eb414e84f114320b1407940158002009c3a789350f8e24cc3e48bbb12622b946b0892b10d22f14001831f02e2291c4cd8a490c96014c39f853b10b600ac5258049002a07348d583950bc22eb47ca83150af204640bd81ff107a0b22024c50d02e10056000817112e214ec5e2885b09ea1cfc3258869009228cc6348017076207fc2e5801509ae18da024c0010056292c4b8805b0b220122029c00f0002291c0138a490c96266c3a789350f8e24cc3e4893115ca000c18f81711496014c0e691ab072a17845d68f950b82) (ReplayFast.packedGroup 6 0xac200bc00102e2143c27d89670ac2082c25b895714824ccc00b40158c96004c007874d12562f0c5ff800502e2192c3a6892b170e38ec2f48bc3002a3f244948aa512622b9400e8e1d27a21ddc2c9859902fa0dfc4218a570052006c51687c103fe08b46ff83250fd20b3c1404029860e01440b44023800a22ba00ec0050d4e346a00dc0051d6d005600286a90eea0a84304401382e2004c37780150036191c31e8e23084600dc529401b80020014009936314d9005600080050026003c5348a6d02164d8a009c00500262a4400a4019800206a41e28096802b000400986fd0032006c0008a851252302c55286fd02e2296c39184230029006e0438bd6803300040098655150a24ac5e18929154a05c4005850f143e1bbc00c80891e9a1d0400d863b14622ccc713808c8037000449987c91252302c3108a5b0b7a1c8c1ec945702c5006637781710d36163c349846d003218ec0a2808c8033000400288a715c2296a00ac0012392086c11f8097175628c2009c17100320054007861302e217dc37780850026295a00ac019002a05c200cc001001e29da00ac74d024a24aa009c17d0e9d002e007800b0072004c01080a50002001404a806f00b217a434e90d50ee6252c4758d9317420fc40b8854b00dd004e0008005001600e404a800f014a1a740378773129e1f244a58c0d10be364c3108171220a01a456180db0ce200ec045804880230e741038e5080170014000800f05f200040028007001600363a7892b170e0042005c001001e04ec03e89330f9224ac53b898d02e200143a988a7178a2d44274803500f601145d68f75180224fc1f88407062a19bc1c4880b114203a2003ccb914d900160008030800701fc277851500dd00060078001000e01bc00185f50ee2029400286b9007e004c005883110f222fc46c890f002a006c15182f302e22eb4021800d07021db402c84e916aa020c1ea83dd09520c5406583ad00d2213c00c85f1102d006e00380a50ee2000400185f5000a1ae401f8013001621e445f88d9121e00540b8806f1062010c02c82f3175a00341c084e916aa020c1ea83dd01a2032c1d68069003209f40fd82a70629006617980d9022e0f7c0ab801900fe042491d834101b6072410d820104b1006627490a11e6500560b8806f008600541c0876d014a13a406c80191122136c248848b248a3ccc2ef85130382073c03f85bb116201a44b381091672220c2c1814302361a4c031879c803301bc021801500b20294006838109d203645aa808301a21ce40648069138204ac0e880da802b0e040e6807b01a6051c08e400b800e00140098043070205c4001800100de13a4005401380061ae418383c11c8600a41d183a900061ae401483c1060e390c3a3803f003605c4000805d11da0064109812f03150036286801f1672235a002c007014a05c4000806f09d20364062800500860e041d78b55001a3da442e887911b232347b1808307aa2eb431b861f05e61fdc05185bd20a1001600186b902e20004003806f09d2031401580a501b20d4c898800516aa03440658069001a217443c88bf11b2243c2868bad002a015414982f301220f540e083ad076a053c31b8809113e1fdc0a6801d0a6e008c39080fb00b24aac3cc879d0652004c1138107032e036c0a982b6803b01540b88bad09d2036403f812b1e6640d4211801d00b2428421481fb08e20c540a8857c803b1bbc3318c67086d00560038171000201bc5d6850d09d200ac06c80030bea1dc401985370046007402c85910b92121431b92750fee010407d822d065100360b88001000e01bc274800300172d445e285131e920c52002c007018a029400a885d10f222fc46c890f000e05c4000806f175a14341c984e90056036400185f50ee2002c0028009006614dc011800d00b2136c1ed85e7079e0c92005c00702e200040378bad0a1a000c35c81c507260dfc274802b01b217d40208ac7117621643bd81f500163d1c7c7848509b6191c0c685e703060f4c370871500da0272020c00702e200040378bad0a1a000c35c84e9005617d43b880330046067402c8b4b0b920f7c08b4033975a143427480d900fe04ac66f91eb1e66028c064806509b6387c71c85c9064a16444488711044623fc32e40158006001c35c81c502e2000403784e916a2144c20080030d72185c0b880010cfa066c07188a309321ccc292818c801b00142c880910fea053c32181cf01f608a4191400b8b2216640a7864310460c941118208800f003c000874f12661f244948c0b12622b944958bc516a2005400185f502e2001c2748035220a143406585130802002c18f86b91e8e044430b81f518d20c541bf8b2d1ff600340198053008228d446f89fb021212640c681830312046c3928693127a04b41764041860e0f0402e8cbc80671d3c4958bc500062d440b8800709d2144c2008f4703ea0c541bf8c690d72002c18f801501e628ec0ce8d00801b012c1838a3c80171d3c4958b5102e2001c2748513080200d406589330f9214348828bc51eb62cd44948c0b154a24c45728d61002a000c2fa86b91e8e04440fa8c69062a0dfc1c9800d0066002c457804100a627e45108a25033a2d2c05880ae80832eb41c98035019614342e487390f523ccc2f38dff079e1c02019c74f12661f245d6892b16a213a428980350196))) (q (q (ReplayFast.packedGroup 5 0x3c032401982e20094018804100fe003c4af894b1b2631844a887c7128a2ce460684ef00b202941cb80d9063e019c00f808300e2032c2f785f100ee1ec435584c10fea4032004c037128900060b88025008201fc2778059001e029401883970022002407f80430002252c4a6894512a200b42368d611672220c3e3841d007607d400f80730106237c30d85ef0be2052c34d86470032045a012c171001e001c2fa8025001a00d400d801d0052193c541892b126224a45a88d6118160f240208017164e01ec013837f07020e4c00983c1060e01946fc86d313ce01d40c9804700b61cba013c00f001a007400d8a8312562d440b880250052010403d80171252302c593864f000e24c46b08bc5006a17d401780130782019436989e70326009c397402f950624d43e3892b10d22f140b884e9008a007c041805f062e17c40174025800e003c0048025003600740098a83070224ac5e283c9062a07d477d4041801e00ac4b34025800e00240278025000e002454180d712550096003806300130c1c1e081711d0634040b387551bf2346437a805303020614020400380de01fc277803100063f2494188bf11b20642001c12b00fe01bc274803101b232c4001937b158e0024954816f117e236425c804a80131a8c3528057112610340049043152e0092035c07f02e200c402686c7034601a4680869b018a4aa416c4067871a0152031c00f1f9a28f201ec66304ae3ff421c856918921be43908ad68047089c4958929007a008c55286d501ee0ca202dc4911121013e7e68a3a8083063c0354019a43e018c0b74011800e00e40b88031001e029470e894b0d3a002c2878011072e23dc72880db03fe00ac052804100b2006419a404182e200c470e894511062ce44a68d611296332c475869d01b217a40278e2f0a0a0104021804900ce12241f1889d0f6501265ce89570e6612dc02d404180821f04339883f00910016002809e80f3001404d4077800a0752039c00517dd01c600281988003000405f406d80024cca033c00101650196000809880c7001406f4025800a0092030c00513e9017e00286ca80bb00049c9405b8002043202ac005108d014e0008e6680a300147d7404f800a37a2025c0051e4d012600282c8808f00049eb4045800a493a020c0051de500fe00091728077001440c4037800a205a01ac001131900ce0008a308063000404a402b8002021a014c001149d00760008a768037000453940178002296a00ac001143d004e0008a40800f000400280070002004c00a8a7302fe003c5374015800200140b880130016192c2f4800f0e9a24ac5e18b8717fe005404380172072) (ReplayFast.packedGroup 4 0x1f1c06580d10cbe1aac40e87f50012004c311832506520edc0a7858901f5004e2f880150412268c0099158802b423c91280138daa053a004c6a30d4a0592001c00500b2003c05280030042072405a806b0025000e0008005018a016400780a5006205c4001807f09de002401c80151296214c42f803b22aa07d48e685c901b200c420e861b0c3a19f434d80db22b21eec36a8636802b00140b8895f0061004e00280010062003c0528059018a05c403f84ef001200e407e80431f920ebc42e8ad3009a01a2004c5e900120e6a001c01100060004002800f006202d407e4005800205c40078013001a00d400d801d005200cc54184e9125624a45528c0b0b92001400b8b27074a01e431b40138002001c0b8800f001a00d400d801d00662a0c002801709de0f2401181a30029001600680050702000c0094005801a006c007801d0c9e42dc000800d0066006c007801d150624a455285c902e224ac02f8869178a00d4001801300da00fc002824f045a033a001c00f00560122000c0250082016400780a5006205c400c86490002257c4a58d9300050066012804100fe016400780a500620e5c0b8800100de257c4a5894d1b26332c6b08c6100d2006402183c1060e007c36989e7242e4894082833b00e201541a185f102ca036c17a8194803f)) (q (ReplayFast.packedGroup 2 0x1a4008803d0001000e0018010800b00340028029001e002400b874f12661f244948c0b12562d4402e801d000e17d40008621011e05c2004c00125fa001a002c00700070404000c00f02e20004002803101b20e5c0528059018a000c005806f0bea257c038894b129a254402880610bde17c442f8c0d1ac2) (ReplayFast.packedGroup 1 0xa00c41cb8171000601bc468894f0f92252c6068d93002217d4000807f032201c2000c005000601bc018805101a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314427 : (runProg 6 (evenMask 217) (s2314427,get4 s2314427 0) p2314427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h25 h26 h28 h32 h44 h46 h48 h58 h59 h64 h90 h100 h113 h117 h122 h123 h125 h127
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314427 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3434,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z856 26),Z4023,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1693,Z2554⟩,⟨⟨(R u71 Z310 71),Z3619,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1028 u5 5) u53 53),(R u117 Z1895 117),Z2691⟩,⟨⟨Z503,Z3811,Z503,Z503⟩,(R Z1210 u96 96),(R u121 Z2100 121),Z2862⟩,⟨⟨(R u70 Z667 70),Z3927,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 (R u26 Z1482 26) 32),(R Z2300 u46 46),Z3200⟩⟩,⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨Z902,Z4063,Z902,Z902⟩,Z1744,Z2594⟩,⟨⟨(R u1 Z373 1),Z3665,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1074 6),(R u70 Z1947 70),Z2766⟩,⟨⟨Z529,Z3839,Z529,Z529⟩,Z1339,Z2150,Z2890⟩,⟨⟨(R u7 Z701 7),Z3950,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1516,(R Z2328 u125 125),(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3522,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z4088,Z935,Z935⟩,Z1789,(R Z2643 u113 113)⟩,⟨⟨Z421,Z3719,Z421,Z421⟩,(R u7 Z1113 7),(R u71 Z1991 71),(R u117 Z2788 117)⟩,⟨⟨Z579,Z3871,Z579,Z579⟩,(R Z1374 u123 123),(R (R Z2191 u44 44) u59 59),(R u57 Z2926 57)⟩,⟨⟨Z739,Z3974,Z739,Z739⟩,(R u127 Z1573 127),(R u48 Z2386 48),Z3333⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3577,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z979,Z4136,Z979,Z979⟩,(R u100 Z1846 100),Z2675⟩,⟨⟨(R Z471 u90 90),Z3763,(R Z471 u90 90),(R Z471 u90 90)⟩,(R u71 Z1153 71),(R u100 Z2049 100),(R u117 Z2835 117)⟩,⟨⟨Z622,Z3903,Z622,Z622⟩,Z1455,(R u100 Z2251 100),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z808 1),Z3998,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u1 Z1644 1),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3443,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,Z4029,Z868,Z868⟩,Z1710,(R Z2563 u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3627,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u117 Z1039 117),(R u6 Z1912 6),(R u117 Z2729 117)⟩,⟨⟨Z510,Z3824,Z510,Z510⟩,(R u121 Z1257 121),(R u121 Z2107 121),Z2872⟩,⟨⟨(R u70 Z674 70),Z3933,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u26 Z1486 26),Z2304,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3501,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z909,Z4070,Z909,Z909⟩,Z1760,Z2607⟩,⟨⟨(R u1 Z386 1),Z3690,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1086 70),Z1952,Z2771⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3858,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),Z2161,Z2899⟩,⟨⟨Z709,Z3958,Z709,Z709⟩,(R (R Z1530 u90 90) u96 96),Z2363,Z3317⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3545,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z945,Z4117,Z945,Z945⟩,(R u100 Z1829 100),Z2648⟩,⟨⟨Z428,Z3733,Z428,Z428⟩,(R u7 Z1124 7),(R u71 Z1999 71),Z2793⟩,⟨⟨Z596,Z3875,Z596,Z596⟩,Z1421,(R Z2196 u59 59),Z3052⟩,⟨⟨(R u32 Z751 32),Z3980,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u127 Z1579 127),Z2395,Z3341⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3591,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z991,Z4149,Z991,Z991⟩,(R u100 Z1850 100),(R u100 Z2679 100)⟩,⟨⟨Z478,Z3776,Z478,Z478⟩,Z1163,(R u57 Z2070 57),Z2839⟩,⟨⟨(R Z631 u69 69),Z3909,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1460,(R u100 Z2258 100),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z824 65),Z4004,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1653 1),(R u57 Z2490 57),Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z4037,Z884,Z884⟩,(R u100 Z1721 100),Z2579⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3635,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1051 u69 69),(R u6 Z1924 6),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨Z519,Z3828,Z519,Z519⟩,(R Z1263 u90 90),Z2126,(R Z2881 u64 64)⟩,⟨⟨Z682,Z3940,Z682,Z682⟩,Z1491,Z2311,(R u127 Z3247 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3509,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,Z4075,Z919,Z919⟩,(R u100 Z1774 100),(R Z2616 u59 59)⟩,⟨⟨(R u65 Z402 65),Z3707,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1095 70),(R u7 Z1967 7),(R u117 Z2780 117)⟩,⟨⟨Z563,Z3862,Z563,Z563⟩,Z1351,(R Z2167 u122 122),Z2906⟩,⟨⟨(R u71 Z721 71),Z3962,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1536 32),(R Z2376 u112 112),Z3321⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3564,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z950,Z4123,Z950,Z950⟩,(R u100 Z1835 100),Z2654⟩,⟨⟨(R u26 Z437 26),Z3754,(R u26 Z437 26),(R u26 Z437 26)⟩,Z1132,(R u71 Z2004 71),Z2805⟩,⟨⟨(R Z604 u5 5),Z3879,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1427 u90 90) u96 96),Z2209,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3986,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1595 32),Z2421,Z3372⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3610,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z999,Z4155,Z999,Z999⟩,(R (R Z1875 u5 5) u53 53),(R u100 Z2683 100)⟩,⟨⟨Z486,Z3783,Z486,Z486⟩,(R u32 Z1174 32),(R u57 Z2078 57),(R u117 Z2844 117)⟩,⟨⟨(R u6 Z638 6),Z3917,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1468,Z2265,Z3158⟩,⟨⟨(R u65 Z835 65),Z4010,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1661,(R u57 Z2503 57),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3483,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z897 u90 90),Z4042,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u100 Z1730 100),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3645,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1067 6),(R u70 Z1940 70),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z525,Z3832,Z525,Z525⟩,(R (R (R u26 (R Z1293 u25 25) 26) u28 28) u58 58),(R (R Z2142 u46 46) u58 58),Z2886⟩,⟨⟨(R u7 Z694 7),Z3944,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1496 32),(R Z2323 u125 125),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3515,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z4083,Z928,Z928⟩,(R u100 Z1780 100),(R Z2620 u59 59)⟩,⟨⟨(R u65 Z409 65),Z3713,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u70 Z1102 70),(R u7 Z1976 7),(R u117 Z2784 117)⟩,⟨⟨Z575,Z3866,Z575,Z575⟩,(R Z1370 u123 123),Z2181,Z2910⟩,⟨⟨(R u71 Z729 71),Z3968,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1545,(R Z2381 u112 112),Z3325⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3570,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z973 u28 28),Z4129,(R Z973 u28 28),(R Z973 u28 28)⟩,(R u100 Z1839 100),Z2662⟩,⟨⟨Z451,Z3759,Z451,Z451⟩,(R u71 Z1146 71),(R u48 Z2019 48),(R (R Z2830 u53 53) u63 63)⟩,⟨⟨Z613,Z3898,Z613,Z613⟩,(R Z1449 u25 25),(R Z2219 u123 123),Z3097⟩,⟨⟨(R u1 Z795 1),Z3994,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u32 Z1611 32) u64 64),(R u127 Z2427 127),Z3378⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3615,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z4165,Z1003,Z1003⟩,(R u117 Z1886 117),(R u100 Z2687 100)⟩,⟨⟨Z495,Z3789,Z495,Z495⟩,Z1190,Z2086,(R u127 Z2849 127)⟩,⟨⟨(R u6 Z650 6),Z3921,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1478 u125 125),Z2289,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z849,Z4017,Z849,Z849⟩,(R u65 Z1679 65),Z2545,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3437,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z858,Z4025,Z858,Z858⟩,Z1698,Z2557⟩,⟨⟨(R u71 Z311 71),Z3620,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u117 Z1034 117),(R Z1900 u69 69),(R u100 Z2692 100)⟩,⟨⟨Z504,Z3816,Z504,Z504⟩,(R Z1213 u96 96),(R u121 Z2102 121),Z2863⟩,⟨⟨(R u70 Z668 70),Z3928,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1483 32),(R Z2301 u46 46),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3495,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z4066,Z903,Z903⟩,Z1746,Z2598⟩,⟨⟨(R u1 Z377 1),Z3668,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1076 6),(R u70 Z1949 70),Z2767⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3840,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R Z1343 u25 25) u28 28),Z2154,Z2891⟩,⟨⟨(R u7 Z703 7),Z3951,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1517,Z2360,(R u127 Z3295 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3524,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z4113,Z937,Z937⟩,Z1798,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u26 Z424 26),Z3721,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u7 Z1116 7),(R u71 Z1993 71),Z2790⟩,⟨⟨Z580,Z3872,Z580,Z580⟩,Z1409,(R (R Z2193 u44 44) u59 59),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨(R u32 Z745 32),Z3975,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u127 Z1575 127),(R u48 Z2387 48),Z3335⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3578,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z980,Z4137,Z980,Z980⟩,(R u100 Z1847 100),(R u100 Z2676 100)⟩,⟨⟨(R Z472 u90 90),Z3764,(R Z472 u90 90),(R Z472 u90 90)⟩,(R u71 Z1155 71),(R Z2061 u112 112),(R u117 Z2836 117)⟩,⟨⟨Z625,Z3904,Z625,Z625⟩,Z1456,Z2252,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z811 1),Z4001,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u1 Z1647 1),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3445,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,Z4030,Z872,Z872⟩,(R Z1715 u36 36),(R Z2565 u58 58)⟩,⟨⟨Z315,Z3629,Z315,Z315⟩,(R u117 Z1043 117),(R u6 Z1915 6),(R u117 Z2730 117)⟩,⟨⟨Z512,Z3825,Z512,Z512⟩,(R u121 Z1258 121),(R u121 Z2109 121),Z2875⟩,⟨⟨(R u70 Z676 70),Z3934,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u26 Z1487 26),Z2306,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3503,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z911,Z4071,Z911,Z911⟩,Z1763,Z2610⟩,⟨⟨(R Z391 u25 25),Z3692,(R Z391 u25 25),(R Z391 u25 25)⟩,(R u70 Z1089 70),Z1958,(R Z2776 u53 53)⟩,⟨⟨Z555,Z3859,Z555,Z555⟩,(R (R Z1347 u28 28) u59 59),(R Z2164 u122 122),Z2900⟩,⟨⟨(R u71 Z714 71),Z3959,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1533 u90 90) u96 96),Z2365,Z3318⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3546,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z947,Z4119,Z947,Z947⟩,(R u100 Z1830 100),Z2649⟩,⟨⟨(R u26 Z431 26),Z3735,(R u26 Z431 26),(R u26 Z431 26)⟩,(R u7 Z1127 7),(R u71 Z2000 71),Z2794⟩,⟨⟨Z599,Z3876,Z599,Z599⟩,(R (R Z1422 u90 90) u96 96),Z2197,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u48 Z752 48),Z3981,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1581 u96 96),(R Z2408 u63 63),Z3351⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3593,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z992,Z4150,Z992,Z992⟩,(R u100 Z1851 100),Z2680⟩,⟨⟨Z480,Z3778,Z480,Z480⟩,(R u32 Z1168 32),(R u57 Z2072 57),(R u127 Z2840 127)⟩,⟨⟨(R Z632 u69 69),Z3910,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1462,Z2259,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z826 65),Z4007,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u1 Z1655 1),(R u57 Z2496 57),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z892 u90 90),Z4038,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u100 Z1722 100),Z2583⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3641,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1057,(R Z1926 u46 46),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z521,Z3829,Z521,Z521⟩,(R u26 Z1286 26),(R (R (R Z2138 u44 44) u46 46) u58 58),(R Z2883 u64 64)⟩,⟨⟨Z686,Z3941,Z686,Z686⟩,(R u32 (R u26 Z1492 26) 32),Z2313,(R u127 Z3257 127)⟩⟩,⟨⟨⟨Z88,Z3510,Z88,Z88⟩,⟨Z921,Z4079,Z921,Z921⟩,(R u100 Z1775 100),Z2617⟩,⟨⟨(R u65 Z403 65),Z3708,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1097 70),(R u7 Z1968 7),(R u117 Z2781 117)⟩,⟨⟨Z567,Z3863,Z567,Z567⟩,Z1354,(R Z2168 u122 122),Z2907⟩,⟨⟨(R u71 Z723 71),Z3965,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1537 32),(R Z2377 u112 112),Z3322⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3566,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z4125,Z951,Z951⟩,(R u100 Z1836 100),Z2656⟩,⟨⟨(R u26 Z440 26),Z3756,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u71 Z1139 71),Z2005,Z2806⟩,⟨⟨Z609,Z3881,Z609,Z609⟩,Z1428,Z2211,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3987,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1601 32),(R u127 Z2422 127),Z3373⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3611,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z4156,Z1000,Z1000⟩,(R (R Z1876 u5 5) u53 53),Z2684⟩,⟨⟨Z487,Z3784,Z487,Z487⟩,(R u32 Z1178 32),(R u57 Z2080 57),(R u117 Z2845 117)⟩,⟨⟨(R u6 Z641 6),Z3918,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1471,(R u100 Z2269 100),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z840 u113 113),Z4011,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u65 Z1670 65),(R Z2511 u53 53),Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3486,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z4044,Z898,Z898⟩,(R u100 Z1731 100),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3651,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1069 6),(R u70 Z1941 70),Z2753⟩,⟨⟨Z526,Z3833,Z526,Z526⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),(R (R (R Z2143 u44 44) u46 46) u58 58),Z2887⟩,⟨⟨(R u7 Z695 7),Z3945,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1497 32),(R Z2325 u125 125),(R u127 (R Z3262 u123 123) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3517,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z4084,Z929,Z929⟩,Z1783,Z2639⟩,⟨⟨(R u65 Z411 65),Z3715,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1103 70),(R u7 Z1977 7),(R u117 Z2785 117)⟩,⟨⟨Z576,Z3867,Z576,Z576⟩,(R Z1371 u123 123),Z2183,Z2911⟩,⟨⟨(R u71 Z730 71),Z3971,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1560 u63 63),Z2382,Z3327⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3572,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z975 u28 28),Z4130,(R Z975 u28 28),(R Z975 u28 28)⟩,(R u100 Z1840 100),Z2665⟩,⟨⟨Z454,Z3760,Z454,Z454⟩,(R u71 Z1148 71),(R u48 Z2025 48),(R (R Z2832 u53 53) u63 63)⟩,⟨⟨Z616,Z3900,Z616,Z616⟩,(R Z1450 u25 25),(R Z2220 u123 123),Z3098⟩,⟨⟨(R u1 Z798 1),Z3995,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2430 u112 112),Z3380⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3616,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1004,Z1889,Z2688⟩,⟨⟨Z496,Z3791,Z496,Z496⟩,Z1193,(R u121 Z2093 121),(R u127 Z2850 127)⟩,⟨⟨(R Z656 u46 46),Z3922,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1479 u125 125),(R Z2297 u46 46),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u26 Z850 26),Z4018,(R u26 Z850 26),(R u26 Z850 26)⟩,(R u65 Z1681 65),Z2547,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3439,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z860 26),Z4026,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1699,Z2560⟩,⟨⟨(R u71 Z312 71),Z3623,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1035,Z1905,(R u100 Z2693 100)⟩,⟨⟨Z506,Z3817,Z506,Z506⟩,(R Z1214 u96 96),(R u121 Z2104 121),Z2869⟩,⟨⟨(R u70 Z670 70),Z3931,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1484 32),Z2302,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3498,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z4067,Z905,Z905⟩,Z1757,Z2604⟩,⟨⟨(R u1 Z379 1),Z3670,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1077 6),(R u70 Z1950 70),Z2768⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3841,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R (R (R Z1344 u25 25) u28 28) u59 59),Z2156,Z2892⟩,⟨⟨(R u7 Z704 7),Z3952,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1528 u90 90) u96 96),Z2361,Z3301⟩⟩,⟨⟨⟨Z141,Z3530,Z141,Z141⟩,⟨Z939,Z4114,Z939,Z939⟩,(R u100 Z1827 100),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z425,Z3722,Z425,Z425⟩,(R u7 Z1118 7),(R u71 Z1994 71),Z2791⟩,⟨⟨Z586,Z3873,Z586,Z586⟩,Z1410,(R (R Z2194 u44 44) u59 59),(R u121 Z2944 121)⟩,⟨⟨(R u48 Z746 48),Z3976,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u127 Z1576 127),(R u48 Z2389 48),Z3337⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3579,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z981,Z4138,Z981,Z981⟩,(R u100 Z1848 100),Z2677⟩,⟨⟨Z474,Z3773,Z474,Z474⟩,(R u71 Z1156 71),Z2064,(R u127 Z2837 127)⟩,⟨⟨(R Z627 u69 69),Z3905,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1457,Z2253,(R Z3103 u123 123)⟩,⟨⟨(R Z814 u25 25),Z4002,(R Z814 u25 25),(R Z814 u25 25)⟩,(R u1 Z1649 1),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z4033,Z875,Z875⟩,(R Z1716 u36 36),(R Z2566 u58 58)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3632,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u117 Z1045 117),(R u6 Z1918 6),(R u117 Z2736 117)⟩,⟨⟨Z513,Z3826,Z513,Z513⟩,(R u121 Z1260 121),Z2112,Z2878⟩,⟨⟨(R u70 Z677 70),Z3935,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u26 Z1488 26),Z2307,(R u127 Z3245 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3505,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,Z4073,Z913,Z913⟩,(R Z1768 u36 36),Z2613⟩,⟨⟨(R u65 Z396 65),Z3696,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1091 70),(R u7 Z1962 7),(R Z2777 u53 53)⟩,⟨⟨Z556,Z3860,Z556,Z556⟩,Z1349,Z2165,Z2902⟩,⟨⟨(R u71 Z717 71),Z3960,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1534,Z2372,Z3319⟩⟩,⟨⟨⟨Z188,Z3547,Z188,Z188⟩,⟨Z948,Z4120,Z948,Z948⟩,(R u100 Z1833 100),Z2651⟩,⟨⟨(R u26 Z433 26),Z3737,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u7 Z1129 7),(R u71 Z2002 71),Z2796⟩,⟨⟨(R Z601 u5 5),Z3877,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1423 u90 90) u96 96),Z2198,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3982,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1589 32),Z2419,Z3352⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3594,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z995,Z4151,Z995,Z995⟩,Z1852,(R u100 Z2681 100)⟩,⟨⟨Z481,Z3780,Z481,Z481⟩,Z1170,(R u57 Z2074 57),(R u127 Z2841 127)⟩,⟨⟨Z633,Z3911,Z633,Z633⟩,Z1465,(R u100 Z2263 100),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z830 65),Z4008,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1656 1),(R u57 Z2497 57),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3477,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z895 u90 90),Z4039,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1724,Z2586⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3642,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1060 6),(R u70 Z1935 70),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z522,Z3830,Z522,Z522⟩,(R (R (R u26 (R Z1291 u25 25) 26) u28 28) u58 58),(R (R (R Z2140 u44 44) u46 46) u58 58),(R Z2884 u64 64)⟩,⟨⟨(R u7 Z688 7),Z3942,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 (R u26 Z1493 26) 32),Z2317,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3512,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z4080,Z925,Z925⟩,(R u100 Z1777 100),(R Z2618 u59 59)⟩,⟨⟨(R u65 Z405 65),Z3710,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1099 70),(R u7 Z1971 7),(R u117 Z2782 117)⟩,⟨⟨Z573,Z3864,Z573,Z573⟩,Z1360,(R Z2169 u122 122),Z2908⟩,⟨⟨(R u71 Z726 71),Z3966,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1539 32),(R Z2378 u112 112),Z3323⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3568,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,Z4126,Z952,Z952⟩,(R u100 Z1837 100),Z2658⟩,⟨⟨Z443,Z3757,Z443,Z443⟩,(R u71 Z1142 71),Z2011,Z2812⟩,⟨⟨Z610,Z3896,Z610,Z610⟩,Z1432,Z2214,Z3095⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3988,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u127 Z2424 127),Z3375⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3613,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z4162,Z1001,Z1001⟩,(R u117 Z1881 117),(R u100 Z2685 100)⟩,⟨⟨Z490,Z3786,Z490,Z490⟩,(R u32 Z1181 32),(R u57 Z2081 57),(R u127 (R u117 Z2846 117) 127)⟩,⟨⟨(R u6 Z644 6),Z3919,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1476 u125 125),(R Z2272 u112 112),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z845,Z4012,Z845,Z845⟩,(R u65 Z1673 65),Z2541,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3488,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z899,Z4045,Z899,Z899⟩,(R u100 Z1733 100),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z368,Z3661,Z368,Z368⟩,(R u6 Z1071 6),(R u70 Z1944 70),Z2764⟩,⟨⟨Z527,Z3835,Z527,Z527⟩,(R (R (R u26 Z1295 26) u28 28) u58 58),Z2147,Z2888⟩,⟨⟨(R u7 Z697 7),Z3946,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u26 Z1499 26),(R Z2326 u125 125),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3519,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z4086,Z931,Z931⟩,Z1784,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u65 Z412 65),Z3716,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1105,(R u7 Z1978 7),(R u117 Z2786 117)⟩,⟨⟨Z577,Z3868,Z577,Z577⟩,(R Z1372 u123 123),Z2185,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z732 71),Z3972,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1571,(R u48 Z2383 48),Z3328⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3574,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z976 u28 28),Z4133,(R Z976 u28 28),(R Z976 u28 28)⟩,(R u100 Z1841 100),(R Z2671 u36 36)⟩,⟨⟨Z460,Z3761,Z460,Z460⟩,(R u71 Z1150 71),(R Z2034 u36 36),(R u117 Z2833 117)⟩,⟨⟨Z618,Z3901,Z618,Z618⟩,(R Z1451 u25 25),(R Z2221 u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u1 Z802 1),Z3996,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u48 Z2444 48),Z3382⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3617,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1009,(R u117 Z1890 117),(R u100 Z2689 100)⟩,⟨⟨Z500,Z3792,Z500,Z500⟩,Z1196,(R u121 Z2096 121),Z2859⟩,⟨⟨(R u70 Z661 70),Z3925,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1480 u125 125),(R Z2298 u46 46),Z3198⟩,⟨⟨Z852,Z4021,Z852,Z852⟩,(R u65 Z1684 65),Z2548,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3441,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z863 26),Z4028,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1701,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z313 71),Z3625,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u117 Z1037 117),(R u6 Z1909 6),Z2695⟩,⟨⟨Z507,Z3823,Z507,Z507⟩,(R u121 Z1255 121),(R u121 Z2106 121),Z2871⟩,⟨⟨(R u70 Z673 70),Z3932,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1485 32),Z2303,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3500,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z4068,Z907,Z907⟩,Z1758,Z2606⟩,⟨⟨(R u1 Z383 1),Z3672,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1079,(R u70 Z1951 70),Z2770⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3854,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),Z2158,Z2896⟩,⟨⟨(R u7 Z706 7),Z3957,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1529 u90 90) u96 96),Z2362,(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3540,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z942,Z4116,Z942,Z942⟩,(R u100 Z1828 100),Z2647⟩,⟨⟨(R u26 Z427 26),Z3724,(R u26 Z427 26),(R u26 Z427 26)⟩,(R u7 Z1120 7),(R u71 Z1997 71),Z2792⟩,⟨⟨Z590,Z3874,Z590,Z590⟩,Z1411,(R (R Z2195 u44 44) u59 59),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3979,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u127 Z1578 127),Z2393,Z3339⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3589,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z4147,Z986,Z986⟩,(R u100 Z1849 100),Z2678⟩,⟨⟨Z477,Z3775,Z477,Z477⟩,Z1158,(R u57 Z2067 57),Z2838⟩,⟨⟨(R Z628 u69 69),Z3906,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1459,(R u100 Z2257 100),(R Z3104 u122 122)⟩,⟨⟨(R u65 Z821 65),Z4003,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1650 1),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z4034,Z878,Z878⟩,(R u100 Z1720 100),(R Z2567 u58 58)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3633,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u117 Z1048 117),(R u6 Z1921 6),(R u117 Z2742 117)⟩,⟨⟨Z516,Z3827,Z516,Z516⟩,(R u121 Z1261 121),Z2117,(R Z2880 u64 64)⟩,⟨⟨(R u70 Z679 70),Z3936,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1490,Z2309,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3508,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,Z4074,Z916,Z916⟩,(R Z1769 u36 36),(R Z2615 u59 59)⟩,⟨⟨(R u65 Z399 65),Z3706,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1093 70),(R u7 Z1965 7),(R Z2778 u53 53)⟩,⟨⟨Z560,Z3861,Z560,Z560⟩,Z1350,(R Z2166 u122 122),Z2903⟩,⟨⟨(R u71 Z720 71),Z3961,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1535 32),Z2374,Z3320⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3563,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z949,Z4121,Z949,Z949⟩,(R u100 Z1834 100),Z2652⟩,⟨⟨Z434,Z3739,Z434,Z434⟩,(R u7 Z1130 7),(R u71 Z2003 71),Z2797⟩,⟨⟨(R Z602 u5 5),Z3878,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1424 u90 90) u96 96),Z2205,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3985,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1590 32),(R u127 Z2420 127),Z3353⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3596,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z998,Z4154,Z998,Z998⟩,Z1854,Z2682⟩,⟨⟨Z484,Z3782,Z484,Z484⟩,(R u32 Z1172 32),(R u57 Z2076 57),(R u127 (R u117 Z2843 117) 127)⟩,⟨⟨(R u6 Z635 6),Z3912,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1466,(R u100 Z2264 100),(R (R Z3129 u53 53) u63 63)⟩,⟨⟨(R u65 Z832 65),Z4009,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u1 Z1659 1),(R u57 Z2502 57),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3479,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z896 u90 90),Z4041,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1727,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3644,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1063 6),(R u70 Z1938 70),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z524,Z3831,Z524,Z524⟩,(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58),(R (R Z2141 u44 44) u58 58),(R Z2885 u64 64)⟩,⟨⟨(R u7 Z691 7),Z3943,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 (R u26 Z1494 26) 32),Z2320,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3514,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z4081,Z926,Z926⟩,(R u100 Z1778 100),(R Z2619 u59 59)⟩,⟨⟨(R u65 Z408 65),Z3712,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1100 70),(R u7 Z1974 7),(R u117 Z2783 117)⟩,⟨⟨Z574,Z3865,Z574,Z574⟩,Z1365,Z2170,Z2909⟩,⟨⟨(R u71 Z727 71),Z3967,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1540 32),(R Z2379 u112 112),Z3324⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3569,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z972 u28 28),Z4128,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u100 Z1838 100),Z2660⟩,⟨⟨Z448,Z3758,Z448,Z448⟩,(R u71 Z1144 71),(R u48 Z2013 48),Z2813⟩,⟨⟨Z612,Z3897,Z612,Z612⟩,Z1444,(R Z2217 u123 123),Z3096⟩,⟨⟨Z792,Z3993,Z792,Z792⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u127 Z2425 127),Z3376⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3614,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z4163,Z1002,Z1002⟩,(R u117 Z1884 117),Z2686⟩,⟨⟨Z493,Z3787,Z493,Z493⟩,Z1186,(R u57 Z2083 57),(R u127 (R u117 Z2847 117) 127)⟩,⟨⟨(R u6 Z647 6),Z3920,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1477 u125 125),Z2276,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u26 Z847 26),Z4015,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u65 Z1675 65),Z2542,Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3489,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,Z4046,Z900,Z900⟩,Z1736,(R Z2593 u122 122)⟩,⟨⟨(R u1 Z370 1),Z3663,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1073 6),(R u70 Z1946 70),Z2765⟩,⟨⟨Z528,Z3837,Z528,Z528⟩,Z1322,Z2148,Z2889⟩,⟨⟨(R u7 Z700 7),Z3949,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u26 Z1500 26),(R Z2327 u125 125),(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3521,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z933,Z4087,Z933,Z933⟩,Z1786,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z417,Z3718,Z417,Z417⟩,Z1110,(R u71 Z1988 71),(R u117 Z2787 117)⟩,⟨⟨Z578,Z3870,Z578,Z578⟩,(R Z1373 u123 123),Z2188,(R u57 Z2924 57)⟩,⟨⟨Z735,Z3973,Z735,Z735⟩,Z1572,(R u48 Z2384 48),Z3331⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3575,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z977 u28 28),Z4134,(R Z977 u28 28),(R Z977 u28 28)⟩,(R u100 Z1843 100),Z2674⟩,⟨⟨(R Z468 u90 90),Z3762,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u71 Z1152 71),(R u100 Z2043 100),(R u127 (R u117 Z2834 117) 127)⟩,⟨⟨Z619,Z3902,Z619,Z619⟩,(R Z1453 u25 25),(R Z2222 u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z804 1),Z3997,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1640,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3384⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3618,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1027 u5 5) u53 53),(R u117 Z1892 117),(R u100 Z2690 100)⟩,⟨⟨Z501,Z3794,Z501,Z501⟩,Z1202,(R u121 Z2098 121),Z2860⟩,⟨⟨(R u70 Z664 70),Z3926,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1481,(R Z2299 u46 46),Z3199⟩,⟨⟨(R u26 Z854 26),Z4022,(R u26 Z854 26),(R u26 Z854 26)⟩,(R Z1687 u113 113),Z2551,Z3433⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314427 ok2314427)
