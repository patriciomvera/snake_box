import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 136351925076026) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 417827) (lf 140202833862875) (lf 3211535)) (node (lf 3422724115) (lf 139650796044462) (lf 131957033566408) (lf 3490135)) (node (lf 120409073901723) (lf 936859236700815496) (lf 8523735147) (lf 1089553)) (node (lf 11678310534) (lf 6107619411) (lf 140754200363192) (lf 12080783412))) (node (node (node (lf 1105927) (lf 131955757547606) (lf 1105927) (lf 1105927)) (lf 170427658059798) (lf 9371950412022486253726) (lf 3211553)) (node (lf 12147990677) (lf 13356277955) (lf 1071986469458493610) (lf 3424615)) (node (lf 4228128799) (lf 129207314768067) (lf 1144046262788374702) (lf 1835013)) (node (lf 129205167038635) (lf 12617996333166656798742) (lf 141304358953151) (lf 16643981329))) (node (node (node (lf 368669) (lf 17047486590) (lf 368669) (lf 368669)) (lf 12752216218) (lf 15772459235) (lf 3309873)) (node (lf 963857191877664902) (lf 15369609413) (lf 68727060930637) (lf 3359091)) (node (lf 1318945) (lf 5436465223) (lf 141303419314385) (lf 1105937)) (node (lf 1433647) (lf 1558297154224275482) (lf 141304358904033) (lf 138548666662936))) (node (node (lf 1433759) (lf 1564735) (lf 1062977070778040516) (lf 3350935)) (node (lf 828750302635278484) (lf 963883583311200390) (lf 132507057823949) (lf 3391869)) (node (lf 29139809902627) (lf 16040845519) (lf 16712130775) (lf 15301640199)) (node (lf 8781505959783715651750) (lf 16980385997) (lf 3326211) (lf 117659824472116)))) (node (node (node (node (lf 1335443) (lf 119860189937736) (lf 1335443) (lf 1335443)) (lf 1387141674136125460) (lf 140202833862863) (lf 3326223)) (node (lf 10134659219) (lf 1144019321196232862) (lf 61030211084331) (lf 3440987)) (node (lf 1286173) (lf 1044949476249731208) (lf 69826438324271) (lf 327685)) (node (lf 1333091880732508168) (lf 6107586579) (lf 25502392380) (lf 13422960712))) (node (node (node (lf 581639) (lf 15034171482) (lf 581639) (lf 581639)) (lf 12416614552) (lf 17248821457) (lf 3227941)) (node (lf 2080579607) (lf 15235342531) (lf 62129722712165) (lf 3359083)) (node (lf 6375596059) (lf 5436448837) (lf 1974385) (lf 15704342533)) (node (lf 129205167022243) (lf 122060220711062) (lf 140204310257855) (lf 17046683665))) (node (node (node (lf 1417361) (lf 138553766936676) (lf 1417361) (lf 1417361)) (lf 4094124085) (lf 15772442787) (lf 3473717)) (node (lf 48930482233367) (lf 4899528771) (lf 110016382146554406048989228) (lf 3539315)) (node (lf 123705863954585) (lf 6375989319) (lf 9445818464107210014896) (lf 327687)) (node (lf 3154468903) (lf 14698504347) (lf 141303956250849) (lf 13422362664))) (node (node (lf 1187857) (lf 516143) (lf 129757943210180) (lf 3522881)) (node (lf 1269787) (lf 48933166948361) (lf 139104127590605) (lf 3539325)) (node (lf 55528357437477) (lf 12396576851988690042896) (lf 25233924184) (lf 16107044871)) (node (lf 3288703017) (lf 1135030266031079580) (lf 3482023) (lf 128654940913716)))) (node (node (node (node (lf 1089541) (lf 131954818023496) (lf 1089541) (lf 1089541)) (lf 1507509) (lf 122610245099679) (lf 3227925)) (node (lf 1220629) (lf 175926021685296) (lf 130307900334251) (lf 3514795)) (node (lf 4093911069) (lf 58829979607107) (lf 140203907735787) (lf 12482723845)) (node (lf 58827831861283) (lf 52232775721031) (lf 17249050861) (lf 1835025))) (node (node (node (lf 1630343) (lf 136354072559706) (lf 1630343) (lf 1630343)) (lf 34638576115739) (lf 827491) (lf 3457321)) (node (lf 5838659603) (lf 55530236715075) (lf 68726792478821) (lf 3342701)) (node (lf 10805829783) (lf 1679563) (lf 1657386792661942320) (lf 16643981317)) (node (lf 3020251173) (lf 1108007568553853078) (lf 1153061708849987774) (lf 109961363914776))) (node (node (node (lf 918828892453732484) (lf 138554169589866) (lf 918828892453732484) (lf 918828892453732484)) (lf 68723570860077) (lf 59930162274341) (lf 3424567)) (node (lf 10330573015638421438472) (lf 5839118407) (lf 132507057873101) (lf 3424633)) (node (lf 2617548835) (lf 14027448519) (lf 9445818463007429755056) (lf 13422362631)) (node (lf 7449468967) (lf 1794253) (lf 1157564758855909600) (lf 15301640232))) (node (node (lf 663569) (lf 8523341855) (lf 196819964149798) (lf 3375433)) (node (lf 50031738707987) (lf 12101424440460528091144) (lf 9298226494919463764140) (lf 3441023)) (node (lf 88255274378863047984037892) (lf 132506252353743) (lf 25233924184) (lf 16912449543)) (node (lf 132503030849709) (lf 52232909938719) (lf 3178761) (lf 139650057355316)))) (node (node (node (node (lf 565253) (lf 119861129461846) (lf 565253) (lf 565253)) (lf 3422871575) (lf 140202699579551) (lf 3522841)) (node (lf 10268876947) (lf 1597507) (lf 131407411765419) (lf 3457381)) (node (lf 1319069) (lf 129207314784459) (lf 140203907735727) (lf 14362001413)) (node (lf 102816082665643) (lf 52232641372183) (lf 210015244632126) (lf 15704342545))) (node (node (node (lf 684626317392527492) (lf 15705309290) (lf 684626317392527492) (lf 684626317392527492)) (lf 11584825526706189451290) (lf 876643) (lf 3195179)) (node (lf 118207768879251) (lf 13758931139) (lf 68726792478765) (lf 3408241)) (node (lf 14966579355) (lf 1679557) (lf 141303419363561) (lf 17046683653)) (node (lf 11879686315) (lf 66526426767385) (lf 141304359002353) (lf 125354526933016))) (node (node (node (lf 1695889) (lf 139654083887216) (lf 1695889) (lf 1695889)) (lf 8389107765) (lf 1603340847750348836) (lf 3359035)) (node (lf 101715631349909) (lf 118211393151171) (lf 130307900350637) (lf 3539321)) (node (lf 2886000675) (lf 14966972619) (lf 203416228479026) (lf 14630469639)) (node (lf 12819226795) (lf 16980336797) (lf 3195139) (lf 16912449576))) (node (node (lf 1712273) (lf 8523341855) (lf 132506789388489) (lf 3211601)) (node (lf 102814874558611) (lf 128107132035271) (lf 69826572574827) (lf 1105925)) (node (lf 335911) (lf 8265082710607389065360) (lf 141303956185273) (lf 10201735192)) (node (lf 3959857203) (lf 69825364418591) (lf 3260685) (lf 15033909306))))) (node (node (node (node (node (lf 1204359) (lf 138550948364346) (lf 1204359) (lf 1204359)) (lf 417811) (lf 123710025162959) (lf 3244303)) (node (lf 5570207763) (lf 139650796044446) (lf 136355080077512) (lf 3539287)) (node (lf 120409073868947) (lf 8560226109437932765320) (lf 7449960527) (lf 1187973)) (node (lf 26940786663461) (lf 5839151171) (lf 2072701) (lf 12482723857))) (node (node (node (lf 73735) (lf 136353804124246) (lf 73735) (lf 73735)) (lf 170428463366166) (lf 15101321425) (lf 3277089)) (node (lf 6641530511650192507012) (lf 13624713411) (lf 1062978719843958954) (lf 3457383)) (node (lf 6375612447) (lf 981897982156300482) (lf 1080995317913600174) (lf 1835141)) (node (lf 102816082649251) (lf 12617996332616565440534) (lf 141304358756543) (lf 16644186232))) (node (node (node (lf 630829) (lf 128658162139236) (lf 630829) (lf 630829)) (lf 104466155389082) (lf 15369789635) (lf 3375413)) (node (lf 963857191810515078) (lf 8412634141899923931268) (lf 68727060930605) (lf 3391859)) (node (lf 2214846489) (lf 6376005711) (lf 141303419314353) (lf 1187975)) (node (lf 3288719399) (lf 1558295504352788506) (lf 141304224751857) (lf 139648178307096))) (node (node (lf 1695903) (lf 516155) (lf 129757943210210) (lf 3375425)) (node (lf 828746454143238280) (lf 1646665) (lf 132507057823917) (lf 3416479)) (node (lf 55528088969251) (lf 8781650092566125297862) (lf 17114783959) (lf 15301927012)) (node (lf 1450033) (lf 16980385949) (lf 3350935) (lf 119858847760436)))) (node (node (node (node (lf 1597587) (lf 15034024008) (lf 1597587) (lf 1597587)) (lf 1387137825643986964) (lf 140202833862815) (lf 3391763)) (node (lf 10403094675) (lf 4228358193) (lf 61030076801099) (lf 3162463)) (node (lf 2214830107) (lf 1663051) (lf 8523735119) (lf 1089576)) (node (lf 1333091880732491784) (lf 1613973) (lf 208915598770236) (lf 14362001425))) (node (node (node (lf 1122439) (lf 125358956118106) (lf 1122439) (lf 1122439)) (lf 16644513972) (lf 17248821409) (lf 3375401)) (node (lf 47830836387863) (lf 15235375299) (lf 68727060930667) (lf 3391851)) (node (lf 4228112407) (lf 7315497029) (lf 1657386792662171728) (lf 15704563818)) (node (lf 837765199746654370) (lf 135254830145686) (lf 140203773386943) (lf 17046839422))) (node (node (node (lf 1679505) (lf 139653278580836) (lf 1679505) (lf 1679505)) (lf 8389107771) (lf 1053967672365564066) (lf 3522869)) (node (lf 18143619751945) (lf 5302198343) (lf 110016824881924623630434348) (lf 3252619)) (node (lf 123705863938201) (lf 7449731143) (lf 8892402629997261095088) (lf 1105960)) (node (lf 4228243499) (lf 122610245001371) (lf 1157564759124410608) (lf 14362001448))) (node (node (lf 139273) (lf 516127) (lf 7449894951) (lf 3547567)) (node (lf 32437673631771) (lf 48933703852041) (lf 139104127590573) (lf 3359103)) (node (lf 55528894308389) (lf 12396716465226540220432) (lf 3080313) (lf 16107233392)) (node (lf 7583703085) (lf 1826911) (lf 3514795) (lf 131953475846196)))) (node (node (node (node (lf 73733) (lf 136352864600136) (lf 73733) (lf 73733)) (lf 12349513876) (lf 140202699612367) (lf 3277079)) (node (lf 29139004497941) (lf 175926021685280) (lf 130307900137643) (lf 3375461)) (node (lf 10537361557) (lf 12175328513094859710530) (lf 132507192090831) (lf 12483338298)) (node (lf 10994520702001000833058) (lf 48934106488855) (lf 17181941996) (lf 1835153))) (node (node (node (lf 1122313) (lf 138553095848026) (lf 1122313) (lf 1122313)) (lf 11584834534455804051498) (lf 7181475939) (lf 3506473)) (node (lf 5838725143) (lf 55530505183301) (lf 59930565189709) (lf 3285391)) (node (lf 12819112095) (lf 14027432133) (lf 1657386792527724592) (lf 16644087928)) (node (lf 3288703013) (lf 66526426882121) (lf 1153061708313116862) (lf 117657945423896))) (node (node (node (lf 9961593105864873607174) (lf 139653681234026) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 68723570860061) (lf 1603340847750594628) (lf 3473719)) (node (lf 84122774184073) (lf 113812943986883) (lf 132507057873069) (lf 3449251)) (node (lf 2885984291) (lf 14966989007) (lf 811091) (lf 13422878792)) (node (lf 7449600047) (lf 2072795) (lf 1157563659344281824) (lf 15704342568))) (node (node (lf 1187977) (lf 8523341883) (lf 196819158614054) (lf 3457353)) (node (lf 10404368998033204142098) (lf 12101460469257547055112) (lf 9298240007367613317292) (lf 3473791)) (node (lf 1368103) (lf 123709085556937) (lf 141303956300009) (lf 16912539772)) (node (lf 97318457409680) (lf 69825364451407) (lf 3178765) (lf 109963645616186)))) (node (node (node (node (lf 1122437) (lf 15034138710) (lf 1122437) (lf 1122437)) (lf 4228177943) (lf 8265145767599913156766) (lf 3195163)) (node (lf 12147925139) (lf 5033730115) (lf 129207851638955) (lf 3539301)) (node (lf 1286293) (lf 120410416439491) (lf 140203773485263) (lf 14362386518)) (node (lf 129204361732267) (lf 12617996333166656897094) (lf 210015244501054) (lf 15704662122))) (node (node (node (lf 900799099506311300) (lf 16107962480) (lf 900799099506311300) (lf 900799099506311300)) (lf 105015911211163) (lf 811075) (lf 3244331)) (node (lf 118208171548823) (lf 15369543875) (lf 68727060930661) (lf 3441009)) (node (lf 12819095703) (lf 15906480325) (lf 132507192074449) (lf 17046741118)) (node (lf 15906218155) (lf 1794139) (lf 141304359002337) (lf 128653061865496))) (node (node (node (lf 1302663) (lf 138555109113976) (lf 1302663) (lf 1302663)) (lf 8389107757) (lf 128108474425541) (lf 3391803)) (node (lf 101715094446217) (lf 927851487757353094) (lf 139104127639757) (lf 3187075)) (node (lf 87650737709102135901454371) (lf 16040714443) (lf 2023651) (lf 14630838362)) (node (lf 16040452267) (lf 1843405) (lf 3219847) (lf 17046683688))) (node (node (lf 1204243) (lf 140200551866543) (lf 136904835899593) (lf 3359063)) (node (lf 120409073885339) (lf 128107132035269) (lf 8523751535) (lf 1089543)) (node (lf 3154436131) (lf 8855378520966094717072) (lf 140754200477928) (lf 327697)) (node (lf 3557187619) (lf 12913148743045081579550) (lf 3293453) (lf 125356808634426))))) (node (node (node (node (node (lf 1335431) (lf 139650460008506) (lf 1335431) (lf 1335431)) (lf 1482805) (lf 140202833862871) (lf 3260687)) (node (lf 5570224147) (lf 1144019321196232862) (lf 136355549880520) (lf 3359067)) (node (lf 837756402579759250) (lf 1044945627757707400) (lf 7449960495) (lf 10200743941)) (node (lf 1333091880732508196) (lf 5839151123) (lf 25502392428) (lf 12483436602))) (node (node (node (lf 188423) (lf 138552827412566) (lf 188423) (lf 188423)) (lf 1396149972701069334) (lf 17248821471) (lf 3359011)) (node (lf 1237015) (lf 15235326147) (lf 1071985919098699946) (lf 3506535)) (node (lf 2080595991) (lf 1053955576194228418) (lf 1144046262788145326) (lf 15301640197)) (node (lf 129204361715875) (lf 135804653068439) (lf 140204310388959) (lf 16912449553))) (node (node (node (lf 9887797121271134814212) (lf 131956697071716) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12550750362) (lf 15369789603) (lf 3391797)) (node (lf 1253401) (lf 1630279) (lf 68726792429645) (lf 3424627)) (node (lf 2214830105) (lf 7449747535) (lf 132506789224625) (lf 10200743943)) (node (lf 4228259887) (lf 14967070923) (lf 141304224751841) (lf 12080021544))) (node (node (lf 1695919) (lf 4228341791) (lf 127558718603460) (lf 3408193)) (node (lf 828750302635278472) (lf 44535120453701) (lf 139104396091597) (lf 3441021)) (node (lf 55528894275619) (lf 1712209) (lf 139654621749462) (lf 15704342535)) (node (lf 3288719401) (lf 2072781) (lf 3416479) (lf 15033860148)))) (node (node (node (node (lf 1597603) (lf 125357748158536) (lf 1597603) (lf 1597603)) (lf 1387141674136010772) (lf 122610245099727) (lf 3178773)) (node (lf 10403111059) (lf 4228259873) (lf 13355938164705535475786) (lf 3318163)) (node (lf 1946378261) (lf 58829979623499) (lf 8523735087) (lf 12080021509)) (node (lf 1400875) (lf 1605780) (lf 208915598770236) (lf 14362484822))) (node (node (node (lf 1237127) (lf 128657491050586) (lf 1237127) (lf 1237127)) (lf 16644513944) (lf 1153045214564843680) (lf 3408169)) (node (lf 5838675991) (lf 1017924579749298371) (lf 62129722712141) (lf 3441003)) (node (lf 6375596055) (lf 14027432139) (lf 1657386792662171696) (lf 16107044869)) (node (lf 1053937981860438178) (lf 135254360244374) (lf 1153061708850118878) (lf 10200875032))) (node (node (node (lf 1417373) (lf 131957099724906) (lf 1417373) (lf 1417373)) (lf 33539064504365) (lf 1876069) (lf 3359031)) (node (lf 10330573011789929414664) (lf 5839069255) (lf 132507057873125) (lf 3375481)) (node (lf 725166411895472272) (lf 7449862223) (lf 9445818464107209818288) (lf 12080701492)) (node (lf 7449468971) (lf 122060489179290) (lf 1157564759124410592) (lf 14630469672))) (node (node (lf 270353) (lf 1040447) (lf 6644359207) (lf 3457347)) (node (lf 50031738724379) (lf 12101460473106039095364) (lf 9298240007368016167116) (lf 3383707)) (node (lf 55528894341157) (lf 123709085573321) (lf 25233924184) (lf 16643981319)) (node (lf 7583703081) (lf 52232909938767) (lf 3547567) (lf 136351522422836)))) (node (node (node (node (lf 172037) (lf 138551887888456) (lf 172037) (lf 172037)) (lf 12349513876) (lf 140202699612319) (lf 3375385)) (node (lf 10182728842672787832836) (lf 175926021586976) (lf 131407411962059) (lf 3391845)) (node (lf 1286299) (lf 129206509478091) (lf 132507192090799) (lf 13422362629)) (node (lf 10994736874783114616866) (lf 52232641470487) (lf 2089087) (lf 15301640209))) (node (node (node (lf 40134926082057) (lf 139652607492186) (lf 40134926082057) (lf 40134926082057)) (lf 11584834534455804051482) (lf 6778806339) (lf 3522857)) (node (lf 84023517438318590189256710) (lf 11953832472922519257092) (lf 59930565189677) (lf 3309935)) (node (lf 10671579287) (lf 1712333) (lf 132507192107241) (lf 16912449541)) (node (lf 7315267629) (lf 48934106505241) (lf 1148553160883421374) (lf 119856968712216))) (node (node (node (lf 1302673) (lf 136355548954736) (lf 1302673) (lf 1302673)) (lf 4094074925) (lf 1603340847750594596) (lf 3506487)) (node (lf 101715094462613) (lf 118210990497987) (lf 139104127639781) (lf 3473785)) (node (lf 3422855203) (lf 16040730831) (lf 811059) (lf 14362001415)) (node (lf 11879702699) (lf 1794205) (lf 3162371) (lf 16107044904))) (node (node (lf 1319057) (lf 69823216705583) (lf 196819963920422) (lf 3342667)) (node (lf 102815008792731) (lf 12101460473106039095304) (lf 1957999) (lf 3539327)) (node (lf 2751782947) (lf 132505178579145) (lf 141303956299961) (lf 17046683655)) (node (lf 131953275027600) (lf 69825364451359) (lf 3195149) (lf 117660227125306)))) (node (node (node (node (lf 1220741) (lf 125358687682646) (lf 1220741) (lf 1220741)) (lf 170428463464486) (lf 9371954918371161129118) (lf 3244315)) (node (lf 10537345173) (lf 6644392003) (lf 1071986469458690250) (lf 3359079)) (node (lf 1302559) (lf 129206509461699) (lf 140203773485231) (lf 14630469637)) (node (lf 102815948431523) (lf 12617996333166656897046) (lf 1720444884026638398) (lf 16107044881))) (node (node (node (lf 368645) (lf 16644833400) (lf 368645) (lf 368645)) (lf 104466155389082) (lf 811043) (lf 3309867)) (node (lf 118208171532435) (lf 13758963909) (lf 62129722662989) (lf 3457393)) (node (lf 14966579351) (lf 1941709) (lf 132507192074417) (lf 139271)) (node (lf 15906250925) (lf 52232909905947) (lf 141304358969585) (lf 131951596797976))) (node (node (node (lf 1433735) (lf 139654620758136) (lf 1433735) (lf 1433735)) (lf 8389107741) (lf 130307497681093) (lf 3440955)) (node (lf 101715631349897) (lf 963880284776317062) (lf 139104127639725) (lf 3219847)) (node (lf 15235113123) (lf 14966972615) (lf 2015458) (lf 1835015)) (node (lf 12819226791) (lf 2072801) (lf 3227907) (lf 102266661453876))) (node (node (lf 1543675923) (lf 140200551866527) (lf 136905372803273) (lf 3424599)) (node (lf 102815008776339) (lf 128106595131529) (lf 7584211023) (lf 139269)) (node (lf 319523) (lf 8855446076609906966672) (lf 140754200477880) (lf 1187880)) (node (lf 3557187603) (lf 12913288357382577569822) (lf 3326221) (lf 128655343566906))))) (node (node (node (node (node (lf 1597575) (lf 117661166649416) (lf 1597575) (lf 1597575)) (lf 1387141674136125476) (lf 123710025162911) (lf 3293455)) (node (lf 82814444134824463330082835) (lf 139650795946142) (lf 1925227) (lf 3391835)) (node (lf 981871590655615122) (lf 1044949476249747592) (lf 69826438324303) (lf 10201636888)) (node (lf 1333088032240467976) (lf 6107586627) (lf 208915598770236) (lf 13422362641))) (node (node (node (lf 319495) (lf 139652339056726) (lf 319495) (lf 319495)) (lf 136901614280857) (lf 15101321377) (lf 3178789)) (node (lf 1677910035) (lf 13624729795) (lf 1941613) (lf 3539303)) (node (lf 4228112411) (lf 1053962173398221003) (lf 1144045712696787118) (lf 15301910628)) (node (lf 129205167055019) (lf 135254830145734) (lf 140204310388927) (lf 16912621692))) (node (node (node (lf 1286289) (lf 136354743648356) (lf 1286289) (lf 1286289)) (lf 104466155389082) (lf 15772442819) (lf 3424565)) (node (lf 18143619768341) (lf 47833655337027) (lf 68726792429613) (lf 3473779)) (node (lf 10625473221738958618640) (lf 7449731147) (lf 9445818464107210014928) (lf 10201653272)) (node (lf 7449485359) (lf 14967070875) (lf 141304224686305) (lf 12482723880))) (node (node (lf 927837191354318982) (lf 8523341883) (lf 129757741859012) (lf 3440961)) (node (lf 828750302635262088) (lf 40136939708425) (lf 139104396091565) (lf 3473789)) (node (lf 29140078370853) (lf 62127843434569) (lf 2039929) (lf 15704580202)) (node (lf 7583703087) (lf 2072733) (lf 3449251) (lf 125356405981236)))) (node (node (node (node (lf 873787397950718084) (lf 128656283091016) (lf 873787397950718084) (lf 873787397950718084)) (lf 12349513876) (lf 140202699612375) (lf 3195157)) (node (lf 84672462880915) (lf 1441185969645944864) (lf 13355938164705535475754) (lf 3342687)) (node (lf 2214830101) (lf 58829979639883) (lf 110621361578709332567638062) (lf 12080685108)) (node (lf 58827831877675) (lf 1761367) (lf 208915598770236) (lf 14630920282))) (node (node (node (lf 1368199) (lf 131956025983066) (lf 1368199) (lf 1368199)) (lf 1531963) (lf 1859683) (lf 3424553)) (node (lf 2080563219) (lf 1613893) (lf 62129722712109) (lf 3178861)) (node (lf 6375858207) (lf 13758980293) (lf 13577312605488510795824) (lf 16107217008)) (node (lf 1053944579064422562) (lf 1108007568553853078) (lf 1153061708850118846) (lf 102264782405656))) (node (node (node (lf 1679533) (lf 136355146301546) (lf 1679533) (lf 1679533)) (lf 68723570860085) (lf 59930162520101) (lf 3408183)) (node (lf 10330573015638421454856) (lf 5839052867) (lf 139104396091627) (lf 3408249)) (node (lf 1008894837821505680) (lf 14027448523) (lf 9445818464106941382832) (lf 12483354682)) (node (lf 4228243495) (lf 1843419) (lf 1157564759124345056) (lf 1835048))) (node (node (lf 401425) (lf 8523341871) (lf 196819964149830) (lf 3178821)) (node (lf 50031738740763) (lf 99135164195684672269221896) (lf 9298240007368016167084) (lf 3408255)) (node (lf 88253503491431971867082756) (lf 132505178595529) (lf 25233924184) (lf 16644104312)) (node (lf 91882494582086001678942224) (lf 69825364451415) (lf 3383707) (lf 138550545711156)))) (node (node (node (node (lf 303109) (lf 139651399532616) (lf 303109) (lf 303109)) (lf 1482900) (lf 140202699579599) (lf 3490073)) (node (lf 86321931657363) (lf 175925887369248) (lf 131407411962027) (lf 3424613)) (node (lf 10805813397) (lf 129206375243971) (lf 140203907735759) (lf 13422862408)) (node (lf 96218878664867) (lf 47834326425623) (lf 210015244632158) (lf 15302008932))) (node (node (node (lf 79791760533807327459983364) (lf 15302656100) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11584834534455803985946) (lf 6778806307) (lf 3162411)) (node (lf 87421443301523) (lf 13490495683) (lf 68726792478797) (lf 3375473)) (node (lf 12819095707) (lf 15906513101) (lf 132507192107185) (lf 16912523388)) (node (lf 7315365933) (lf 66526426882073) (lf 141304359002361) (lf 15033630744))) (node (node (node (lf 1433745) (lf 138554572243056) (lf 1433745) (lf 1433745)) (lf 4094074909) (lf 1603336999258325028) (lf 3522871)) (node (lf 101715631349911) (lf 118211393167559) (lf 130307900350669) (lf 3506553)) (node (lf 6644080675) (lf 13893198023) (lf 679987) (lf 14362402902)) (node (lf 12819243183) (lf 16980336845) (lf 3187075) (lf 16643981352))) (node (node (lf 1450129) (lf 8523341871) (lf 136905372803301) (lf 3178833)) (node (lf 120407194837147) (lf 128106595147973) (lf 7584211051) (lf 57349)) (node (lf 3154452519) (lf 132506252353737) (lf 136905775456441) (lf 17046757502)) (node (lf 434227) (lf 69825364418639) (lf 3244301) (lf 119859250413626)))) (node (node (node (node (lf 1613957) (lf 128657222615126) (lf 1613957) (lf 1613957)) (lf 170428463464470) (lf 9371954918370892693662) (lf 3178785)) (node (lf 12147957909) (lf 97322144410151951708749891) (lf 1071986469458690218) (lf 3408231)) (node (lf 2214846487) (lf 129207314800843) (lf 1144046262788374734) (lf 14630821978)) (node (lf 129204227498147) (lf 12617969311018801217558) (lf 141304358953199) (lf 16107315312))) (node (node (node (lf 630789) (lf 16913268860) (lf 630789) (lf 630789)) (lf 12752216234) (lf 7181459523) (lf 3260721)) (node (lf 711652314142883974) (lf 15369576645) (lf 62129722662957) (lf 3482023)) (node (lf 14966841503) (lf 1695823) (lf 141303419347177) (lf 1187847)) (node (lf 129754184655018) (lf 1558297154224275530) (lf 141304358969569) (lf 136349643374616))) (node (node (node (lf 1695879) (lf 139654889193596) (lf 1695879) (lf 1695879)) (lf 68723570810909) (lf 130307766132933) (lf 3522875)) (node (lf 720660063086346376) (lf 963883583378350214) (lf 139104396091621) (lf 3375485)) (node (lf 124256223805603) (lf 16040714439) (lf 17114800375) (lf 1835143)) (node (lf 16040583343) (lf 1843357) (lf 3260675) (lf 109963242962996))) (node (node (lf 1812111379) (lf 105015844126878) (lf 136355549880548) (lf 3473751)) (node (lf 120407194820755) (lf 1044949476249747652) (lf 7584210991) (lf 1187845)) (node (lf 385063) (lf 8855446076609772716176) (lf 136905708339384) (lf 12080021521)) (node (lf 483379) (lf 123710025195735) (lf 3162383) (lf 131953878499386))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x114a4c5c47b0f2e1df4218898982f211c2475c1790ab211c447586c2930f08744c2c6f113071b4c32849818de225fe36986a089171a1436086eb077e15642cb830b085e122c27a849d0f3525f634086910ca925ee004800b089525e60b5820c92ef11dc3cf817912eb07b40c44973855e0b1418049718dee1b324b7c1ed0a5925b61e987a692d7229422a4969815a0e724b3c5ef0dd61c124b2c43308a9258e19283cc92c316e42c948cf8ac6233a334c6f5052617b62f6866892bf1404237495d83fe087a434c8690d2d256e367857092b314042384957843a060c14842b38566114a4aac263043d254e258858692a305e4239494f886612a422945d98dba17622fac5f500a525360fb821e9297140449b494984920a4a4a3c1f90492081a4a2c5f3008921ae43586d09113179437088728baf175c4444943859a0e6a4a0c2590b11063e0c7819107820efc07680f106220c34441493f8b260f9c272493d8bde1bac43b44f18092012c03c84f10aa10f5e1ec83d691b30b141d6464b8c9623642b546738d7e19ca46fc017002a07dc46f856c9277027c10b49398e5212c4392493784da166249ac2270af919162c285eb91ae1b7a01fc731007e1c3400b80150e1207dc10586450bca18b42f548e78a2222aa2f5c017002617aa469c6e30c591c16136859a8dfb23141cd467d8da619f237bc6ed0cf517ae0bc81868bd311dc338403f807e22dc382403f815a00fa264c43906d70b3423742f388821572064c09b0206023a01fc2f30e62032405280a9099200fa177c46701a30e2c10b403f8e32234c2b1873904da1c6401f86fd00320054009856d0dee1b3436a86d70bfe17bc2f485eb0bae1bac33986170cee16642cd80d109f6142c1f581410e5a1c841b583a9085a0b141bb82ee91b317b436c468b8db61a2a469c7190e42234c472873891a715b4390871904da239a264c2f30e6202a406480a509921cd42b686cd0bde1bac39085bb0b8e1ce439686af84da245a304c68f0bc7014c2f1860889931cc42b687210d9e179437085830e3200fc01e88f70e72172c136852911b21bdc28085ff0bae1abc46984c90b090bce05682f29213040c1e64671925e1c92179c6710e320324052856107560eb41f5872111ca1ce413682c505e5241615082da85e70064009890505e61c52482c70902f22412483c50b0b2d19c638c8561014a241c1d542f38b361bac2f7867105e5241e2128720819302b406446958206091a270c4e100a103264838731014a1c64484873904da029448487390e420ee438a80c90ad61b342f786eb0b3213ec39683770d2924ce2cd89198dd617bc489c6cd0ad518d62f686348d2b15ac36686cf0da217bc2f285e70dd61a543338599125e0a5427a85010e4a078c3948479099a152a317c6d30c5d241e38c85611232241c130826d0e7216c42028720920f029448389090e71241e052890712252466064893304da246439c4933802e004c38487210b921cb40f682950cce179c317818a92631a4c22b492f8032005c465491d857e1182272c4e5123924b64348646925713ec494c43108dd249e218847285df0bbc38a49258dc61912491c3ff0755248646b8598923f1b8c34a491d89ce014248dc87b0c5524662df8720920b15ec23e89050e5a245e27d8598922b11f42bd49138ac20eac1f5859b120b005c00986eb0bde18ac4824911857e1192326c64d0dda198a487c56b121b179c36849098ac62422485c59b069a1662484c8e50e41186e2b083aa8c03014c07986010dba186a483c1790e1124160c3870892071b5444e84709203092c2c446318bd218c247fc5590c861bb436048fd8b2623ee1f283e711f313ac02848f78ac6239247ac6cf11e71b8c37048f191ae190a477c87b0c8523b634a847111d7179434f48e987d60eaa208c41107611bde37e86f70ada1b342f786eb0b3616641a688e291cf1b342f786eb07560fac202859b0e71239620283aa91c7143402948e18bda192a46cc5c10ada236439c48df8d9e1b8c322820a91bb115c46dc6990c9123662cc86cd11af1bb437548d38862234a46ac8bb0d99234e00c801708ae22942b748d18da21b4c35d48cf881e0ec2466c2cb08dd232e21884568cb317bc32c48c9857e0c22463c4d50b25231633e86d30de1230e1c083ed05a20e6a451c8a30c8923062e4857a917f07e41278206917b07dc0bc820b08e6190c45dc6ed0d3922e62188454916f027c1138212916b157c2df857c91671194231833b09c60142456c35f115922c60d484a4915f10cc254848e8d531b7c37686a8915b077c03348ab8abe16f42d648a9830a1a74376862a914f11142ae48a58d2a228e37186ce914302cc058889a913f194c44ec6bf0d45226e0be817f10df21bc00048998ac609f420c85b48d3317a434c4897815a087a44ac1790439224e1f28050912309f4120488f848222362d4855c87af0f5c02845f58c02176e02285db0be9222e27b8470911317540004887888e0c842514885888e11240074883800201142ea86db0be5220636d85d490ff087443ec6cd10f71bb43264879837608fa26dc4dd09b6014243bc2730b3121d625d887384b2161a438c2d306360ab2437c0530bb21b74300486d8c02014a435c58510d3179c3724867854a0a8c24e48658136085a431c09f0719218640d83b31015) (q (ReplayFast.packedGroup 6 0x1d4023804b07d210b43c787a700921e5c02c878d00d21e8c2b589670d9e1e7c37185c10dc21eac2c284a7046101a63d387970b9216fc3cf87ab09760fbc2c286df0dda1bac27d859680b3042c03c8075008e012c1f4842d0f4e01243cb80590f4617242df85610f3e1eac1d384bb058a161437286d30d4224aa02cc10b008e012c1f480490f2e1e9c03c8075085a1e3c39f80690dfe15ac4b386cf0da21e7c37186d30b821b8437887ab0b0a162426384c504ba01142f986db04da17fc2cc859b069a0fd44714049821601e403a8047009622143d383e9085a0124442804700960fa43d3848b0216055c3d180590f02172e2b586cf05df1b8c370894080b31e8c08587a700b2156c2b586cf0dc61b842c284a705dd01663d1859500f201d4216874300b20e9c1d580a50b96179416d84791191179615082d5071a1e24048809f0ef215ac1dc86d70d22185c2f280cc82af01e403a842d0b9215843cf81570f3e1b7c357c6ed0dd61aba245c10b00f201d4023804b110a0fa421687a7091601263d585bf00921e8c3c28965921e2402245c78d0f1e0fbc2ca8381110a1e9c38286ef0dc61a1c1e080e9135d08c61f783810d9e1b4436686e30da61bb434386f109160f042cd80e904c208c44c748c980f201cc464491d8de614c435ec6bf0d79234e1518466910b0f743c948818ac60e9a435c5630ab91e6e23c891c89bf137c4b0477d8ac616b2381c4a912c91bf627d82cd0dfa165a10dc21b08e91a8e10f88a10439180e30180528d0b21ac2b4467b8882119a328c2cd073d17be27885e791ea15a22f2c0350ef9169635f86a308dd167e4c2821e809301242d0804b008e1e9c2cf83e90b7e17043d1879f12ce1e5c2b586cf0bca1b840abc4f102ad167e1e7879289e312ac2c2448f82060f3424d8244853b002c08189628093042c0258047009216dc2de855f0b7e16d41f4829d0481049e11f84970ab9012602485c10f250156162895080931e8c3cf81270ab6167c11f8241031a012402a879b09ee10e44b684ab0b0a015e354848e80ab049c12087a30ab6167c11f8049079212742c883cf0ba5012602c805700aa012c0248047020e002400581ad06461274253859113521e9a093c10b00ae015402480470b6a08fc120829d020e0024093855c853b040c2ae805900ae1d0c38188850a4505762b183aa824f125c0d6410b936226642d287a30abe15ec08583eb0ca21e344d387a70b4a1e8c4cc855f09e21e7c02b874300921c0c0938781053a092c3c285e70bde1e3c1e3855d048a05744ce81ac8bdf0e044bb858509761e5a2f3c10b133216943d1855f0ca21e341f586df0bde19ec3c983cf126a1e3c3bc838112d10a762af877d03da162437085e50cca1ae414882610b5e13d429684bb09561e5c0abc2f30f35049e12c877d03da234c3c48179059a049c1cd867b0bde1b7c2c441278aa616244db847282170fac328878d134e1e9c2d287a31332157c278879f0af625cc3bc89350f021df412c81f703da1e4c1e7878f0b121b7c37086e50bde17942f386850d8219943238291052e081c10483810e7e1bfc03483c1077e1564093829d02ae042c03f80011102051a469c47b0f2e05e425d816b0b1e061446986e092e719443c685a50f4613c43cf89a70f4e0fac03c8073015a0ed43c4879308f60f3c3cb878f097610c41c085850dbe1b942f785e70cf61a5c1d1897308a525de2bd893508f61de43c4877d12d200d4341863512ed27062538462937b093c2c445a5921e1692447c6cf0ad516964d387a709e21e7c4cc805900aa012c02389010f0a161425384bb09561e5c3cd8441137a169424e83230016041c44745a58b4a15724dec3c50aba169424e49bb88820afc23344f189e226c6212879289e319443c68999134e1e9c03c8077137a1e8c278854d134315ac253886a89e31e9c27a851113621e6c278856b0d9a1b3c2f785e50d3a1b842378585059a26ea278c7a700f201dc039855109e2129c2c286e10bca1b3c2b683b3134126f63d3855f138213d428889b10f361df40bc857b08ee11c43cb869d096226f24e0c7a700f201dc2a7854d08ee11f425387970efa1e240bc8431059a11cc4dfc69d137b17bc36f8584937712c43c484790f2d26c628884390f35269e328805900aa0f4c1ee841a9103220430f49998ca2016402a841f079e1082328c9b11332269c3d387ab07d6194448987a292cf15ac25d886a9227259c48949a191921e22328c5610af619441d682c513421e5c23b879f0efa13ec0bc8597130211d24d0c7050de2179c350877d131710c44a846518ac215ec05286510f2e262c4d089350f021c144dcc2591359262e23e879f097613ec2c2898b136f22ec36f465188ee1e7c3be84fb02f2165c37885e70ca21a84110855508e126d62c4816b0dd2238410349b19332269c1f5805900aa109420e83c7136126ce37586b78dda1ada4d8c7a7135f1eac02b8055050e1c1437585ef0dbe1624125898e935b17ac2c449ab8bd6165a4d4c86b0ad5243e48786e4934f016402a83d307ba10724d2c4f7087211ba4d1c4490ab9268602a874300961c0c05f800b01120b0c1c6499f83ee081a4cec8651109265604889949337098427a85ae933310143c949978456027c1164995855e0e324c9c97b0ab926460b588b8931f09043c2498d894e) (ReplayFast.packedGroup 6 0x140443b49ff887e27f61c3866a93f705dc0ba886e849b093447ec167040d2216344883e8ec705e43b1468991c6221447e4015802a005c105418f8cba1a240c7823293f317b437a49f78882135423149f582f224124f9c47708c518760f6829081e703cc04a86110c3927c6139821e93df24643a649ed85760ab24adc66b12b527ae1c0882892af07e43a686f10dea191c4c185ed04ce09244ab8796935f03c4441478f89b6164a033c78f000e000c0028066934f07b4365498b83f219aa1a3c34710d925de33586ee91e3099c37688f10b351bb612486ec92b3210441483ef103524160ff821c9163066c25048ad86a60d7418347778ece0aa41d6477384c6092c148476f8ffa098c11a476b8d821a04359857111ea254a3b3c031005a0eb23b1c43912b11d3e3a7875f90a612c4425475b89ee12323a7c8530e9e212a3abc4310962114a3a9c24b12a51d3e21984528e471c8c42684b110891d36139859a8e97212c4c587da8e8f0d842928061083d1d0602f805b083d1cde29c853f09391cce223855c8e5f20f440583b90f6d1cae15b83008e4f1c7c41e407389ee20e201dc07300751c8e25584bb10851c7e40d83b70f6d1c6e2238449001d1c5e1f486f982360e32085c10b07a21be215cc2a305721c02389c9bd0b0a12ec3f3470f849e12ec37d892d0b0d1c2e21881790e0f19ac2398397872e0882380c49d0da613ca37dc16b117d1be61e283d50da60142376c1f902d6081a371c26305211b7619082ac8db711ec2bf46d3893a06ec25246cb83fe098c0bc821d0c9b193414846c982d222e2007c72f001d1b1e38d86d28d8b1cdc36546c38e461b22360c7330d8d1afe39d86c48d671cac36146918e2e1b02346c70f0d7d1a1e38386b28d031c9c348466d8e161a32330c7130d0d019e38f868080571c04336401b803600aa010c6fb0041004600886608077006c01d4039803600e2009c06b0046004a003c00700cd001600280668007000c033400f8ed6003a369c757001d1b2e3b9800e8d931d7c00746c78ede003a362c777001d1b0e3b3800e8d831d4c00746bf8e9a003a359c747001d1a463b1800e8d1b1d2c00746878e9e003a340c75b001d19b63a0800e80bb0174007405b80b6003a018c031001d00ae015800e8043008400746618df2003a02fc05f001d00b6016800e808b198402240018cc20002029c68d00a517e635985f88bc31acc2f045df8d66177a31fc6b30c7d177636585dc8c531b2c31446118d96184231cc6dd0c71183e36e860e8c6f1b6c31b46078da6181a335c6e30d85021e37180868cbf1b8c343465b8dc6196a302c6ed0c09056e376815a8c4b19ac32f46198cd61862305c6910d010a7e35f829e8ab31b242ac46078d8a1562302c6c10ab117f63638558853f19b414f415b8c4a056a043c60b010d014e30380528bf3181402940458bfa01122fbc5f7008917862fc80448003178400045df8bbe00022eec5dd0001228622488b091370ecc4d345d5804a22821bfc02711350df600b85d486f710c44bb436989ee132205ac025016907be03781ee828f01b40a34095802a02520b7c01702dd05c600b8170856b006415a403780e20da2009c013006d0cde2b089ae80f301e419b437980622412170c03105c10b7601882dc85bf00c416f42db80620b6a01dc02b00750b0e03c837e83eb01e41bc41f380f20df2051c07906f5007600e80a280ef01dc0f9414d80ee07d203ac075029900e60158038830300c445640bf805a02fa060c02d018100be0178180818700b4061414f80ea053a00fc01f05851e8e19787a28bab10c421d843d000205c42ea86db0c4d27a622084d708c5279e18f84a293cb26cc2cc49e3863e12724f0c31f06c5276e4ed856c93bf081c323c6d30c8d1aae37186aa93bb157c2d749db8dc21b3a4ecc1390481275e26884d300a127560d0823e8bff17fc02949d3837606b24e8c563080a16c212fc25f0b11074e0e981d10439273e049825f041117ee022868d0bf527362558586939707dc056822112fa0e82277c4ef0a5517662ec80008dc31b8c3708586939305f421e8470938f06a411f49c58ac215fa4dfc40f0b691ade4df846e8d3b1adc34e49c3863a0ab24dfc553073d26de29684ef8b0e23cc35c44e189c61382276c4ed009e13ba4d8c43109f611c2350c6d30d4211c24d7c13b050704fc1d542818506018414049a7859a15a44b883a087f309e41fc859a933b02b41da839e8b4b15542d28598933311d44c8c6a10da61bc42cc498f8f9e20ec42087f903da099c14848a39146081a449c3e711250f861f083e300a125de2b588d508e525ce12587fc866f0cdc1bc496d83fe098c10e46c38d8615623c4c1790f1211ba495c51904f616ba471c01d003e0e323d3c16b0f4e2642464c76f00cd17fe36d85fe8f4f236c10347a385460c923cfc5d30b591e5e0fc82068f1b01241cd4789913e08723c2c1f7112d1d0e2af85bd0af51cfe25885848dff05cc23946eb83da14ca2b9c5730ab91b5e4df846e8da3129c23346978abe16b232bc1a90489185e36986968b4b169437945f383ee25042f2c6e51306087a109c09b0425126e3358656891711042304047879e011a1a6c00b011a258a118c49b048d055e1e48240808f221402340698716037a02cc4fb009724642cb4049913a19fa023c10b00f2))) (q (ReplayFast.packedGroup 6 0x1814366490382f2240c2b54111852a04441484a8b8b7616b2544c4010b61276e12789da950b069c24f4a8184da087253fc16b12d725ac2b54a67827e04e412149fb83da06124f4c06305b51b8e0f686e29383182c4ce488982f219b2055c473015627ea3d5c4bb001d1cee30286de8b1f131c12d858e8c33136426b80508be305e421d822101621772146c39f009211ca067c179015a0b3401a899d0cfe1a0c318861909360624067828d0445156623e830883930b3c168886e806715844138577039200cc3ed8179055e07dc1e98835070217c442589f7057e214c40b8439059a19ac34f8472812f126c2ac40338aee156c540884b13822a04425885f03ee158441385770ab61eac3d487750e761ce45428859111218b432786650d3e1ae453f87db02f209640f68221043a299c36581850a5a062414b80a5016202cc1308269100a058427e8033028208fc23189e9138e21b406f81bb0bb2014414c80970d7d29fe444864f03ee158441387c3015a29fa444c88910bd2a16540884b10be158441385770ab62a1440b82cd0fb605e454488890d3d2a26239843910a62a1e2668462950b2a0442582bf03912a060e482af0ac217c44134a4186ee0c1a47dc2a105c117c6218844d03ee1ea43ba87db02f205ac46586930d3622ec43d86350e9611c41108187059a0b440e980b3015a17c20e4c1f70aee15d42ad81c910be1f6c0bc8a8104b2081c3248631113a119442584310f4e129c25d818508e221640f184f50a9107260fb85750fb607244028593094e23ec42582490f4d23ee3d5873b11f507262ba85930ab615dc10285750f561cec232884b0df224fc520878f10b207244294a8182d62a02520c38d11262904541c1bb04892a06232884a94ff08840bc87da94fb07dc12c87a694f7092c4d348ed8a5623442b541c989ee10cc11387f10fb61c0c0bc88ec82b307240ac819293a7090412281d913a529e613681f70bca21ca53bc96f123e1ae253ac6170c8e29ce22a8a6f8aaa081a47cc793000a000c36141c5897610c427d8a750b320714237869f12fe23cc35d8587051614b20e2c4bb14e613ec53a8597069229bc0148599038a04bc21884bb11f214ac2ff867714da0d24194803694eb12ec3224a6f94de12ec539c6b914e323cc2c24a6f89f610c425d852b05ca29b622989b18d321b9c2c241c589f612ec0e781c5136229ae34e852c94d304d405f42c787060b1c1cf4a6790a6222e21c888a94a70014003802c94a30fcc4834a39875a0d741bc4a1f87e6165a3b8c3ef10390936044801c82531dc409487d504e60932490c1b10465093652886ef122d06c60a981b1032904a63b88045049a04a231ec9210dbd09364de8a390dd104a65298273025107360e6886c82531e743968769049e07e44de86e50dbe191c32c88d7117e08241268233046a1664485816100fe04a40e6860300a617741e7863d105e06541de8a1e92af10ec30346258c4a1ba23b8c0450ee21e5e1ee87d88ee307e4022895707ba1dc43d2885704ce09243cb42f785ee1826150801e87f718241fd4a6587b6007a381c16b0e05298e48c89168f2f1e5c30e4a6186ca10b247cc07100de14c2274c4e911f12896512816b0f29297e0148025073d17c62ff80138be2004a52ec4390cd528e62f68a468f2f199c33286630c8e196c46b824d0f2e08d451c8232808b01143f24a5b88de154c1cd4a598982161252bc2510986161a48ec91d0b31295621e817508e12926151832f003d0116022884094870b34176498f858e2922300c1c5031101160228a43131e20fc1338a5307d618041dd89590c3602942f94a5384ce166c3778a5191e626f2527c6470411263e3e787910eba07e411785c31076099c124898f0cce199433186470cb6235c1268797046a08cc2cd8a39921616640b08129039a21b427c8a38949b23cc327492d925a0822525c2bf071929261c1839a948f099c30ec2490c39291601d80e694871f3c51e883c9483044c045801c947f092411a4a3d84e628ee0bc856b10fa241251cc639032928de26a84669427063424f4045808a1f924f8c4c70d9122160ff89f08f0323cc480473d865a07d233ac7810006001c002868c808b21043e78a37110a0114189c8e10dd226f2022c267008a1bec41b89bd0dbe235c2cc859b1426280c4ac4045907a243c4de4001862619d4022873d000128de42083bb110a099c300c7910eba07e412789bd0dca1b7c323865911ae082411a85990b36242c086807f0a1a04a43004a358c960822519c0050cd928c600286c0945f193c32d8234945b22742fe4a2b89f61faa275c59309d60f5a21ac437086a1762442c88514530f4c41f4a278a0220e2474c64f0dde087c2cd80a511d12896035806f0315288e219881e944311ec2bd4a1f887e181a50ec449033e127a50dc0ad0f59286622084d908cd285e0b5864b0f2d285621e886e942711dc506c4fb107509360fc824c91e313ec43b4885910a20fc41488370fca07e43e78841045e283441c82670dda09244788643124a196446b8665046a08cc2cc898f077a063427a84cf0c0a10bc24f4a0d83f21f3c0b58433132a1bbc5064a1187d6283e052861a941b28044204a0b8a021662504c3890bb9281e26580450d61281643d821e940715842bd4995923e249422b8995041524f649e86cc9403) (q (ReplayFast.packedGroup 6 0x1a8a5d3c561074d2e9623e8742974726e42cc46fb8e06236c37d4ba191e62c0247fc6ed086223fa5cfc90f0b1106960d28004973b16e449f49978422265c10b44598b8e11625cdc2cd07de20225ccc19d047d2b5e28985150005011e0238ad688b3011c22c44e9808e13a230cc0470c311e3e023878e89d7011c2754005808e0012001c0470005001e02380069127011c44944e1808e13821f0c04707c1275e02389d6927f011c49f44e5808e13921ebc04707ad22ce02388b28303011c0c04051808e014226dc04709b5228e122823f026e228a43fc17910fe15aa5cbc04707aa0f44028465187661942546c1f915192be62198af89463011c0038a309193011c209841511912e561368858972722ec43d8951172315541104b8f84da087a5c6c55b1221028e216833501450ebe4d2889f043d0be620289d10efa077c13f8b4302660ebc17c842c9717011c20289d10efa09f40c088808c1f183c3104b8996be15c25c3c04709b6127a519c047000e28ca5c2c35b17070f344678b3d822a2cf25c0c089017d276609f89d896ff05e4218816b08ae1a4c34d887b0c6a238410e81850516081a5bec04707b60f7c028459d8b3a2dee4c08b1296f309b42ce4b77808e001400180070cc106ae24e81ab09412dd62ad85a7093906ae22481d903552dce02383e70f1d0f6602383d90f1d0c7616683b506d201241d041ad801a0c740d64b3d826a2cf25b8c4ab0fd12dbe12587dc96db03ec1224b6b8342127a5b4c06300ca0a1a5b3c2d7074d2d9628087e896c7096c0f5829096c318dc4a24b5f8f021b3a5aec5170b5900e6023803896b70d3c39e4b598d7a14b25abc5850bd61c125aac1c50fd52d4e0dc8076935726ac39f4b518bd61d325a7c5010f252d360ff87dc96970cc41924b498e7616125a3c7ff0ff61ddc3e34b458ff605ac3e34acf8fba092c5674b43827609fa5a0c3cd022a041259fc7ff09761fea59ec08d02092c3e02385b1161e16b2471c0470006238a59dc43108a52b4656887ea9673068c11f432d869e0cb40f94b3781760eaa59aca2d13492cce0d3823e9663105c597c51b0b592cb60ef85229657011c002800700061b12587c13b03011dde25d8a7c819f0ed406741298b2a04a2290c55b0eed147e28f80650a4105a625d89b6802f005c0b441c980520722094c20502510ae615282b895bb10cc56e495f8872257a56cc44915b100ce2af803293db110c4f64ae786ae2c3a22ec45d15cd29a60468a68965302640474b2784b2267a592c24f0a0d2c8e12586e29643093c2c34b1f84da2b4a58ec2af08c92a4654886a69637092c5808aaf0dc52c660b58882962f06a424f495d84c6257258ac1f7044110de21b815108a9073e2868599039e2c4a37fc97f0dfd06de4d68598836b06d40db8296962710c42384b09961215aa3c9c26d086205e44c88470808f011c3c949e589f227944b746a182f21a82588c5610ab92c3e15382da961b0fac0254b0b84b207dc1044b098d9a235c49b4b0787020fbc4a142b985760ae235bc2cd0d6d2c1626181eb0a592c0e13b85988d1f178c34783fc8d0b12ec3424b018496161a30fc61f028d2bfe15482da95fb0aa41704afb8206091257cc4b108a92bde0fb867495eb0e04579c1f70cd52a6654c856894db12ec5364af18d322bbe36a856a95db1b944bf846e95d72abc1494ae9854a007a573c2a506752b96335864f112d2b8e1c0897715752b8618388fb06112b7e17082a9054e127256ec4a909190e5e2ab839695b720143b187fc95b306a4251439b84f6069c28e85b50ab6127a129c5850b1213041298944815722ec37b8a5b07360e84285855307060e140554a5b91761bdc52d4ad7844e00e2468c1ed0ad623442964a6f888a119a504c387141111661f184e50b25071e26282b2824716644858123038e21b200cc019002e1162227c44f14dd2b562b588a5129d1de63bc8005000e000c3434ad383ee0872568c4f70fd12b3e3e287eb134e1f72529c9f50fe9238e4718a5289d3238c274461991c618623c7c8e30f1d13ae47184ea80bb238c02e474191c61d02085c8e30215016e471805a805b238c016405f91c6017a3b3c8e30ecd00c647180308eef238c3bb489391c6224a270c8e309c10f8647183e093af238c4eb493f91c624fa272c8e309c90f5e47183d69167238c459405191c6014226dc8e309b5090e08a824286770cec00f4acd87de165a197c32f06452b2e25d88b891470454083488383ee228c2b540a18142085a0b4c16902c6220a564c16503f6082a189c313117d27be1f789ee958f09540b6820c958b0b6c1d84ac3849207e43d34ac184ba162255fc1c5001d2af61c083ef07392aee1f7859a95730d8424e4ab78a36104c2da41238242048c2cd4ab58b6a14e42d84ab383da09644db4ab18522161c557c8f30cc92ab60e781c305212aae2208a369553133433d48fd84aa23f2553c27b047d2a9612a820703660a421a4c34908dd2a8e0ef82869543069c13d8246953f096413681f70de21bd432389830bda081c10e8a9d830609641484a9b83ee09ac059821e953325c44a1494984c6252254bc13101852a562f38940939708a42be466f82f20b344e54507925a161a15ac5070bfd09e633782b4825b09e410f812d0b352a4e13c80a9043d2a4624d8220951f21ec1104a8d8ad6) (ReplayFast.packedGroup 6 0x104c28b836283bb116c140833900ca077402e8103011e0a741d2855c805f00bc5ea854493d304fc61d456580ca01840ee841f053a01722a2c02f08fd0a26511881c805f0f4c2b282bf08b60f3c01785cd0b520a242a289e9050d16a60328c211771159619c801f05f60bdc01783d307160f3c14085cd177215142b282870276040409f8c3b0aba169e2248c488a8b0a1c09d813f0751150e2078c4103021df2017c543057e1214140827d0a86116c15f803b079e0f540a7838b042e08ac073886b0e5e0f4c5cb8261005e1fb442d82ef17a1057e41287ef0f0a1f02017c28104f600bc22d855d02be16a46108545069e30dc0df415f84c215742d085a703aa057c12281030cda2f4c3464543879e0a041ea827d029e2e5c1e9838b06720abc17b801f05fa310413e827b04c2085c2a1847e93c3104c28d89e08a872f8c11580e70e4e2fa40d085430a22128418f8c55800619d45198bd30d81314e288849e97d32fa441187ed18a31efc05685f297d315a4367891f17d21f445e987e6987b2ff40d0849f09460c7c2924bf997f2216a61bc23b07992fe642787d710aa1fb45bac4ab050b13dc5594281850a0a02144c5650ab90a16144845b189e0a125a1c24b18a626f2588cacf0fdd0a161e78284911b20044de87ec850b223414482bf07160f4c06882850512116c5fe8261007630f41158b4301c52236144845b10d510360058321186d0a165ba813f0512116c1e7888d050a2c445fc4285911a0f3c5ba813f17f222341e783d305120afc5ba840d1842121409f8284911b0a245ba845b1119313e2af855c98971fd405687ae9873214440a882506d2215a61ac1df0b59290e521880a93eb27d451d4b75972e30ec622827e93eb16244fa86e493cf0d84003428998720a241e281ab027e09fa144c2890501150e0cf80050892279a144cc39186a0adc1c582fd0512150c5ba855f1896077c6274c4b8abe2e5c1ea83cf143a16b42bc8c510276312a621c2491885314e312823298a3053c13f80e70356017406083c9011d2dd65cb83d3079e174c5ba81df0b4e313e13f8137079a12542ae4c3d907e1fe4393824b0b1230f44798bd10fd92dd650e85ad0ab62dd45fe83c904fe2d0c6244c4d886229b22a1cc39186a0bec288886707162e5c50e854304fe2d0c625c1371893023c02d4bff93ea1b94624856b17fe1b3443d889714a5150e28881d903ae150c2a64a3b9006216c51d87d8989324044004c4792021fea4fac983121a15ac40089f50fad30d619c8a49003e0f541e6800b18690a2619c82f7051231062b1840f074d0a2661c8c41027e0f140d58288988330e419c82f7074e0ea42ad813b17fa0a225fccbf9083d0a1614285cd1773077c5dc4c3985020f4c1e782af1872104c6108bd9188131160ec81d7037d310e4018857134e1f62620c4130b56168c09f8c2f03ae15346204c399872002c1518c36987330ec19c801f187209fa620cc07106e114c34c86e7187f161441f4c3d8ad21b3c4798589107d30de61b83cc9877018c09b87a3079930e617d83d500ca01840ef81d70f460f3408289930b42157c2a6847e8e9f2f642c286e50dbe185c46b874f08a62f942cc4c37822a30d609b810498672f7c42c4c3188fa1492617c00711f106ae0ef88b1035530b64c08a0a94d707b427b84ab14d5302e400884f10b6215460587ec985721443b187d8978307e45e04adb95b61f1a529ca530f9530a641d8839183a1f3a613c8530956216251fc1f9147d2d165a287dc984b14044284c23854a1572610c2fb066607d22a1c543037d307e001800e983b05e44454bf781162fda60dc7230b0d1d3e3a7885e9833200c60bc7ef0dda1f620eec44503b9305612c87e6982715e41084c11902a21444128857181a1f02607cab30f8d19be3ea88110f7a19bc4104c0d815a0c72605c4ab1641301e3918c07109107760ee81a302bd302613d827d0009301e42884a910ad30163e888431807282c600c9810ec52836506859897ff21fc3d64bfd83be076424f4bfb8fb6217c425880510a621640f684f7049605a25fcc06505112fde089810497eb218441e4bf380ca018c13f494f9092215c4a7885097e310e42384bef82f21f3a5c9c8170fb6214c42f884b104e1f0c166875702f202b45c9869297db185c4bf8bed17d32f645f44bed908620744068beb859a257a5f4c4570eae1fa40b587d297cf14044274be58a02210a5f1c8490fb21fbc5bfc1f716fd2f8641d883f17be071441b4bdf8fb6212c3bb87f097bb0b344084bdb805e057a5ecc4310872210a5ebc84d0faa211442a87eb086629fa5eac2bf09092f4e0fb887e97a3193c36785690f7e1e144114bcf850e090255fcabf0d0104d609a808d01852f360b5818697972c4c46ac8d50ad52bfe1d683ab06ba2bfa5e4c1770a0a11c25e3c40708061afe00286be966b10e459a4b5389ce164a0eac54d03aa2d4a4d7c0ed135d2f1605c808e978712ac5594a778e0612a453b4bc1849e2c845dfc625046900761c686f900392ef64ca86ce977712ec2c24bb983ae153235fc003000e1afa0dec54f0a8e06f403b4bb78c5217da5dac24b09562ece0f689b69763001c00180050d8d2d662558b588a130b5c1d442b58a120ad25d7c14d09da06fa5d6c5430a7e06fa5d1c26d08d62e8a5d5c6e512812ea64c186070876)))) (q (q (ReplayFast.packedGroup 6 0xaec1e78b97033a090408186c28e8f0f1c0178747056e2d423a3cc970e8e158419c89ab192e28f62b08c3e93572ba42ae47478e8e325c017855f078e0904109cc2304251d1e1e983cf172e328c51e83eb0e8e329441f8841107207744d58836994b0f1443384a1034203da651c3c7005e0aec5a8c24101ed28f664b8339005e2f445a885bd14792d4664b8477079e0f4c1e3802f055e2d44120886896a3325c19c83cf07a62e5c5e883eb110e06845a8884099431fcc63587c896a320fc5a887f8992f325c01780f7193f0f1c1204247833a091a51ec55f082610542d78519000d21a651e8868993b07c40df4c9b83ee1e9a64cc2630ff521a6402885f049621a264bc2bb144532562af85b08e83157c2de892a87971d9c3a04231879608c229ec53d037d2ffe360868d0d0219b42b5816b17fd324e28087d290d3212c429886910bd16a620085a8992306745ed4b19909e210c3f48b190fa527363ed8817104e033c3e140578956015c4e64c8f83ee2cd2484c9090fb1323612c89cc980b06a4123495384da3012434c75710d2254a5eac7cb169e207a07bc3d301ed2b6e5ea8c0481ef03dc56d833917a128f651e8a27189d31d602e805f00b61cda56dc213079e31d44fa8c8b055e2b6a645c84910ae1f6463dc4fb0f252b6e4fa883b18f607143fd4a3d947a1bc430b897f15b620e43ab8c8a93eb27d442f4c8b84e6301263ac3d301ee084c1c5821718e93226022880298eb11dc1e78c74990f13ec642ca9f126d320e41f89f503ba313c37788f3185532062bb82148cdf204441087eb0f7a0ed43374c7f93121f1263acb110ff2310c09489f4989b269c3e949f5900a216453d87da91bb15dc108421387a631d401780f713ea084c1578c4d100623744244c4d81ee00bc63a89f504260abc6268c7d8ff62d143ff8b3f0fba2b2c4348872989b31b43728647189a21143ea86ed0fd527d61e88bd0842727d441f82af042631ee62687d518f331ac5268900989b313435cca7b0fa1084e2af87fb0f8e1ffc59f843108a6247c35c896f09ea13dc2d787fd0af2268c109866098ef29ec0074c7581ee31ce2af8c3e981b1fcc60687fe98e314740024c0d8fea1ebc60687fc91bb1f643f7843102d623743764a8983da05a24fac55f0b7e2a2207bc3d301ee0e2c63889f496a32d444804c71879e085c022856b100631be36788f318d903de07b89f59002216c125826313e931ae0bc896c81ef00bc07b83cf057e31ac1c582a517ea15a436788f3042e31b62c4824b12821f72635c563188226fc1af82da98d3092c12c87dc98cf30e4615c5890b0a25cc25589010ffd30860228804947b30ac4c08c20940315ac36a86cd113a235c56d8a01147931960568884976f0b345db4c639002213c3eb85010ec6260443b4a3d8ffa28f43e94bb7976e15ba630c4ab0a59317e27c887713f22c8a62ec80512ca217a62dc7ff02521faa62cc08d00592dc65b887ea98af098c4024c4f90ee1fe255cc31f157131261b5880a988f20443de8bdd1339072e11c82350396065261fc45b0ab930f61668bb78daa22744a84ad7859a2542529c7f504c6294a55fc8010fae29ec42a4a17976e05ba044c08900591e8e24e81db09451cde0018b2b000a2afc35f45cd8ffe26f43f544958a3a066c24f428190d22c820d2c35b0f4503de23f83d301ed03fe22481a5093d03de39b8281055e0ce41c58b97079e007c17d8a1700c203dc07f83c9092a126461f8bdb00b6023c10a80b7045903fe2d3805b01fe0f3409e808e8b4f11240cf84a281ef285c2e680f70a9a06e424f85a7042e02940228c3d1001285e2e68a170a2a2b5c2898c3b800a1b0a50bca1d0a9a06e40f884a1063e085c50b40f781ee03fc61d8050987f011440087fb168a15ac5ffc8a51195285e50b8b2a8e6f0a0419c82f7003e0bec4f08511172e28741c582a50e6e10541e288b1042e285a39bc28106720bdc00f82fb13c200bc6208511172e28741c582af156a16cc2ad8737093e0f240cd8217169a285c02d808f014a02dc61e8bff04c6200250bc00314662ddc51886750d02092c50b4c3d969a15ac36786cd123e21ec4aa87fb168a232a61dca1d00b530de131887e986320944a18814969b07dc5a64a97808a1fe2073c0e704262a5c0714c21900628044284bd584ce1fea51dc339003d279e1338802921305ac3f7428187a60f3c14045a988261054617456580060412140c2a5055e0a02152c80304c628ea140c14d0dca185c48688370eae15ac427414d988e162439f8972805f053415d802e83bb13ec280884c805f053415b8481050200bc0a682a5079e279c4f482a10546077414385730b51077613d83a517aa22ac1aa8006829b00bc140833917a205340ee845b172e313c61e41dd829a0ce40178bd105020bdc00f83cf172e0bec0d081dd187a11242b2874f879209122b2c4a103be30c41b0890900bd077613d827d13c223e20a6c02f029a116c4f48c4f050e0a040178339029a116c627838b079e07742b2414d867200bc5e88281055e0e2c1e98b97042e053460382610e9e2f8a0a6c27b0abe05342ae844b033a06fa5e8c47708fa007a017c02f05762f425f4c5690d9e23cc61f49e7854a0a8c2518bfd10ce08ec1e6813f13cd2f5613d8413000d2f460178a23856e120a2a2c1a109450e9613d827d000e) (q (ReplayFast.packedGroup 6 0x193c29c4707845a1e0442d453998d61f5a1cbc6cd10f61b5444e86cf02f207fc383423185ea1e1a116c3cf0e8e14e43858cdf04622f646718ce707d61c7c2b486cf0daa1b3444e887b0dee1e4411687250fa220740bc8bc908e60e5c52e839d0402080c6724ce799c61d1c29c870b19be08c45ec871f0ad208b436786d50d9a1c943ca87d1103a227443d8bc902f2262423984f5072e16cc52e82610402080c1118ce58166072238fc93b0e3d08b62b486cf123e26341164ce3846220e23a9c005000e1a02385c7470a72337c49f82310e16338a29cc75319ca14e2364c4b50d9133963a385a3193d33861bf84728a7314e429f802f045b218c116453989061d1c3a985390b7208c46718ce10e1715ac366887b0daa227436788f30e1621244a087e68e1723cc39f87ef104a1f640fb870a99c721443f48b1984b22c62670c563137e2d9c5e9421988e608643024cd98cd60e0c1c2837e8ea7336449f875292c7018c032851704fe16ca2b2c565000e258a3a9c3cf054a15ac11886cf11e61d4a66fc40f0ac62ad42a18cdd881e336e09d815c99b31d1c2dc856b0d9e23cc1528747046217043a9c8370ff21d4c41c4cd7906e12c441c422d845a084266acc6b0fa130660a68c19109108c648c823099a709ec4e3805c846308c44cb83d318a9333e0018007199d31562b586cf11e631b41524231932e2e5c3a38511143a0684443849f09420c7c118826104f609f462a42318ab608c455a4cd1809a2e5a667cccb0d893336207877c9997240433040b9817200b20e1c89d0d7a13fc58981c30a59332608f81468cd319a45054cc783422bea662c10300bd1d3e0f983008e8f1d1c3a7847e99871b4c5cb4bc582062f12660c1c5107523c642b88f1100532fe3d789010f8132f641081c5104932ee04180948e7b153439e84a08e9f1d3c1e78840997306745d649ab8352271c122813701f6275c4d54cb78202091246dc45711b6267a65ac1d9048122c64eb8515116132ce0d08244995f09241484bd18ff207e43f242f580e201ac3c582cd05e92f1604c8bc48d831b041e64251898e09442c349ab889226ac002851501fd2db622383210da50c6656c831909452a16223832113562a141cd4ad996da01423a7c74f079e20f2360cad902061b02434c44706422f423a7c3d307a221a43a7891989a62e5a3a7c9190ad60f3c3a78cae996301b40378294995f1b3c41f8cad91e624043fc474f90d21d3c1308caa8e9f21a42cc84f5172e06843a784a09467000c5194341868211ba655c241047e03ec65546dd888e1b720bbc1770a1a2c4a655c1a100a132a636788f31581329e47984c50b093296014802708e52636157898d005d2be60b58af898bb26243e84bb391e61cfa47cc8770ffd1d1e1e988f90e8e317442e493d84962eca47cc93d11f21d1c55f885a98c7218c393493d8e8e23e422f893d158b2fb433d493d83ba2b142b581dd12792b163e387fd0872240a10dc3b3059a086c35b48f991f213345624a01849e07e4119460182ee180247cc74711f228044024c37828a17d2500c7db10ba07fc61b48f98e8e2804631445f88be00ba3a3c8f90e8e2fb61ea86188e8f265c3a3487983ba16623a3cca511f22e5c5f6874710f12fb642e885f17da15aa652c8f91947138c5cb4c9784da2172620c4450886156c2178479187a09845e9841318812f4e13e827b00062f4a620c05f16ba040c2e083cd0e362b9c6208bf519461f5c3f68c971281328e2b785cb0daa1f143f0889d194621fa61ec55b08f22ad4209841502ea1114221805d1463001c5188a3311c61acc34880310872233c2b58c3d0d8d328e0fb87df15ae1f125e9c26104f609f45188a3317a619d264bc1790dca260c5694b5d88262d72610c815059a20923b1c1790ec607dc44f8a8097f3235c505883897db214c42c86cf11e613c25f0c6450b312f4616a82ac973321444d288569727040412047478e8e2fe2438c87100bd2d9601784668e8f09843a34b51800628c247ccac511f12b6e002800700062ec41d98690950b14545424ac5805e19ea51ecbfd1665288e00388e3158926ae18f8513093923e61e78841079e20f4434c3cf0ad61b5444e886682eb040c120415b82c207ec0ba815a90cf1f3c3b188388e8f15ac366890d11ae16645b28a0b1756214238dc7d910b62f4c3f7451f88861114016439b800e04041e6436395b6212a17dc2590fd9084e1338c5682af1f2c40f817917e103de5f88475059a203a017ca2301ee157c1098a230e8e0ce45a882f701ee00bc2af8c95156a0f4c5cb838b042e26ac17d82b704820f240ab85731732112a0abc10102060e6c4f0855d0b4e28cc59586750e361ddc34040f781ee0f3c43383d30716085c5f040f794460f3c4338b970e8e0ce4017845b08f60aec16180f702ae09041e48101147a0d8c0cc823e86c7147c16e836311f1219e5118747067211dc17b8ba708fa29241e783d307160f5415783cd10ce21a401d8101026a053c06f82171726254c5f18bed0dca1cfc41c4867944611dc23e8a4906722ba45e883cf07a62e5c1c588670a8a13d410b8c20991310c41b54c219912308463685eb189d17be00785ef0d65308e21c847282af055c2a24bff806200b41d44a2396a2288c5a88b97005e0abc07b80d10482040c5cc8bfe96a300bc15d80f7047e) (ReplayFast.packedGroup 6 0x153a63ecba31501153e2a7857a98df08a42c0454f8066160203cc54f00f21522621c5bd0a3216ba609c003000e00143484c0f897e05b445c45f1887a17c217cc56305f1094e52b825293cb12a44f24bc98a5232e2598c5631661048e03781228e9f006c3a74b4383f22d0a39bc0070e6d291636d8a4489d7001c2754bc788722f225c1c40f17052c960fc8b2492ab07dc4aa48b1809a22c20adc43d02b52bfe2ad8afe91cb15844724213845e084a197c405178d06b603281ac85470a8c197417b8bb62514436817b0bad01b6036806f052d05ee27f817b08e11416282817f17e117962f287ff0f8e2fee12c817903da19322f2c5e5160108962368224976b089c2c04b65844e1b6a5a4c307061223ec1af8bf30b692b3e2de8c950abe22ac28b88e7026e0f341988a85064928c60ff8a308aa315442a784d30a4d2a5e60f883a949f07fc04b8c6a945b20fc41b8cc1108126363038baa91f3293c5d546a3906e21043e78b4f1071083e1e9820e8cc31f543ff88450fd6198455a4687903a1f843e58a77103d15063f384a90fd1141e0058b490799083e626820f0d8e083c351850708be0f3c626847b11f228b43f2854112e6263425584f7181d15063438540945b1a8c28388f91433157c179498d931a093c0fc838d012224b4636498d8fd62b443ee87c5176a1fa2326c64d15a523e610783cf152d23be516836a8a0f083c62685070d8f1ab43f74507989a141c35c88448a0f313410784310d8e12ec5a68c7d159e2c0412586e50c2e26341c680910a0d1b1e3ff87d50fd60c4e0b583128d5b310c40146878d46157c5f2466191de1bb2279c0030d010c2e42b84fb10bd0bf619e84f2841f198417e845f0d4631345cb8a19041e15e41b1420f972e0bf422f86a314320f4423d8661187a157c4538cd1189a083c04d85650886041423382df094e27b418585410d0e25cc428468788721d6c27b86ad0cf725fc5b281568a831ffc410884d0faa2f742a0466185fa0f3c6688c4d1906117c33d456580b6017c02e856486c7157c33042fd8d46313424083630abe31bc17e8c130cc332542d68bf316590bf62af89a311f20abc01782b705fa129c07388650d8e1a0433686870cc210c422980ad03fe05e4547869291f3157c4d183cf10c60e3401c83d101361ccc3a746b98d721fea3a7c03100be1d3a1b1cc4d19422fec1b181dd1916071447c4cb983ba13dc4294ca1989a12043518ca1056e219463a88dd1345328662686a311ba0e3404d89a30e6631d260fca7b0f9d30060028c1e92e725cc3fe48f9909a1f5460088f88093012423a4c6f8d4615841d5888118262c3a3a9c0030ea53136351847d08ee0f3c61e883708fa1fe440d880b0f9e0b34218853c81cf027c11380e6988326141114c3d8ac22f92615c9950d3d2f965f283aa817f002c05f4be5874e2b9c51b4bbf904e140440f4bb7901e140440b4bad97ca212a5b2c98312fe2d925c2c803102a14fc3ec4b6586d6328259eca2d12a128de59e83cc8f0f02b411046a38f0e1f5c0d786a31002213c42a8c6b113e3072351c6a308be110451b878710b606bc55f4b5383fe092c5808263177d05a60f384ff02d12d261ad8324956b31ac3ea478787a61e1a542c4430ab9147e28f855c863713dc410410580c6002c18d8105079928c61318896942702f447149e388621f9a4b9c97318990ab61af835b055a017a4dfc06300c2148a1a6c51b13c50236046833f06991e1e0d7878710ae26fc428843909ee240c3ec49bf8d461eae22f8ac48f0f06bc351845f158a243c615475b88721d6a360c31f0da519ee30c867a8d4706bc23f41818ac616c40ef8cdd075606045c288e28b7316142c4824b167d13ae00180050f561a021ebc5230b6908b62b18b66835f08b4275822d07ae1d1c0d7845f08f2204c2078823059a20043eb8aa9109e150621c853c8a7f0b3429ecc6b113e25421ebc22d09d60f5a29ac27d02ea016a275c7470a6a16e427545358e8e328c29a847916ca11146208c3d0a7a219413d827d146114f63a3853508861114620853990ca017a29ac4410a22133424f81a1172d0f5e3a38b9d0e8e06bc116847908be10042078aa907ae100420788610ad21b3c479841305be14d466883c509c2119c4f6844510ca332a29ac861089731bc2b443d790c221443ec8815104a10e45db41af845a117c3a381af156a156c1eb85b30a6a119a1ebc22d08be1d1c0d78ab50ab614fc233433f86620f32154c675049e2dda0d7c2a907aa2e5c3a3822d08be138433d8467188a156c22285ad035e14f2154cb970a7e3114116845f0a7e19ec29f8b9708ce2eb422281ae845b1d1c11685b916a60f5a116c747045a100419f422d845a1d1c42d884705521e1c2e0833f845a20f2154c22d0e8e14e413d827d16a2145c1548cdf16ba156c411874704f609f45a883a5067e07dc4cb87ec867f213c3a3827b04fa2d4419f826110b61a8c42343a5863e330a154c53f0e8e16842a0822d0a7209ec13e8b510d821574154844b19722e5a154c2ab05520e92351c4b108621e843b687310e7e2d24372838313061a8a360c31f150a1b0229cc747173a14e2267c4cf12c11e1e21885b30f0e144434f8bb3109d1e1e2d984f508e205e43eb470b8ac626fa29cc22d0a722002383c24b11e6196c5808233094e284a29cc22d0e0e))) (q (ReplayFast.packedGroup 6 0x20ec35c8431183e0d8a092c413081e0fac01785bd0b6e16fc092833487b30afc48883d115fa07cc17f4335805e16fc2db85bd01e506065268a30824b00e4606847b15c20f440f940f380fe301c5ec833480ff20ec60f87f8805f157c017807f13462a841ec8ced08ba157439982f3085e03cc2d78ab709ea2cac0018a3309d6328400740f3954233b409285ad080203ca092c4f50a363512079c413185d01fe2af807f0802083c2bd407f87a61174017855f0af6083c20a807f082616bc638869080ff157c0c0845d07a62c443568b4d005e0eec130867b144215f45a386610452031435c84bb17822c942f2810d00fe0494079467b8af61eac240418187a611740c0802f0abe268c348867b008e15f20c0c40f03021df2348c5b10b5e2adc20a851d1656000c519800718ee2dda33dc02f0abe11745f9867b0af6083c2d583d1021607cc57e80d1060119ee017855f05e611742af8d20863b292418e84a088bb157c01788e7080210545ae845d0e8230ba22ec02f11ce10045d2855f0a2216bc5ae867b03b2075c48c873c86c71fd43e387f311f21eba18eca4908ba1292017c55f005e01942098b5d192a16b41ad83cd172e0c746a0823b07a62eba19acd0710ad0c7601784130abe2d741b1402f8abe00bc19a85230b5a16bc66683eb082a001c001800517621acc13f831d126a0f4c69f431d8abe001c0018005001e13dc3bc83d3015a0c743488a211a890cd6017855f0a5224fc5678707126a1d0c23b833519da33bc4c98007000a2cac519875303ee096435984b10f4d0cd656787070e8611dc5ec855f126a2e9449f802f0cf6313465c84f5082a0cd45d58674959f337c5014707974a14a4017855f0e0e33b46848cf1000e000c0028c130d6610e451988f99522155c0674707805e19ec5d2893f0abe304456785b1082a2ddc38388f8959f09fc2d58ace982300bc5d2855f17b223e420a8c95026e0f345a5897b8556157247cc77918262ec45bb8a3303fe2a4233dc55f115616bc20a827e805f0f3c0178ba50abe24ac28c8ccd1886075c03c893f08ee2f6465c814d0dca260c68b433597b219ea017c55f005e16b42d78ccd04f60f4c19a893518222d3458880910d5a096447c43358abe15741f5827b066a0f4c69684ed188a2e5a19ac3d30abe15744bd8a21181900be2af81df0b62103c19a83d3182202642be80db0af6157457e8d2d09da00bc2404c118af60f4c1c68c111aad0cd62af83350ab91a5612c8206866b077c0ed869507a6157c2d8840f15fa00e467e84ed1ab20ccc017c02f066a0c026acc3eb047e303234ac55f0d2a15742af897b14420f4c2d8840f07d63032608c57b08be0e32606cc0d152e3042066c0910199355e276802e95230b340bc80ad152225426aac5c50af52f0e3ff87c70ffa200c5e187dc822b0c845a04105879a04540824335866a07ca6a9c983129935463f38d4f903a1e143dc46878d0e20826a6c0dd0071352e0d084d3093d279642f826d13c90a76081829c867f2a7c2cc429d867e0a726a4c1f70fcd351e13689869a8b09f413d8c09000e1d4c0018b2b1466003c21884bb1941350e11388b49a830f340818d2b0ab934fe13e827b04c219d4604800700062cac5198bfb001d34f61a8842c9a770d5c17f4d399a3e1f0269bc133085934d60e287930fa9260642f88570fb2214468e89811839279642f884910ae1f644f288509a6721643f88bfb0fb534c642f87ef0fb20c2c0fb8d2f82f2261a4bbc1f712ed34b6221844500b934ae221844500bd34a60bc84fb130d349e0c681e08bd7166c2f585869a4b00cc3f84d238882068430c84a29a4312042bd4d1f8f7a07143dc4d1d83ba24da68dc1f711f1341641288150f82033c3ec4ce780c2018c6734c05980e3414422489980c6226413e8c05137d2d563f887ef16aa1f9a68cc7290eca1e642fa43b18e4a1d843ca85f4805b00c401683b09a2f1fe463587ce9a2b200c63587d8996b32d41224bb7901a2edc3c987c89a1b12c43f44d0b91e623a2616c3a70756343416b8c2c95cf0e9c1d58ae71a150cce1838305066607ca689cab50ffd34463e387930ff5271611389c49a1f20ec41f8839191a1f92616ca6916972d2c1e6495f985a257a2a0c5410fd534361d383ab054e342e53483cc935b26b43824987930e1662684c55f0e8216f45ae8ced1761341e42887d909ee3282682c7d11092210c0f684f7136d340e65087ce9a03254c4254cff954200146048c0499ef13dc67b4cfd888a110c00786b30d8a19b467dc4f7095633da67cc04d1165309e42f885910a61f6c6138bc919ef307434ec69d12dd2b6626b8ad899eb119c017846283cf09a40f38294869b129c255883908822a841a68cf399a630ba678c55f0f7a1d042de8b5d19da1de2677c55f19dd31f613481c8931b07dc63e898c99df1fac3a085bd16ba19d4676c41519d709f42d84cd384fa3012550ccd302062a82602c101180a33a2279c27b181209f400384f299d3018420a853519cf0c841cd4cd38a3a069c669844706421292671c97f130607dc54d860707060e140e485dd08de13f4301498d83ee263265eccbd103933764bf815699971a7c4a847078e0e330e23b87428e0f10c42aa842f17b221243e88c990a2231ac383864e998325a44be8a3099732e144124ca192de1a744c44c8388f6) (q (ReplayFast.packedGroup 6 0x304c663800719fe00440178bf50ad21b543668673113a21ec37b82311762078449d877885bb146c18f88a10cf50b0e1a2802d063e04141e882dd058627821d2c3a507a60d14016802f0ba6132428d868d0d6e158c2d8840d02760b6c20846b7805e2fd41d285690d9e23cc63683a507a600bc152468d8bce00b4264851b185d13261d283d3005e174c1a2877d09910e9601685e7074a146c67943a5805e00b41a283d30ba61e7c2d9855b074a2f4a2f3c02f005a14741a28aa10bce0f4c2e985ad0b66156c5fe84a70d1a2fd42b486cf11e62c043fc468d805e00b455083d30549179e016851d005e33341e985d2880312840dc854a868b00bc20083451079162e52b8aaf16c50d16200840f005e2fd41a285078ad21b3443d8d16868b100420a8413058e00b2176cb890fe50b1e5508c2e810b15a436686f70daa227433982cd1136263c4a182ed14b602140598553068a3382016c3cf00590ab64108a310f79078616680ad133a0b1c35b85530aae0e1427e8473112e09ac1bf402d805a00bc41e402d855a158c0f08be5055a162c43583d10ac60f4c5cb81e1005e141c0d7802d15d2218c573458b855a158c0f08be5005e0f4c156856307a22e5c0f08507035e28a40168543921e162a016cca3114e0d3c016844305761192291c2610e35141e2b1802f0ba622642a185b0855b141c0f082ad041e00bc5fa83d30dc228a42f383d1172e0f540a68cf9088a110c43285648a0f0f4c156802f09932fd448c42ad855a0e2c10b82ad005e2fd41e983d1172e078429181af0dfe0984264856d19460aec36786cd048e23cc43d873f0d1a0d3e081829d0a0e0f341a7854b03722bea39fc8250fde1b143c2894d02061f040528b288dff00bc0d78175099215b465182bb0d9e23cc12386c50d1b2504346452387a600bc29142ad805e0f4c15681af0b522fd42b68bd90d9e1b54479889d0dfe1cfc5ec892c8e7f1cfc41b46ff904a205416689510fb116a66518468899315b426485a90ada1b3c479858a8b532f64366887b0d9e1cd43d28825102a21443f788490a062a6c16681f719b20dea264c6d5113a1b3c47984c90b52162439f8c148b53207c4078c891085162e2c485851282343460a44c9904a20542648850855b00bc5fa8b9707a607842e982ad0a4616a42c588650ab61bfa2c5cbf508ce129c2c546ff97ea1e7c2ae8b2d1a5616a6603858b8ad21b3c36a88f3113a161461c452397ea15b416ac6cf11e6343a156c1e10b6616c40ba855b047e06640ce82ad0a45091e222846283e3001416a41e18802104c1e881f5172e091c5ce802f081e10540d785a916a2204c411884f10b614640f88535059a10e403c854b1002092c2d184a70376162c0f086ff0dc916a6123802f035e100420983d103ea2e5c1ea8b9d081e2fd42d4851903e214d42a584e10ed71dac2b448a58ad2229459d497389c211a2496c81f101e2b5c3e94247805e103c20083d3048e20f4370cbf50ad21b3c36a88f3113a319a123c3c7172e104c3708c09048d1b86207841305be1b841e289ed0802105436185350005068e00281a3181208fa370c401081e00bc37049198ad21b3c4798c6d107d1eae42487ef14fe1f623d3ca3110491dae36788f3029a20fa387c92511e63062370c3d30dc11c1e423885b0fae200438787ec8dc32fd46038be910791b1e60a851f8a3e1cfc3f446b98b1221243f7890911051a462588a7c8a6b09ec64f451f8e7e2c62247c1f50a950cd642788470962216a16acb2b0cea09643b5412591f60cca064c38d07a2042c04c84470e9d01fe2098415000d00be01785b70b7e20fc03f802f0b7a157c064840f0c362e9c44c848f024a30b411682d5178a238c5ff827b1671049603f80c9081e186c01785b70b7a226424785bf0abe2b9c45b8bc50a3e2e9c092838d01220cd2247c55f1542268c33d88e2866b301c19a434d84b2346a19ac7e5050b096443981f7125904961508a3a8193157c09282f3005e16f42df812501921f9403f883b069a1f3c14288388193157c03f88a7005e16f42db88b70aba110c29a8cfd01820322092c02f0b6e01fc2af85bf0b7a04944d1848f154215743998335185d04966038691116e1b1c5ec81250d711b1e60a8c04824b04943e987770fd11ae642287eb14fa1f52348cc070d222f643e7807319411ab613581c905191a465ec879d0e5a1ef44108845109a1f5405681791766193c34f822104462f1c239820304d608040e4467b8826146c18f83a5079a111c662448f80c633a21ecc43103ee25440b58c2a866b104c247805e824b13dc68140f3886223e203fc0f3005e16f42db88b70b7e2c4403f86ac81e70494107802f0b7a16dc2df855f01e6186c61e8a37185a0d8c19a883e86c711044884335865a157c01c8309055e1574217883b14da1ae2079c02f0b6e16fc41f833501e60494107802f0b7a16fc2af82bf07b224441e8838d00c62fcc2208d2b17ee141c2da40f3824a083c01785bd0b6e16fc2af803901e62d241e881f317e62ada19ac3630669198651989a716ed0d8e01785bf0b7a157c179883b12e610e454b8362866b00bc2df85bd0669049601785bd0b6e16fc092807f116e1b1a2f2c099071904962af802f0b7e16dc2de840f024a0bcc41f85e5107612ec41b45e590361fe43db8a3108bb092c370864e866b) (ReplayFast.packedGroup 6 0x576017801d055e00b415f83d30216068c03f80c9022a14743cf855b02ba1c9c11884a7114a20da118c495172d0576016801d057e068c28e82bd07a600bc085879f0ab61c0403f80c901320f2404780a502b9032655080c882bb2fbc163856b169a2a3c366410b803a0abc01682bf0346104c03f841500062a841e9802f081e042c39381150ad21b3443d815c83e71f6425d87d482bb20ec11881f3097620fa085c02f005a007415f83d30346104c03f84150006147455082af078e042c2ad8b29022a02945a685d30b5e15ac1308a050d9901fe0d1815d00fe0b741a1407f834600b400e82b700fe016c1e98cd3005e094a08ac855108e216c25d811484a70afc15e82af07aa0144163856b0d9e1b5448f88f3113a094c27a8281868a10c463f845702d62d1448487130fa9094e50e84a716761f9c3fd89bd109101fe1e9815d005a007415b81a3005e01fc2b18bff000a049628e879e80ff00b400e82bd07aa014401782bf07a6057415b82af034601fc10781250036112400282c7092a15ac25386cf123e2cec41b42318ad21b3c366891f10f62cec0f9c2530fcd0576016801d03460adc361841508261124002851d021504563f68801108e216c1408b3a80ff33fc361401d803a219403f40d38f4e200a03fc07f034600b4069856310d2268c5ff40d3805a007443181a300fe0f4c1e8802f18c6034c1078343074a07cc08a84f502ba0b141188855108e216c25d84310dad08c6196856882bb0e94118411d9252212208acb9716da0452069c3d103462a840ae401d80fe034c0d1802d003a032410783a5023a158c1168a13075504761fe802f034601fc00e85e50e4e0f4c06980c900f613d428d83630006047448c87310f421fb442d88230f7e223416782d10dca02b41bf82fe87fb00bc0d1807f003a17941e980d3019220f416ac72707fa098416a43fd969a15a436786cd11e621ec1fe85cd0e261f743fa87850f5d0ff641288970f81032616e8cd300050076064801c86c70d8c2b4884710b622342188aec86c71b3c36a88f3113a11bc2188345908a1fec389884885ff260c58a40c980fe034c0d183d307a22e5c016802f02ba083c1b1834303e60bfc0648563166d0d0e031831f16810bfe10781f305fe0b141708afd06421b4c27a82c70ad60cb636a8837113a24a2163c70710a905760d1802d05ba33fc669848e81a7068c1e983d1005a00bc0328aa10a3a07cc10780d300161e7c2b1811585c20bfa069c1a300ca0184550801d0193083c016838d05fe0c2404c80d3022a0574170407f8346104c20a83d103e62b140648863058e01fc002800300620cb2163c86303462b14209840f0a3a042c57e832c8193032401783d308260f440f982c7081e068c0168727068614740858afd04610d0e20a841311922cac5bb867509d6276a064c3d1034600b41c6809907fa1474085844901910cb6016802f04610b1e20a8413058e068e1e781a285ab174c2d942c390a21d6c42b41a3882200bc41e802d03460afc15783d30686223a0d1c2d5005a0b0c1e881a3041e119422283d5088615941a283cd08fe0cb417f434581160e32161c02f0586211c3f6884f10aa0f4c0d1834488ff0d5c1538b4a882300bc4cb41a3805e265c16a8411005a0afc5cb838d034611fc0818099079a0cb41ab80390601068e16a829d082200b415f802f07a22e5c2258bd3047e068c0cc848f800e1d3a23fc065005a0afc6958c9110e1104601784111079112e13e8b9288230f4c2a1883e87370f24080839b187510365cb839783322a9a176c48d0d52306a16ac02f107a00b417682bf081e00bc1e982d518c610341cb8865088611142f786c4872f119c25385690d9e23cc2c2839710a110361e383d1005a219465a83fc85ab0f4c16a856a87fb1054209807f000a1d3a1cbc8250fb2200c21c839685db00bc176883c868b302c37286170e061f5a0edc1db0b5608fa1a1cc0706850bb61e98c0705da0abc2b586cf0687247c4798585129d0bb61e982c3005e301c2078c6317d10b0e1e9802f106e301c5eb89670f562144219884884a732646a7423188fe00e4181402d879e00b2082c61908c500b6017883d079e00b2042cd4b172d00b6016802f010a14440d78231020a018c1ea8b9707a2275c50e81f50a9606e444381e190ca016a082c231010a078401781af005a14441a283d5172e275c08282530585041650e831f020a14e2118c08503c200bc0d7802d0a220d14118870b081a0bb416d82530276233a176c511063e0f545cb8b8313ae0d442004253805a0d14288870b0ac6094c5114231846200bc5fa808503c2112a161cbf5010a15a436788f303c200bc0d7802d099e14441ea8b9713ae2874667802d0a220d1412985b50ab61252129c1d707aa0f444eb848e846300bc5fa802f005a021426785690d9e24940f08803035e08c44248441150d08c62678c1683c300bc01683450a222e5c16e8d4b0ab616d44cb8bd2810b0d140f080850ac62f92042c02f005a0d140f0820f0bce2fd41618a29185e04742ca82ed17ea0eec2088441163a20ec3fc85690d9e23cc36a867304621c8440d8a43010a0d0c1fe868b04a5104641d8bf50d0a20da1d2c44108c907861d285e7068a00b45cb804f1956331c13e82dd19fe001c00781e10ac6288a0f0c02d172e013c655827d05ba))))) (q (q (q (ReplayFast.packedGroup 6 0x6c0a58529059a198469083cf00ce0e0459a81750882186423382c10546348c0284333865e304c02c8007000a000c2ba876717620ed4617877900b216fc35f85c51656089c33a8c8714650cbe2948059000a001c001803100360cbc1f083fd0af20c141998d55057e16fc39b43fd88021de41fe8b2b0a520cbc1f080591442001c002800318ea1a0427588e300620eb45d88431146605e40568ca109ea16bc1308223081b29c432744018a520cbc1f0805914420ff45958a33000e00140018681044e1ddc33a43fd87ba30ba1f0c059000a001c0018031003606742bb855f06660f7439b432f800e0014001805907aa1a04519832f18f61afa1eac19d0db50cbe02c88b5185d0aa623e8a40829702740a580de80b32d440028003000e0aa4007832f17fe1d9c1f5856300b21afa197cb51000a000c00382a9001e2ec456d86c3076e1de41ea832f0ce90f5600380050006027c1ee838d16560afc4b38680865f2d442b586cf11e60cba1dcc3dd0d890cbe003800500060f544a08b2a85532d44003800500061b0c0028007000600c400d88e307c20ff46098adb077214845ff877907d60cbc431838d0cea2df41ee809103ee2cac51a804b055213d42808d4b02e90ff61bb830087c30f741c58b2b173e096410b867480d3109c03443d587ba1b0a026c04d03422e1a1e8c55b09b22daa1c1c383087e19aa1e4c33907190f1e1f58405186107d605885d508ea11cc27f8a1480f301e40fa81bc878b2b8403188ad073710b41b7c11900e90c3e1878503091907d60fa804f00ed0d8e4c183558f6e28c43fc434f848a08fc09b8aa2868b098411f834384da315a196c9051896088a192c75f10bd0c7e4158833096220b2109c21312090c0e20383aa859705e416584fd08e90bfe382826d1aa61bc216ec7f11616217a16ac66311ae199c4c1870514222e3a169ccb5179d0b2665a8286858f1f94136894c8557158451c861a853b018c09e8379174d0a1626e83e0850305e458a425385920b2c43741b3917214b421b81b30306285a118c4030a1108ae148829303ca30da0f8c41b003a107a0f0c8551116213a0d7c01d0e8d069665e882683470d541b0842c833b11ec5c6419b8aa623e20cbc179115226220c6c25904da25045d586e90c8e260c2f68207153a2a02090c9831755047e090811f043d06260038c00830312dc25c85f682eb001c00180050d65057e1d9856882bb27440ef877c826b156c67a411582022d2a085c08d043d030e27f80c281c305e40c440c997e22142061c17f162502f613187fc811b098c3fc402f92da1fe2016c1e31a4d00761e78b97003a023428883d513ae28745b6802f03c200b2017c01d011a02f40178b9d0192315441e402d811a00bc016801d035e030c2888b9707aa275c617836f063e1002069c18d1685032600e8511005e0b74042855b17a616d2061c01d011a0f545cb89d70336327205ec415082630bc046801d172e0f1445840b780720c22046c02f132e023405b802d057e02f205bc08d0192007405b81a50a32145c1e6829d0202057205bc02d011a0af415f82af005e00745ce80c9035e0f545cb838b0896030c05b81810e4e038413080d303461fb2070c02f005a112c5cb82b7057e00745ce8175021603840ce805e821701740cb811481870074016810b04f6238c116813501862a0c1a7410b82ea1c2c06140d38ada1b3c366891f10f635440af875710710236017801d035e0f544b9808d017b00bc05e801c811b0234017801d035e16a2046c02f005a00740d780c901a6042c0c0808d173a112c0f840d3803a034c01641f18e4e2e5c0d780e106de00e418182d3006206760ce8115822a1fb4423885b066a0bec64d87d6822b15b436788f3022a1b1c291823e8347216c628882282170324017802d003a06bc069844b0215034e14e810301a60f32085c0c9003a00b4017808d07aa2e740ae822d018620dc05b8091021620fc2b588f50a3d0576003839b1695038600381f081a70dbc69d408d805e00745ce80c9035e019403083d5081a0574005808d169603a45fb80b703021c9c4b980d301c106060168563185902de0a780b682bb10341e8806100ca0324017801d035e2d0419282ab08ca00bc00e840d017b2e7405e40d38ada1b3c36688f310f632fc0a680d2822b15b436788f30d71042e3f6885b066a0a12064c0c910ca00745ce80c9082610540018535021600b415f802f0179042e016810b003a11e42d4410b803a104c20a80c9000614d42078b9d005e179408a40c98216034406441158e4e0452085c415082630bc668801d005a042c696812589c21e6a08ac76b1002216c41187bf03020532085c0c9081e00bc631801d173a20f42b686cf106e20e45d9883e81c3200442d833516a5032620a8413185e007401680c908f234b448840c9803a00bc5ce8535017b02f43f68801108e0cd456187d6817b15ac38786ce816f08ac070407f8efe28943bd401d879e1044085807f034600b401783d3003a158c11683ab017a0494001401d805e0074157802d057e0f4c0d1807f0192045405b84f50ad61b3c36a891f11e6227414040b782ba0f4c00e810b00fe02dc017801d055e00b415f810b034601fc06482d5022902de01682bd005e0f5402880b70ab61e7a05bc02d057a0afc0d186c10e02000c1e480b71651) (q (ReplayFast.packedGroup 6 0xd322e6c25903ee26d22e1c8b70fd516ae09f82408b532eac12c89de8ae3289c420456584da09642f5454384da1fc229cc5c5107514d607387eb0faa21340fb8a5d02f21d8c21c864f0d3e216444a84710b6e266a0aac5c502a914b627d8d468a471f143f88a2b005709b40154521880a1df21b7c1f7031901d603a836f0345147e03a85098266028a280c7eb16de1f1454487e6823334e43e140758146046403a44f9882e145c3be44eb8a36147400144e7906e20e4254883a89bb1f341f787da8993155c2a9838110121f3454887b4892b209c1c08834891f2f64335448d8ca62274318864f123e10c40bc895102d62f3417388ca88ff20743fa87e100421f2a22ec80d0fbe1fcc01087c888971f4c3e48beb0f95023e047805a887f139c44944378b5e04fc2d64429800607c428c88aa883f1f8456187ca883704fc2d744158ee220aa08cc1190145104e3e984b10fa101362a2804d06b60a8a208c191135d103e2db8154881702b44b4897d110910064d387ce87ff227c5f843fd80ee152a1f1c5bb02a90e7e204839e87c316dc64a85af137e0d861b081f087ab09844ee43cb898226ba1dcc55f0b7e15ea1d4c441099a27ca1cfc40b00050e662e4854e8683144c28a8002850713f41a0852a8227227c4c4409783fe025c48240078506085c65a81a7047e29a413d80610ac2022c08980070e66186c1ff89a307950a0e2b0839f0352085c2ae844700b60224045824107320a0c00143998ac2018c1cc8286873f158411f8245065e04dc53480030733105c1d5433392ee1c120d9cc0f097e06ca197c245047e04dc14342e984fa09ec00142758a1a09d42cc405f887627f202ec4f910a9016e02d805f00ba000a109c45d04250b4e1f78832858307fc3fa428b8b8210142d9428588f2244210dc0a511ed072e55d8197918a2af20c4c419082e000a0c2c6390bb203c40e54175870223ba0aec00308122cba0aac59307c613a20a7cbb5013e32020a5c3ef0e0904ae23d83d5057e0674510804708520c22071c5950b7e153a033c7cd0dda20aa02ccbf30b5e0d842d8400990ca0022018c0650645002600485b70b8a16441e988a31126068410880d10af211a4351400980120f4c01840098b260024050878f13a6022c10b40318b26228c0dd8892800f041c1694005880a0572001c00f16a228cc02c801b0d7e15c4366887b11ae1b5444e8005000e000c01888e302f209b41118a810aaa1c1423983eb07320ea45d8401b801e2d4402c856f0d9e249400380050006006c340800f16a228cc02c80670cea07dc2b7816b040e1b54366863110f605e4569828b0309019e007899680271b3443d81790daa2274238855504420874095843b08ea295437b8631043602b405881c90bae004c300401b80362cac033800f04b2265c33a4067801e2e7c5a8401b9466003c5a880590ae21b5444e801b118e05d460e893f0311006e2dd8c2e80230a142c9400f80221afc13680050006001c00d800f146613ec015c1790b32261c37885550d410046003800500060044336402183f223fa008c0050006001c00d800f01c62ec40f6801d00ce0e0461785bf0abe0164015801102f2052c05680b101661de449a867500422b4c13082690b5e16c427a83eb029e072421e8161032d053e3c684748043038c5d880b302f2001400180070036003c00e80670b7e165402c802b0022008432986550c6222743058185118605ac3a98c8318260b344a8843b03e9052e0bc80050006001c00d800f01c62ec40f6801d00ce0e0461785bf0abe016401580110296182c1cf839d07d60fc40a7865313061af43338c950b5a098427a82950a620504530414f8442088c101820118f9052e0bc86330caa0614110822302aa155410182690d59045e1c083ef0df903960b5899481c70014001800707c1006e0028007000600c400d82c1000e0014001866d022e1de40018005000e0f845d880e50ea60b3423b80e30d7e09b40bc814b12a21a9c24d8ad3116e19d20a5c42f08722a1c0ba4117800a001c00183e1176228cc079c8f90aa6033a072c003000a001c1f08bb101ca1de40798a3281cf170c49f40e58006001400383e11762006c1668a3301ce0f6433a40e381c6330c3a940e38006001400384310cda000c00280070abe1d9c5d882cd003a019c1c0801b11f225443bc869f01ce2bdc3354059865e1de40a5818900060014003805907c22ec407186bf0abe2e942de8743126a304c23b8a330cea05e41668681124e05ac218869f0d4e247c31a845705d22f32071cc2f00b2038c1978779044e19d40fb8a3304da000c002800702f208744c18bab0771038e1978779000e0014001801b11c603940718333022e1b141ee814e865f052c0c48003000a001c02c83e1176200c400d83b50583304c1548c2e8297000c002800700b20f845d8832f1826052c16083b5185e1de42e2833316550f862b087668667001c00280030036238c071809f01220d3433a42c182960cbc6098059000e0014001857d0abe158435f8bb1059a13ec13688891331052e1978c1300b2052c2af85610d7e2ec427d83b5185e1de411383dd0cea28cc6428b2a8297001c0028003185e0ee41998059065e304c0018005000e1d9c5d883b50ef2089c33a8059065e304c0018005000e1d9c5d883b50ef2096461781f711c6) (ReplayFast.packedGroup 6 0x155c1c38389030e0c9431980ff0a7a0b1436b8cd6830f104c0bc810912a62a0425886530eca1e643188017802e061a33ac583082605e422886b90de60c7c0a586c317b20424391818f1086131c3248633064a1e4c136850d0a1634641fa80a90d6d192607f80bd012d063e20985830de60c7c0a586c30ac22f6449c872309621d843ca8953064a18cc07f8c9918d6092c0ff853d130619d40c746338b7a1d0427c863288a3114445b86be88a300cc5ec86fd055e1144593838d0c92104c0488631117a0b9c2e146fd84b200cc5ec88db02d6104a0a5c58302960c7c379c3cf19ad052e2c182cd17b21c8c1c08cd70b92104c4a880f30d3e227435c86f302960c94335855f03ee24d435f46e187020ecc4ad46c78b92335a2a7c103011d0f562e0892b073e16b20b0c3cf063d042626284b7108500ce2b3841302f2160c19a87950e4a1d84421872307aa24943638227182a104c35f8d49164e08244a98a5d02c202441928033003a16f418f8381141220740c0854f071a042419c82f707d21b5e20283a687ab160c19a86c70d3e193c5ec8723044e317435f84f5175a2b4c2de83d48d8f160c19a85830dae157c36346d78e46160c2be85bd0d8f254c19243b18762210c2638d18876312e425883b08d8b12c426387990be91b0e40f84b110391b0640784b110191afe68687e68d731eec25887b88d670e7c2d9468d89c61e6a1a4c9070a160d22340c50b119919361fa82710b35065e1da81968833268c02d4197832e052a206c8950aaa2622083c477118103fe3fc840d0ffe1f1c07f8179020e04ac3f988b70f5e00d407989750fea18ac2b088bb183a0bcc3fe40ff8f8e10343ff87dd01fe2014207c4fb0d1903fe07f85bf0ff103fe2af87c7169a10343ff8179020e1aa43f980ff0fea0b3420787fd087213dc3c48bc304c20f74187440f8ffe07b43ee88c7100631a4326826109b21fe207fc6b3020e1aa42af840d081e0c64598873305b622041d68681083202e428e80fe881f1ffc08387fd09ee2f0c20787f88d67157c4e5440d820e11dc3a1840d0fba1acc2e487f88d67041c23b87c714061aa43fa87f3116e03cc3d7440d81ce200c3e3817908191aa60ce8a20881b0d0c09043918886016a083c6a90f5e0e443fc87c7065a1fd40838ba501e61fca196c5bf0abe101447b8b0f174d041e3e3817907221fe435483dd10060ee42df87ff09022cfc08382f909b20984206832c8d530e443fc87fb0f8e350c3ee85cd07ba200a33dc2ab07190e4635487f90b921acc0738803100a1f1c0bc83910cf611f435c858106861bc454f89830fba089c196467b8ff61acc3fa880508621fcc16689510d4a182c583867a87231fec3e386b30fea0e4437886b98ff21acc3fa880506862aec33d439182f225fc4938391072605e440283430d6d1ace3fd88050f8e05e42b083430d66249c1628ba7075a0fac05286b798821c12359c6a7113a126c37986ad8446284438246a98ffe201427d8d10820f1ff427b87fb0952041c3e346a18aaa11b4110468d83ee09b4697468b8b8a0042342c40511011a0620b841916ed19ee1e787f68beb329c0e785f4897f12fc12a816d14e518965908625140119d616283eb074d07d62db89dc82f732940bd41b3816607d2021c04303650bb624382ec8be316545db43e18aaa17c2141c43105050c3e07383e0820f10c4650409b88720c3a02dc09b00b503e607c805a81fb03f402d40998132016a081c10300b5022e045805a80f701ec02d400b8016041a26ac4d5107e0f7c30c4117876a045a336c0e30f79198e69487cc8633286430c831907be210218cc4d51432129c266831904da14e669886630a721faa331cd330a46198643986df11ae245a32ac26d10bd18ce2af818919d6003a300c8730fc90e761ce8943015a1ec22f7c5d3104117963fc87b71982206a2e9c8250fea29ec3e5415d8abe16fc26c827d04f6057226cc5bf0abe32542d7851d073d135e1b68308892734544c288f0867709cc5e043198142186207dc61901f6136418c8493079a186407d8cb513b20cec001431988822b6418c433b8882007455c84d716d232aa071c8b70fd6038c417801d172a0cec42b8539824205e43ea433b8bca038e45b87eb03ee0cec41d80e30a72216219dc5d310b20cec29a8c730901175616683810872297466545d3916e16543f581f70a7314e441083ef0ba914e613687eb03ee158447488f3128211a642b83dd10750cee19d88570a6a11a41c6809d0a7216042be84810ab613a423344698676215c45b87eb0a6a174c327892508d1174e3ea817903ee2b4c5408b95006616dc3448d2088d30cec42b88b70fd61f540fb86f9071a0244105816b108a1a24274857908d10cee45b87eb0ba60e3215cca4905720cec24e45eb83ee10c407245c382f22f3229ac7d50bd6211429a85cd0b8517ae2f5847b077220ea2f5c7d502f214d45ca85c30243048456945e788622aec57186f10402080c4c1897f0446339449345358b86215c29c85348bab1f5442c8b950e0a261444a45358a6a20843ea85610afa288442281f702f210c40b58b7f055e26541c6869f01aa2364493453590ae170c10285d50faa0f4c417838116e6213429a87630abe21622eac1f70baa211421885b710b22e5457185e587a620ba2eac19d08f6355441d45d38122))) (q (ReplayFast.packedGroup 6 0x15f4098806709ea025c0f2815d1a8a09f45ec836d03460d7c1cd80dd126a038c18082af14da2f8a0f2c5bf0abe2454033813103be001427a809701fe09fc099842d06ca044c0b6893501c631a425d84ee82271f642188112826316fc64a4113822631aa010c2f5004207e4098400580ce16fc2af84050afa07cc002806306da08c413881a2800b101430d83b90b7e019c0f281f5000a000a138c0d7073507d64df813b09b107ce2df8067077212040f2c4050a32145c29d8003085a04cc4e840678b7e157c19c8066830f0f7441240678b7e157c1478067030e350c04b83b9003a03fc0ff84310902039c1318cb9002e1f343d687cb07022b9200bc24b04c610c40ff8179112a293c32786530992247c32d86311032201c3c587550f66071c11a8387071200d40768016830f019c2df855f0772350c14780ff012e24540c3816d03e613640fa87d910ae098c0f241f380ce025c2af85bf051e350c1dc8915030e05b40f983dd10ad07ce2af85bf051e03fc0ff83b90afa24546a1818702da1a5c1cf81d917e60984023801d03e609c40bc88950ca6227449382c508460c0439582a3094a0a2e10b844900b509c62df8b730fb107ce3cb81e581fe07fc44a8653113a30741ee8850830f157c2df828f05f105b600e80ff04c6160c2f780d502a620bc3ea83810862293a0a9c4bb1601035612586e50dd2260c2f68d13052207b419287ac80cf025c21881530b7e157c14780ff00ce1f7c3e2853d058a0b3434287e080ff16cc5f9851e80cf025c0a985bf0abe15f41dc82ed051e0074240822900fe019c202828b11ca239c13080a5091e193c10f407f803a157c2df828f01fe05b42be838100fe1014472888112c603541bc838c82db20243e6848d18d501fe4038a53091a1f2a033c4310902039c65c80ff08fe181c2fe866b0c0a117432e86990c6222743278643059a23bc2f481c700fe329403388bf030e05940b68263153628fc07689af0bb60ac41a3829e82a70f741dc847d0b7e157c2be82ed051e03fc04b801d02a616b4202822901c6079413887cd0f9607cc2188381065909c62af85bf051e03fc56184d90b7e157c2d6839f03b2101414780ff003a129c25d849f106620942178381149d07963f787c5097609c20a9c3b908fa16fc2af82ed051e03fc04b81e5075e054c09843af8faa1f4c3e58405075616cc052826111020b141d7415382a60ce620285ac83cb0ee423e80ff012e0074010cc0717b20084098c1e50fdd0086010838102621f32010c021065b181434986df08aa21d4484402180421f5217ac81f104a12c420f42ed8abe16fc5a6828f8b5e16b413d839e83cb2b442804153904a208437d881e826320cc41786fb1059025e2af809702620bd41ea851709e504c664c80ff0262025c0738849182a1f9c6a4801d10561c943b087950b7e157c4e580c50fa23354327898311e6249432d805f0cce2c9c47e8a01147e054c4d780ed01de03c42ec85dd0b1a188431d84b7028e06540f2828e812f025c1ee8848812f04c460a83391932211419c80ff02621f9c2c5801d1056352439287610f2a269c1768487065a025c21d843d0762191c4c18209040e255403e837c876319743728a3f079621ca04bc58b012e19ac303860502fe05f4332865d0dca190c4a4823310e60824087819509822d82196c01d065a20aa176c8450b161c943b08795108600cc5ec84f705da18945a98311061a104219cc131003a20ac6a4815d17b2306c3728607065b0e04196881c82631f441ee88490262211419c815d108600cc67b433987ba212409888450fa229ec07f41318b7e157c3e88d430f72245440680f302622072192c1ff112d0c7e623882085eb16fc3a0839f192909c658d87ea82c326cc56641318e862e942e4863311ee10144b18ba705b602fc19b8131051614ec21640338b06058419a82710d7200cc17a86bf0b9a104a17ac58302c20cd413888b70d7109c62c18161066a1c8c36381098b06058419a872302121b04062847d1406335c23e837700720f120c7c5c10ac6101447b8b0f074d05862b586cf11e6159c4a089970d7d0516654856a825b100c5b341098b06051419a856b0b06335c09683250d9a042446b82710b360fd40b041098b0604b419286cd11ae05345ec86d5113a1a0436788f302122b041d8412d825a160c0a2833517b2063c361815f82be0b3436a86cd113a1bdc10c8650831f335c20285630e4617044408b0f0755052e19c8ae8825b04b40a5418788e60744237414d8a1a2c0a0a5c583028a0cd45ec89390d86057c1d983810d9e1b54366831f11e619cc44e88d7003a0bd4652836b064a2eb434083f9098e2b042fa412d8aae160c0a2833517b224e42b586cf0daa1b345cf889d11ae21ec12e8ca502960c7c00e832512960d2409686c51085052e2c18145066a2e7c0a5825912761afa0a5cbd90b06051419a856b0daa227436788f3029a1b3443d88d712721c8c35c814b064a335c2e08b8a82970e241c3855712962a041a48a930f320dfa0a2c5830de60c7c0a586c30ac21c8c20981450aae061c12e818f064a18cc07f8c6b04c603b4517418f84da342c2c4414582961b0c2c18451082605e435c8bd90e4619d40c7825d028a1924319832504da1ade5758588830f114435c8413006a160c379831f02961b0c2b08bd90e46) (q (ReplayFast.packedGroup 6 0x19f40ff83a301fe0b1418282af054615140198b3b1a01037600280db0af6158435481a5159a2a7c06ac1c50fa102860b08530807f036c05080e30b022ed425380050ace15ec2b08d250d520f7401d8b55034a21cc0fb856504da29e40e286e507ee009401f83950f2a2ea2050c03900420db41b980db0af631bc2ad856101a20c1417082a708ca129c00280a100a206ec1a283dd09da0694369834f01fe27d424980d51601008614080db01c62ed4010800507ba00ec06e831916aa2f7c0e2826d17f61f4206ec27f09d900862c080db000a03742168d4d060e15ec147856106ae0d7c1e28bb501c60f74010803a81bb160414f8039008e03741ee80db000a038c2c0803b05520d640d1857b0043156c692849d00410aa601d83eb0b0215ec2ad8d250e0a1bbc4798c6d004228f44ec8002853f22b4147c57b0ac22b8206dc28f08fa17242c08377053e0e3406d8558853f172448a855b08fa280c147858106ee001415b82bd053e0aa406e83cf16fa10b4158806500c21082158c1bd03460c8c2a885270a6e06e4251429f91f601941af81bc851f0ddc2e4847d050300e450183c484ff08f413f812b007509fe11e824d00e604ac13f826d0fd20cfc3e9427f81c60934039827f04da18f4646427f825601fc126c853049a1b9442c87db12fe3072126c27110be21641268853109612a42c2427187ba2102126c84102aa309a11ec5cf0d5108c64f5881a8397206c41487e503961eda0fac787104d052e0a5838c83e716dc2bd41e5845215fa0eec91b12e9072e1c081f715c9061605683b5039501ce0c28073179106160ee818483bf05d422d838c830b061442c4073800a01ca0edc85709ee21420e6c3b31531066632685ff056a287a0c3c3cf10750616002883a82eb11141c8411382261fba0b6c5630efa16bc13d818882bb0ffc635411387ba1f9206fc39f19d6000a06cc0e700fd02fe44f889480ff1654291400b801601fc05f842507b60f7c30d8ba7049a18241c640d790be212c42c87770fb502fe2b0857d00fe002c114407f80fe120450140bd8ac22e9c1d6840701472e0405f801f071901fe2e2800b000a01fc00380050b8a301c4f28c27012f191468e407f8ac203fc1a189f5092607fc3c088e8801715840058935044e2714431809f085610941ed8a4505ee2e9a03ac56105e5008613681dd10f22f8437884ab130625fc20687d28017002c240800b0ac200146aa80211916217a010c005001615846aa80e3004201d40e28bde80eb158442587e7109235241368d0b10e500865aa803b097630cc20787d08017038c00585c50ac2001401082f3184d008600285230ac200ec136866105e6008201dc6551a6100864c08c2716e212ac20787d28017158401d857d00ea248c1d58303075a2bfc201837905b6000c00580d90719002e00280df0236002c1ee8b7d0042066423384a70a72098411e4021804203fa03ac5610afa035c03a83eb014610b41a88ba680eb0014291800501c602940aa80c503ee01a442f87750f52205c3ed828104b234cc0f6864f0ca6260c1358269124a227433382dd05960a5c2ff810f0c3d01a638286f113062e3a010c9f50252148a002c55f0b7e001408383b90afa11ec03a802111ca035c03f4021800a16fc03a855f020e038c49a83b908f6025c05e8021169a007421c83dd170a01a43ef81310f8901a621c84f716ea1f240ba87cc804300140aa80bd012e157c083807501c616fc49a83b908f600843ef87c502621fba010c005017a025c03a855f020e038c1dc847b003a00843e487cd059a0e046474021817a10e42af8005020e16fc010828f09ea055404b807501c60ee423d803b003a07b45ba8815187220cc16686a50d4e25fc0fb817907021e24305863509361aec1308975044216c40528409078e0b7c175852f094e0f6c2138069064e037c53789ed013102f604b80050b7e01d4010855f020e038c49a83b908f60074416880f0fa61fa41668179017a0a3c0aa84f510a211d407bc2ef0d3d02f60bc81f7101e0b3439487990eca03fc05e824918d614f43278653087610f4492865b113a23f43b7823301ee0b2c0c280ef0399025e0108097103d008600285bf0abe0ee423d810702ba136418c844100b22ff40104097800a16fc03a855f126a1f843e5810701c62dd40aa882480ff10144408d3d014501d600283b908f616fc2af810700ea057426c831908822fcc5fe839f0a3d01d600283b908f616fc2af8107012e1014089807f137e01d2089c5bf1715025e00283b908f6157c083801d012e1f543e587c90f9a1f4c3d68369059a0e044e086a4812f00142af8107012e207c410831b03da061c6308cdd0d75025e00283b908f6157c0838113012e204467d83dd1029025e04b8113000a0ee423d85bf0abe041c00e816d01fe0a3c0aa84c909ea34141b581310d4a182c18f416d859a025c29e413194d60da2089c005077211ec033880e812f00141dc847b0872203c3e9881f00cf03cc3dd4021873e000c0318508800b019c2df83b9004232540ef80050a2e14ec69b8002800b0ee4002848080430ee40028067073e14642404005800a019c04b801d02620e7c28e851903b603fc01081db01fe019c098839f0a32001427a80971a8605b41ee811283b7019c09881db073d00861ee802082630f742df855f122a) (ReplayFast.packedGroup 6 0xb2e01183e0839301ac0e442bd804610d2158c0230bbd0aa601185d8854f008c2ee429f8046175a147c02300d621b2146c02300d6180a145c06b004617fa140c02300d6178a13fc02300d617e2029c02300d6014a0ddc06b0bc1061e03585f6826b01ac2ed40e980d62512042c02306f9016e035837e808b0f3c2b0881b008a22dc3db80ad0abe008402d819d01d20f4c516883f04da20dc3e78bef0f26088c27a864f010a32b2022c05b033a157c01083d3006e011464581c5030d01165cb80e90abe011407f81a10ab60d3c6a540e980b606742af86a280b7156c02d827f07a62e5c09a84a709c606ec41f80e90422085c2bb838b08c903a6039855f00421f94074824501fe26e443b40e98abe1f9401080e905020cec07f42818abe1f94010823f04c22fe436f8872826b04d402d427f808e016e2b0855f0ab60a04145828d0a260b7c5cb84d304fe15142d380ff008a085c1c586dd00b509fe140828b051a0d0424c8cb705160a3424c8a4906420a0428a855f01fe0e34022855b04fd0a361458281172e156c26986d3093e2d6c0dc854d0ae6152a042c55b01090a2e2af80210516202c41c82cd04da257a145c3d30ac2157c40f881d104a2efc5d9869f02ad0a061e9855f145909fe5ed805a849b156c0d4cd4b16f9063623b88b281fb1f843e5836f104901de3ef881506de1f2201bc7e71a921f440c68848805315345dc8076804f19b441783b507020fbc20540259002293c3eb4023806e1d540d4856101fa009c0148025085e10e421887650ec20c64011847509ea09343ba84fb07521da2126c5af0efa2ff40c44025994a008e353849b0c6a00dc3aa81a9004e008c01287490442088c0ff80ff12ea09b43b486330ee903f607e81a98eda009c012856b0daa1b3444e81a881fb1d240138023004a03f43ba85bd0ed225d431588bb035321ec5c88ca481fb1d24013802300521d742e4876909f611d4353863512e900de07e8759070200dc0138023004a00a40d4876d049a0e8c33f8673113a249c23984750ec210bc21c84f50eca0c6423082af04fe1dd427d87690eba17242a3836506ee0bc43a8427f800a1d720d4c1a907661d4446a8037004e00a449384730ec210bc48841a981fa06a201bc0370eb203f61e7875c806f03f43b68029004e00dc3b089270d4a182c0128381074609363ae83ef000a008201bc75d01fa1db423b8769004e00940148005006e13ec23a86a50c160f3c3ac838107de0e8a07ec027005203f41bd876081fb09341d9875108f203f2126c567035e06a63ac8381035103f63b48567035e1d641c08485057e06a41db875d0e8a0f7c07e823788ce07d62228443014106a62b7897114bd03f601486190eca23544d240f58352068407e80f5062e0142030c061065d068e302893082c320bc073883081c30b4c412406b80d61dea06fc4f711d901be2e083d51256145c06f406d81f20142035c06f00d6038403687a10c622bba036c06d0f4a0f743c840718b6e2dca036c06d0f3a01bc03881a30d7614c427d816080db07d40368cb1049609843c1826d0f52157c31980050b7a16c42d789d906c107d633381a38c5e01bc03580e0823b217c612811c833716242c2825d098a17ea0cac76d0e6221ba0c8c44118a505de2ad85b082d300840b1c005105105863d480050f21056e0c8815a827b040c12240f780422172023c441008d028604c838c801b003422480a081d705dc286826f1321035e0d2841507de071441940a389e2207a03dc47b140501d60bc89fa808f2fb467a403f8ac22e9c1d6813d0145008642087db0042205c01b885901ce217c01f88b70f86011c2b08107109610c41ed80bd058a1d2c29e869f01fe001c034c03314e100fe3f8803710b20e6423b884b08621f6c0b58021102e039c42f82590bd6236c316869f0b860b9c3a540378042205c01b884b00d2209c1668529049a0c6401f885f08821f6c3d487390eea05e402387c3116e1fc40fb83cf092a2cf421d843d13ea34cc130826b04d203dc165847510da13d42ec849d138e234c03d4047904e0ed40cd804680d300dc425852900ea0932023c827015a0b340bc899d051a1a0c2aa849b03e900fe2e288c6806f14a412680370d16217a01bc44d004214a41e7800b092a30cc01088b71399008601085c910b201a442585c510be12ec4d88069004217242e280d70fe21dd439c87a90fb60b8c425885f10b209342438037097610c422982af042215d42bc8227008e135c182800715fa157201bc1ed097610c407f824b160224f40b486e50dce1b7c27e86170d7a196456589f108a614cc0b18329006e19dc33c86370bfe176c0ca826501d608da010c02108fa00fc3f888dd049a0376399828b0ab900fe102803e80d311ec01085c900d20932050c49f09460d6c191403f81b6001412687f1007e01a623d82bf0632122a01fc005049a1a2c06b4021807e164c1e7857b0ac2156c01f802106da160406d800500d209344fa8d25008e28f42928adf093a0a8c182406981b600142bd856100d219b45ca87d5105e20840568abb02f23102034c4fb00420d9403487cd04da07b448e40698af61584010836500d21f6441281ed014101a606d857b0ac2156c01f802106da0dcc2c080dd00fe089c02380db000a04ac1ef81a51a3e01441f78acd070202b437880690c2e)))) (q (q (ReplayFast.packedGroup 6 0x159c38f87e50e4e218441f81bd106e0afc0fa8284837b192c0cfc16b0d2904962b3871f0fca1f3c3938861012202740928098801b0f9444983d3033e0032092c1bd02c6049441b41bd885e111441b816b037906961c0866a8147159c3938861014624ec3f240a383ee028c40e87cb02d6220c0ee882507a606940de889307ce10bc14484db009a09243fa41dd81461f2c40e816b04b2220a0decbbd0ad506960fb80a3103a0e3404887cb02c705ac325820a81470afc37c81f5122211e4410856b0d9e23cc23384e90c32028c412416196661aca04fc163034a03fc3e680f31056159c0de81611066027c18987e2813f20a40de882f01b617240d280ff0f9a03cc4158001126a10c404f853d058a0f6c05e41a5834a1f8c0f881e51065071625d81ed156106960e2822703ba001c0d2809f9032008441487cd01e620ac06d809f101106960d28020838b03cc414882b03e220cc01080010afa17240e2882e83bb20b40ee802083e30f7441441e581e620ac2e687cc83bb1f340798b4f105505a65bd859881e703cc0b441d3888221aa090c26d024103ce07988290b9206960d7882e81e706943da81d3105e1f340ee8819105203cc06d880883bb074c41784771405074e0b181bd804206be13684fb0b321bc44c1897f081a1f320d2c7cd02c600841368179034a20cc09088b70fc506963e6856702c2039c0d2840f01fe002403f41a583fe09cc331419d90fe1f320cdc98318c9065e14e82aa80c311ec03040798b7a22ac03c835303790636000855c830b000445340bf817e30720aacc3f03c9053e02c8001000a0c3c2db80e7022a2cb421b4119882e08b208bc0650a2e0ff201ac83b101625b43db87cf006a077208ac00103e2000c61a8c94820f00040834105800204062bd80fb8b9220fa030c2bf071a05d4488405d80e60172022c3d3020216ac08080fb008a01844bd83cc81f703ec0308ce7172e068453340fb879e03ec41e883f00c7243c019858480c300740318b9703420182031c06313b2045202ec05d109d03ee08280fb172504160228101020a0bcc4f48240820b0404120804500c604fc5628a85022903ee09f8117020a040409d845f13d20aec07d8247011d045e09f838b020b06bc0318465074a110c08a40859356068409e4077897212dc07440178aaa1b3443d80130596074c1464001810a000400b883e8003041400b80450abe00844148381000201dc3f24001916e005c042883f0002005c3db4001820a005c2af8045004220a400080ad032e202a000c1050abe011400b88290ac22564010819d015a0e04390883704da1c145ab84310962131426386f10dde2b8c33e88f30cbe080410183a30b120efc16882cf04ba0002082c0170ac2206a075c5eb0c9d035e153828c810b02140ff80ff001207dc2af80d9004102162af8561008a005c4ac80210e0a1bc44c18085001222dc1aa881a810b039c2b080171036157c010826d0abe1584022801712b2008438286f10462181c37a85ed1306191c41d87210fca0b1c06b8785081e02c43068aa5010a267c10582570129035e33e8983087a10ec14f80b1044a0e8a068c7e107021f8a03bcbab13062632024c29f01d100ae27d817913322e6c5bc86f1130625fc2064017802e00ac2ad83df0319005e01585c90092053c022855f0042158406d80170f961f343e487ad04da061200bc02b01b61724024814f0ac2005c40e87b901e6203200bc1790056036c2e48049029e157c0228021002e027c404871500ed005e01580db0b9201240a780e7008a157c0108561104a1e4c5ea84f5049a005c07f409f886205e426482cd12a21a7c352891f0c1624bc4ce87b500ef09b407582ec8093157c022802b01ce00842b080db006e03f403b80490fc61c342a187c501d605e41764049859a10c4022855f00420f643e684dd07020cca015c0450abe00842b0802b07ba069406b87050dde23cc08280d10092157c1ee80210ac2011401580d70e0a1bbc47986f1130606942ad838d16fa041404f8119146203fc6458b570066068451e832e820b09b45aa81f71282212441980ab88622b8a024c55f07ba00842b080450056035c253802116ae322a015c1550abe00842b0804910421f2c27d802a8093157c0108105042201fc01d804901c613ec49b86f1130625fc4e48b1f02fe05e43848ba305c101260ce855f008a00842b080cd009202aa082c19d0abe011401085610ab615d42bb811707be2ed408280cd00e6066c024c1790091045e2bb85750abe0114010807f18de00ec071826d09f607dc331898717462b8a066c7cb0f9a1f543d681170f91012626483ef1736202441787b5133a13ec02440ab833a157c0108561033613ec39688210cda20443378bdd015a00d41da80ab042a1854066419b82f2165c37889830cfa25fc23889c908ea154c2aa819b0e32201c3d9898715261a8413b80a704a5066e0bc839d0726088206bc1a507de035c4174199815a088a035c06b0335065603581948047008c035819885db01ac2f3404380d6010a129c02300d6094a009c02300d6004a0d9c06b004606ca115c02300d608aa175c02300d61a3a0c0c06b030105ee035817a85cf01ac50342e1804601ac67142df80d6008c1fd42dd804601ac4d742b5804601ac15a42d380462822055c06b004602aa091c0230245) (q (ReplayFast.packedGroup 6 0x12ac4d44199905e027c41883e3105612a446887cc832f027c41884f5161903d61c2866a80db069c0d080f500060c540d6806c830702a4145417584d60a3a098c09f106215ac098815d84b2265c3f141318d9e23cc25d8586823f027c4cb40b583da1f3203ec263027a1b642f6807d0c3a1f3203ec82f049207e4117813104c604f436786cd0db2047c075892510f617b44a3820912da25745528291155a060c03e80c7016904f604f856b106104c604f88310ad61b642f68948823f1fdc36782ef106607e412489250412251c36c85ed0d9a21ec38e88290b8e0044416838312da25744a48a3102a202c40878cc90562188a05ac0b503de18fc30940fb8882007404f88310e3a165407d801309ea15741e88b7c820b04a43e2410180021b6c114855d02ea292a07ec56309f224ac001818919d503ee3e6801d0fb503ce0bf8269043903ae36c85ed0d9a21ec135811f052502de0bc856b10fa088a055c479057e0ddc05b4061800610741d58a69196900de002802101d608141e7809f00c20014010858303ee09b401b80ab01f903ae00081f704da0bbc4744061879e00140108259040a00042c180f3128226b447983ef00c203f2070c64d14a20a2a067c1a3103902f603e821e817700042e489ca80f703fc094802080c307dc13688e880b316f40008059083610a202ac83b107201cc0cf403b87ba001a015c0e1028d001e00380bb019d001e015881501d601ec03080cf107e0f6c05e82c50caa0414424843110be1f640bc8055007607fc401800712a23094353859d09360fac507822280ab05e403d881501d600ac424843100c2217c41f8a8107b6194c05e889d00a903ae0158849086201ec3e0882511f21f62070c27f0c45033e030885f0056322a03dc07b116e00ee3ec817900c2217c01588490fde00ec58f847d091a2052056c1f7015901ee000857f044e15ec03d80fb10ad02b6075889480f70184294803a8057018432a802b019e2142015c04700f620fc083885700c21954056882510be00ac3ec40cf80f602b4610806112be217a056c001015a11dc08040ad907e018400080ad0076077c2ae40ad940610945d382c50c360294030865500c2217c18585a50b3e166203dc06108f602b403d80cf0b9e0afc488838d084a110c22280890c35033e23d8104815b018400080ad16ca00ec05dc0db107d02b641287c1015a018442f883f02560f3c3f780e105fd021619184a080c3001441f404f809e052c22384490131013e02782b9032e13aa027c005003a1c5c027833105fa12743d1851b0312000c05d861a80af216c4278855087213dc02b4019810a206c030880b013e04c44ac85bd1076006437287cf14b20fb41f883810e42199c2c28589098609740dd80e90c460a2c0f380cf028d0186042813112b216f441d80190dca01845dd883680c30064372894100c21f9200cc13d003211040c64019903602144ac83eb00021f3c09885bd107620dc25d85850dce1af44b784f50b6a09840f686e90bda0574088801882c718e4147415d8f9e04c404289590b7a20ec41b84bb0b0a1b9c35e86eb0c2e0ca459d4019810a25641f580010f9e04c42de883b106e12ec2c286e70d7a25bc27a85b504c21ddc3f286170032260c0e28085013e0fb41f8825b01d20a2c45b81d103321eda09ec131010a25642de883b10721f3c0f68131010a25642de807309e22d643734085810a03fc63c87ce810b0074010826d000204c42c185cf010a20e40228a0b0dde2ecc41b88a7027a22dc2ae80c1088605d42a7413d8fca2a7c3e74085808a2e5c1a08b6d010904c600083eb0262057441c88e712b2058c09e80fe82c7057441c813107d6239c010822f02c613d462787810ddd058e3e781310496058c3658c6b03c6193c2a484a71741057600083eb026206944ac811501fe1f3c2d684f502f2057208ac001022906963e7801d004209b460141a3849607143e5413182622a5c07f416380020fac0b1813108ee068c08ac5b10b5a09f428b8114834700044ac86a3027b01145cb89a3068206845b6813c8263206c00085831076068c516823d10161f3c09882f31071068e41d800107d616c42d6827d09ea045428d8839033f12ac0b5c83b0f9e1a74614416387d6058c107895882c703fc125816307d610e441c88e7080220ea0b1ca97103611f4405853f0f9d04963f282ef0147193c68b409d85b2270a006c56710c21c9c0068837057e028c1c6809d09d208da051c56710c2003441b8727107e0afc4d481f50da10036006883b0146259c41f40a3814615ac367812507a620a421881a4801b159c38f87e50f9e1c8443082e30e4e003414c82b7033e013441b838d012205ac2b581630d9e15540fd81fd123e29fc22b829f065609e20cfc00d10c20adc37c87cf0e3e1f9427089d709ca20dc41c8691107d00363e785670e3e1f943938861001a10fc41f8125034613844eb8837033e20e20d1c09d149606f441b41258e3e07dc3f2400d8e3e1f940fb800c809b0afc0fa879a801b1f3c38f87e501462184092800d1072013441f819f149620da0cfcaf90d3623840cf404d87a620a41c0838d055e0afc41b816b0866068a006c7cf0ace1c7c3f280a30e4e21840ee889307a60034414838101420abc15f883702d6013421781a2809b20a402687f913de258442041dd8f9e) (ReplayFast.packedGroup 6 0x840ff827311d223cc022404f8042002407f81ff04e6000447488f301ce001c022c009120203fa007c00f000a1f3a01fc009000216dc0a7401f80e2001a007c009001e00fc00f882100e2174a00fc1d3007e000424081f30afe013c00f82290e66106201fc0050012000447385bd0a22016459880fb0b5e06240ec81d7063a1cf437c89d6801f003c00380e700e605e400480ff007e2ad41ff884c807f001400480ff03fe00d641c808d017d003e0028009001e00a63db88b70249003e0028179001203fc0628c6b049600d43278cc311e600cc2c64009807e00a440d80090052003c022844d00a21a8c5d2880a80a3002407380070052003c02282cd00a21a7c5f7892680a3113403440298012039c0038045089a00fc0078001000a00dc2e480db004217c41368bd5059a257c3f487d3126a019a004c00f00e60114218844d007e01540288c0707a6002400d86870a820e040fb88eb00521f5202ac005007634d40104051801e01cc0b540458ace011407b8005106e01442b3804501ee16f423b8741007e001408a8ba500f201f41b040518ace011407b800500aa01440034055800a00fc007800100120c3c2db82610d1220ec4218d49017e1f42022c03f001e011401d826d000e039c50686f112fe01cc0ab800f008a001c1e9801b007609b40738a0d0dde0e0402a81f700bb297441c405580120362022c26d008a1bbc479805500ba2504007803316e2041c3f2405d80aa003c01988b7020209b402286f100aa003c019897f007e0184039805d0259018613680450de225fc02a800f0066041c433405584da01545f0405d92fe260c136803f001e04ac206844a80ab1654007856700ba2eb40838570808b165401f800f10f216643828bad020e006201fc00f008a18cc0108055192600fc0738007006605e41368a710c9e1bbc3564055808a039c003800f007e00cc319802104da2f82022c045007e003c0398055000e002408f4055808a01460078054808b003c01f8005007600840198096807f00fc221818c807f0004453803f0112085c01f8089071a02e40008154807f00fc000861b075a023c1ae809902020b6a01fc18501163164525867a805312a43e9401f87920e3400f82a1007d003e014800f0002049a014c00f048200a4000800f138e1ccc0d080f901160f24028402980520cf419884a08053003c121800f13aa0142007c001005208ec09b8733008a040c07c8131001e01c426d83e516d20212007c029047601140008733026e04c407c8103001e2da400283e9062a0cf4250400f805208ec0008733008a040c04580f9026e04c403082f3001e085c05d8a2c80c3275c250806101830cc4191406196d20d6445540458002268a014c65700021ccc014400f84fa09ec00740298002157417980dd008a0984030827d04f6000c03880290b7a168c002842f0182022404c861b039503060038005085e023c05281331076030405082af027504ce08c814a80530184038800704fa09ec00181330002157421782f301ba09840b685ad06a609140d084910272023c05283c9018202841578ae9005214d409dca6d0be61f9a09cc0010132272a030c0611966224a030cb690002157421782f301ba011413080bb0272072c19b806082730264047813b059102ee003803716aa02ec06d8a65014104ce000855d092e091206ec00101b904c62758aa2808b011400e82c8825b20e440d84391891047e41d88370fca20e453b87ce821303fc400404986220c3402440fb899a110424f879b093a2d6c0ea40f588922c5a05ec1c903fa03d205ac0810179027e11f81a11125006e00d882880fb04e4448403186ce13f4295401b813e20c400d8809006220d408f87e307ba20cc03e87f7016a20bc2e080fd10320ecc54a40b587ba20cc08f87e3013e20c42b586cf11e63234416813110561104018883510d6206404f8831003620241d9811f0fc60f7441982590ad607dc07586cd10f61b5444e86bd00621c740cc80f305d60d9c27e80b50a6100c604f8831006215ac35786cc806320bc0188459106500c604f815d013e2e7c418401b81f620bc1ee8833003620d4136813d0d9e1b3447988d71296166441684f507b62df448084d30fee06846a5832f0942111c018401b827e0f74419809f06ee20c42e08b7d085a04b428c85170a22006c099814902ee1ed43468109135104b609f85c1085a05042d9826102661adc1cd825912761f8a07dc09f106215ac366887b035e20d40b980fb0fee31ac3e640fb813e20c42b586cd10f613d427b882d025a206409f8197151620cc09880fb1055065e1ee8b7d10660f44098882a825b04fc2b188f7025a16d4052813b12ba238c13d87f682e720d404f88310ad61b5444e813f0e3a1f340bc801308ea0b144408818827f067404f883102e60e7c09f819708b220cc0cf802d0ad5067e1cf87f7072e2df2016c6d90bda1b3443d86cf0cb6098c01641998dee263c1668a5b074213f40d94173905e0f7441981311056066441a8197027a2d7c3fb86cf11e604fc2128b7d09e216bc1e8882c805b07fc125896d0ee608cc0b9802c833b20d40ccc26d07d6066209fc13f04c2027c418819f04f61fdc0ff819c833f0fac41a82610333027c4998830827f04fc1cf8286832f13d404f8831032e20d41cf85190a3a20bc41681991066))) (q (q (ReplayFast.packedGroup 6 0x5a2039c2d312ae0a9a02ac0b301620152028c0070056007c028807d07ba009c0398025003a011403f80f7010a0424177864f18d600da042c5c1000a07dc07e80210baa00da03fc1f70972113401a826d02420d342d48bab02a2260c3348895021e05c4314818080fb018c03dc02700f30f7400f405180a2007a039c01f00e601461ee805080e7007c026806307ba009a016c02d0d1101c625784ad01d101ae169818680d32494376803680c700ac2558028802300443f2403d82320ba404f401180c616ec008803c80c701a43f3803d00061fac3f78967003900f600e8069007a018c3f7403d800a01a45ce87e9003a1f9c4f1870d0fd62b442a0856b179625ac36786d50d9a054448f86ab0d7a070c43d803d15ba22bc04d896f02de0c44313863705160a7c0c980ef04ca0e2410180b5015e021a034c01d00d201ac26f87ef00db31a45cf404d81560f7c270804c80d701a45ce806d094e1f9400187e90872001400e85c100de03f42ad87e10f3601aa036c01d13521fba035c38102be1f7a034c01d00d61fbc0348b71135101a6034801d0ad601b40e987e080db007438680130f8901ae1f187e480d31f9456880690b76231a034c7ef00d61fac27f84fd003a1c3400280690fc20fc414789a9098613040a2813480d701ac568801d1376268426a406b95a2007400287df03a61f841c081cc80d3074c56840178166005a01ec0410079019e1dd83e880370f4c00d4043879e006a01ec03d008501963d5802680c3111c04e405991be00d2000c00117cd015e000805680ab00040ca405180020cd2027c0010e35011e0008c96808b000417d403f80022afa01dc0010e5d00de00087d6806b0004398402d80021742015c001109d00a60008854804f000442d40258002204a010c0011045007600087ec8033000424240098002211a001c0010006133c0048007107a00342b4883f0d9e23cc4a087e48007000c00c8b330a22006400184cf00120004152883d0ad600b43fc401980060194010801d04f62ff40d584470181000e2b18511031216d4012801919b6000a00cc0010042006428882d706ae0d4424184a10a9606e408b402583122202010c009099e13442538019003a007c38b82af106e2bc459d40098a2200642e0852100520084004801d00360094401882510920e0401340258056000428880190b8214840108009003a009400d402b8a2200640108009090e170435981c10b2a14a42b586cf0daa00b448f88f3113a1c443fd84310f8e05e44c489f106f60d2c287806b0d6900a62e080108043000428885c10a42006400e801b00420ba401480259046211c1c08431004900a628880190b82098401082e90022148400e801b00521c4440187f50ff60e04218856b19521b3c36a86cd11e619ac44e8201040616142c784c501d20a7c16787c7043202da014c5110b82098401082e90a4200a4160887f0f9500a600c85c10022007400d838112ca2124013c431149e1f62010c5110b8210244b1824d0b59006601085c108821444266849d003200740ea837105462aa2010c2f300321444266802101ea110424e806d01f616841204021803e074c0068506803f000441e4019899a0642005c00112fe24342b581e0801317040b040078002265a002c01d0035000600480ff03fe00143e780011076159c00380f7006a269c125801e800f002407f81ff000a000441d8bef0a59000600080050f9e0314390800901fe039c003824b0032009c0108267001604045f781ff0d960b5441b898703d20a4c109850b028613141154027974a002a00cc00501ce001c00080c50012206c00c80270de200a400e801b174a0e0440583b50bc900a600480ff0e9a0082013c0050012206c00080c506c5003e33386f102220a54485864d0055000600287b7116e00143e7802701ce19b400480ff0ace1f9401480f70b6e00041c7808d015a003c35488368053291c27d89f910ed009e0028007001200a2000c0050f6e002405189250b6e001400480ff00021f3c01f88c7126a20dc37687e480170e3c007804e800b002407f803b000a0084000800b020e17242bd857d122a009c1138343008a00dc3278983123e23cc33386f10e9a242c1f5820f003610541f783f504a210c43e58719100e1ecc0e3824b045500de00480ff03fe22544428a1b14a5009e00480ff0076002c01b810713c61f141e7804501a2293a005c03b000a008400480ff00160164094802718b6041462f87e9008e07b40028021001203fc01d824b04ce006c55d86f50bda0a42013c05900a2018402a8811000a008400480ff079e009a030c8b7071e001401083cf0199016602c80451041016602a80450f95015600480ff14f600ea005c00901fe001401d802100b2092c13380510016033c0948055116e018202cc0510016038c038405180b2084400480ff00760144125806680a3002407f805903fe00141a1822700a200ec010800100e201a44744071801203fc01d82ad0c9e01a647985b880cf001400480590686089c02880ff007600840338061019d019e00480ff03fe014401d800500420b5459180d480c301843d687d118ca29340a94061838a2c8c3dc819b0ccd0166028803b000a008400480ff18d2316c03d80558f8a1f9c13381c480a300ec0028021025600dc03f40458002002407f803b000a) (ReplayFast.packedGroup 6 0xe24024829f00e201aa00bc013000600440fb80010ad61b3443d80f30daa22740348023146a03ac0488a4b00b2005c03f8079001e27240418252802f000c0e98022802b00642314013802a000a007c6d5113a000c008800100fe01e403a846d0079000e000800300f6011401480f709f6011c0db4003810e003c000807d0005003e2e580010a86298c3f5400d82f21b3c36680130cd621ec27e80170441000e53184688003003403d80450002000c028802b002207dc0028439001e00841c086050dbe161a007c0010ac6003403d8011001e01bc08482ef04c6193c10d894c801f007c006c00f000200340088003000a009c00d805300ca07dc21c86e1009a016200dc001002b172c008400f801a063c000400d800200440018005001e00342b686cf03ee206c1c0805c801f018400d80010022000c00280270072003c41c803b0ada00b436786d50d9a227443d88f303ee180412f8077096e12e400a8505006605f44e482210a06060a007c47914960afc08d830906ea003a00dc0010ac60044001801d00ca012c0fb81790ad61b54366889d10f6006c611401d818a00040088003107200562b586cf11e62494300825f03ee00540c08a5d0c2232ec585401b84420b1405283ac800302040438001005e009c00d85430ad61b3446b8a0b0b321fa427a84410351006e2e5804e800300bc013801b00f6007407b810905de093c33286ef04ce21dc148800103c613345be80d3037d006e021806d00b6044c020856b0d9e1b34492865b11ae09d4528801b0c9a058a043c05b0b961fc2021c043005f00bc00f404f80fa013a040c07b003a03dc1b78036804f008c00e8009004e00da033c023003d003e007806680af003c02b407f801e076a03ec00f0ca901e60078b9880eb003c064406b801e0b0a027c00f009d01a6007873480cb003c4284061801e20fa02dc00f10bd0166007881480a7003c412404b801e1f62020c00f1005008e447800f00461f9c17788488047008c017c7e5001e172c41f401b801e279c505801a8047008c008856b0d9e23cc4a0802f0ad61b54318800f10ae1f644848074805f008c008802f0046003c00188510e6a17042188011000a1f64020855707020e1c4128563080a03f41d38803058a0394376824915861a7c32184b3096a24a432c815b05ba122411c40418862004401e856a805f000c0174033924a29744e7806a8047008c2e580230e1a1fc43e2856b0d9e1b54366891f194e227446b89f1039e010c2b586cd11ae03840a280e8805f00cc5ec856b14fe1b3c5d987d28047003c218885f12121f643f7856b00ca1b3c36a86cd0db2247c4928631113a235c2f68023005e0c2c481402f801e121c3ec890911960cac2188349039e1fbc294802f0c9a010a017c2810d62132c12a81e9036a2b1c01780cb0315008e007891f11960cac218885f0692073c39a8c25023a2144025859914aa1b24254812f017a008c16f403d95e61b3a00dc00f1006279c00d402f8082059c0f488fd041a0a5c0fe81470c1e0252011c00f0ad61b3446b864d0db217b4367865f124a247c39a802304ae113c4bc820708ae0204086810f0aae07ec047829307820a6c13783f301ad008e007864d0e6a0b9c07482b51606008a013c00f0b9a009a016c0590e19006e0fc82491242251a007c3dd003e00bc00782bf1556006a007c00f005e006c001801913ed006e1ee800f173a15ac36a889d1851003e00d803d005a14a400383dd0e4221042b586cf0d9a1b64486892511ae21ec2f68a510c9a0534029864100b607dc136887f001e2a940f7403d87ba001c3f2402d87ba00b4017c07d173a00bc014802f000e01f4008803d0212018433282490dc600da030c00700fa0044017803d021201a4004402f80fa001c008803d005e1fec0fc8c9910fe1f42017c03d000e2d341ee807d0022001403084870ad61b3c366891f124a196c43d86710ff202340178249128e03cc2188233151a05f40d882d30c75018601e8007169a0f7403e8011000a2f6439087f9107202341248a35110615ac0b286cf0d9a1b6432d866b13fe21ec2f68a3f07120a7c085894901da18340638cba807b01e403e809700c200f42b18b9d0112224a030c06107ba20da030c3dd012e01f45ce808700c215ac36a889d00fd01862b18b731346164444983e50342275404c82e900c2028203fc4e700fd021e03e8b9d000e0f74008880b0ad61b3c48f86710d9a21ec36a889d000a20ec492891f097e1edc0fb80c30862021c02f808b0cd6024c13580a91299024e1c48431051a05ec16980931591025e1ee801f07ba001c03e800d0ada1b3c0088005106e206c2188af4811712f4159407d87ba210403c801b00fa001c1ee89130e422f4441b87f90fca025c124856b0d9e1b3436c865b11ae17b411a8caf052603c41de8123057a262a03ec27100f2022c1ee801b000e01f42b586cd11ae026a03ec3f307ea1c8441b87e50ad607dc218807d0d9e1b344ca8605051a0594169409b8136166a02dc7e5058e029c0fb805b163d022e1ee801f07ba022a04dc261013d02665248ae90945025e42082670ff1016e02f805a811f155c1e1408b908215c4584407f80fe20e4405883b134a0b9406f408982320e5c174818907ad021e21884fd11990216134817480ff20e441b8ad5107501f613b850d02fe)) (q (ReplayFast.packedGroup 3 0xd403d82bf08ce129c01b8ab3059613f41464013801a000c03d89410021003e218873b10e9002e0018011001a07dc000802900f6011401a8005001e004c11781d300c600ac02b8873087213dc3728607136e25fc005838903d627240ac80730c75004e0068001007e01ea007c003002200340fb8001005201ec0228035000a019c00488f7086212ec43a80a50dca1b9c4c1897f14ea181c35e894d02ca0e241c3828305520212006c00300220014000801300d211a42b581f7001e014c1c0800d0095003e000801308d2000c008856b0daa22740fb80050d9e017c35580690046005c12a825703a601fc032800f1392) (ReplayFast.packedGroup 2 0xe000c008800d03ee0004014803500f6001400580210702003c00480130dca1b9c32389830c0e1af459380f3153610bc21d843d002e009400a8031051a015431482cb162a05c42358b04802b00242538014802f10bc54d81f701e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398605 : (runProg 6 (evenMask 217) (s2398605,get4 s2398605 0) p2398605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h32 h48 h51 h52 h58 h59 h61 h64 h82 h84 h89 h91 h94 h96 h105 h106 h108 h110 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4087,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 (R u27 Z1231 27) 57),Z2411,Z3384⟩,⟨(R u1 Z376 1),(R (R Z1582 u91 91) u96 96),(R (R Z2696 u84 84) u115 115),Z3722⟩,⟨Z622,(R Z1847 u108 108),(R u51 Z2817 51),Z3901⟩,⟨(R (R (R Z949 u84 84) u91 91) u115 115),(R u57 Z2076 57),(R (R Z3104 u108 108) u122 122),Z3984⟩⟩,⟨⟨⟨Z88,Z4128,Z88,Z88⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2434,Z3470⟩,⟨(R u106 Z466 106),(R u65 Z1670 65),(R Z2750 u125 125),Z3787⟩,⟨(R u7 Z694 7),Z1895,(R Z2854 u115 115),(R Z3923 u48 48)⟩,⟨Z1039,(R Z2195 u59 59),Z3244,Z4009⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4146 u48 48),(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),(R u121 Z2519 121),Z3550⟩,⟨(R Z525 u91 91),(R u106 Z1736 106),Z2767,Z3833⟩,⟨Z739,(R u7 Z1965 7),Z2902,Z3941⟩,⟨Z1110,(R (R Z2299 u46 46) u61 61),Z3298,Z4030⟩⟩,⟨⟨(R u71 Z311 71),Z1534,(R Z2588 u122 122),Z3613⟩,⟨(R Z576 u108 108),(R Z1798 u115 115),Z2791,Z3874⟩,⟨Z847,(R u71 Z2004 71),(R u121 Z3028 121),Z3965⟩,⟨Z1158,(R u110 Z2369 110),Z3327,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4104,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1292 u28 28) u58 58),Z2416,Z3390⟩,⟨(R u65 Z396 65),(R Z1586 u91 91),Z2704,Z3737⟩,⟨Z633,(R Z1851 u108 108),Z2821,(R Z3905 u84 84)⟩,⟨(R (R Z976 u28 28) u52 52),(R u57 Z2083 57),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4132 u48 48),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1422 u84 84) u91 91) u96 96),(R u110 Z2475 110),Z3491⟩,⟨(R u27 Z480 27),(R u65 Z1682 65),Z2754,Z3801⟩,⟨(R u7 Z701 7),(R u6 Z1918 6),Z2859,Z3929⟩,⟨Z1048,(R (R Z2218 u105 105) u108 108),Z3256,Z4013⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4151,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u32 Z1482 32),(R u121 Z2532 121),Z3568⟩,⟨Z534,(R u51 Z1749 51),Z2776,Z3841⟩,⟨Z772,(R u7 Z1976 7),Z2907,(R Z3945 u84 84)⟩,⟨(R u7 Z1122 7),(R u110 Z2311 110),Z3307,(R Z4036 u84 84)⟩⟩,⟨⟨Z315,(R u32 (R u27 Z1539 27) 32),(R (R Z2593 u82 82) u122 122),Z3619⟩,⟨Z580,Z1814,Z2796,Z3879⟩,⟨Z858,(R Z2033 u48 48),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),Z3971⟩,⟨(R u32 Z1174 32),(R u110 Z2379 110),Z3335,Z4058⟩⟩⟩,⟨⟨⟨⟨Z35,Z4109,Z35,Z35⟩,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),Z2421,Z3415⟩,⟨Z421,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2733,Z3763⟩,⟨(R u6 Z647 6),Z1869,Z2834,Z3911⟩,⟨Z1022,Z2175,(R u110 Z3198 110),(R Z3999 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4137,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1440,(R u57 (R u51 Z2490 51) 57),Z3512⟩,⟨(R u27 Z490 27),Z1696,Z2758,Z3817⟩,⟨(R u71 Z717 71),(R u110 (R u70 Z1940 70) 110),(R (R Z2884 u52 52) u64 64),Z3933⟩,⟨(R u6 Z1063 6),(R Z2222 u105 105),(R Z3260 u125 125),Z4020⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4160,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1490,Z2560,Z3575⟩,⟨(R Z553 u28 28),(R u51 Z1763 51),Z2782,Z3860⟩,⟨(R u1 Z795 1),(R u71 Z1991 71),Z2911,Z3955⟩,⟨(R u7 Z1129 7),(R u110 (R u106 Z2360 106) 110),(R Z3315 u96 96),(R Z4041 u84 84)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u32 Z1544 32),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3652⟩,⟨Z599,(R Z1822 u52 52),Z2804,Z3883⟩,⟨Z868,Z2045,(R (R (R (R Z3077 u28 28) u52 52) u59 59) u64 64),Z3975⟩,⟨Z1193,Z2395,Z3351,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4123,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u27 Z1336 27),Z2427,Z3439⟩,⟨(R u106 Z451 106),Z1640,Z2742,Z3780⟩,⟨(R u110 (R u70 Z674 70) 110),Z1886,Z2841,Z3919⟩,⟨Z1032,Z2188,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4005⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4142 u48 48),(R Z188 u84 84),(R Z188 u84 84)⟩,(R Z1453 u61 61),(R u57 (R u51 Z2499 51) 57),Z3519⟩,⟨Z504,(R u106 Z1724 106),Z2762,Z3827⟩,⟨(R u71 Z727 71),(R u110 (R u70 Z1949 70) 110),Z2890,Z3937⟩,⟨(R u70 Z1086 70),Z2243,Z3292,Z4025⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4164,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u32 Z1494 32),(R (R Z2567 u52 52) u58 58),Z3589⟩,⟨Z565,Z1783,Z2786,Z3864⟩,⟨(R u1 Z804 1),(R u71 Z1999 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3961⟩,⟨(R u71 Z1150 71),(R u110 Z2365 110),Z3319,(R Z4046 u84 84)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u27 Z1553 27),Z2685,Z3690⟩,⟨Z612,Z1831,Z2808,Z3896⟩,⟨(R u51 (R u27 Z907 27) 51),Z2059,Z3096,Z3980⟩,⟨(R u57 Z1223 57),Z2401,Z3376,(R Z4082 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4088,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 (R u27 Z1232 27) 57),Z2413,Z3385⟩,⟨(R u1 Z377 1),(R (R Z1583 u91 91) u96 96),(R (R Z2697 u84 84) u115 115),Z3724⟩,⟨Z625,Z1848,(R u51 Z2818 51),Z3902⟩,⟨Z952,(R u57 Z2078 57),Z3158,Z3987⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4129,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u110 Z2463 110),Z3472⟩,⟨Z468,(R u65 Z1673 65),(R Z2751 u125 125),Z3789⟩,⟨(R u7 Z695 7),(R Z1900 u69 69),(R Z2855 u115 115),(R Z3924 u48 48)⟩,⟨Z1041,(R Z2196 u59 59),Z3247,Z4010⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4148,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R Z1478 u94 94) u125 125),(R u121 Z2522 121),Z3563⟩,⟨(R Z526 u91 91),Z1742,Z2768,Z3835⟩,⟨(R u32 Z745 32),(R u7 Z1967 7),Z2903,Z3942⟩,⟨(R u7 Z1116 7),(R (R Z2301 u46 46) u61 61),Z3301,Z4031⟩⟩,⟨⟨(R u71 Z312 71),(R u32 (R u27 Z1535 27) 32),(R (R Z2589 u82 82) u122 122),Z3614⟩,⟨(R Z577 u108 108),Z1799,Z2792,Z3875⟩,⟨Z849,Z2005,(R u121 Z3037 121),Z3966⟩,⟨Z1163,(R u110 Z2371 110),Z3328,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4105 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1293 u28 28) u58 58),Z2418,Z3403⟩,⟨(R u65 Z399 65),(R u32 Z1589 32),Z2712,Z3750⟩,⟨(R u6 Z635 6),Z1852,(R u51 Z2823 51),(R Z3906 u84 84)⟩,⟨(R (R Z977 u28 28) u52 52),(R u110 (R u106 Z2161 106) 110),(R (R (R Z3182 u46 46) u61 61) u64 64),Z3995⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4133,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R Z1423 u84 84) u91 91) u96 96),(R u110 Z2477 110),Z3508⟩,⟨Z481,(R u65 Z1685 65),Z2755,Z3803⟩,⟨(R u7 Z703 7),(R u6 Z1924 6),(R (R Z2880 u52 52) u64 64),Z3930⟩,⟨(R Z1051 u69 69),(R (R Z2219 u105 105) u108 108),Z3257,Z4014⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4152,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u32 Z1485 32),(R Z2537 u115 115),Z3570⟩,⟨Z538,(R u51 Z1752 51),Z2777,Z3854⟩,⟨Z778,(R u7 Z1977 7),Z2908,(R Z3946 u84 84)⟩,⟨(R u7 Z1124 7),Z2317,(R Z3312 u96 96),(R Z4038 u84 84)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u32 (R u27 Z1540 27) 32),(R u51 Z2607 51),Z3620⟩,⟨Z583,Z1817,Z2797,Z3880⟩,⟨Z860,(R Z2035 u48 48),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3972⟩,⟨(R u32 Z1178 32),Z2382,Z3337,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4110,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),Z2422,Z3427⟩,⟨Z433,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2736,Z3775⟩,⟨(R u70 Z664 70),(R Z1875 u5 5),Z2835,Z3912⟩,⟨(R Z1025 u5 5),Z2179,(R (R (R Z3206 u94 94) u122 122) u125 125),(R Z4000 u48 48)⟩⟩,⟨⟨⟨Z141,Z4138,Z141,Z141⟩,(R Z1450 u61 61),(R u57 Z2493 57),Z3514⟩,⟨(R u27 Z493 27),Z1705,Z2759,Z3823⟩,⟨(R u71 Z720 71),(R u70 Z1944 70),(R (R Z2885 u52 52) u64 64),Z3934⟩,⟨(R u6 Z1069 6),Z2231,(R Z3261 u125 125),Z4022⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4161,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1491,(R (R Z2562 u52 52) u58 58),Z3577⟩,⟨Z555,Z1773,Z2783,Z3861⟩,⟨(R u1 Z798 1),(R u71 Z1993 71),(R u57 Z2926 57),Z3956⟩,⟨(R u7 Z1130 7),(R u110 (R u106 Z2361 106) 110),(R Z3316 u96 96),(R Z4043 u84 84)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u27 Z1547 27),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3656⟩,⟨(R Z602 u5 5),(R Z1823 u52 52),Z2805,Z3884⟩,⟨Z898,Z2048,Z3083,Z3976⟩,⟨(R (R Z1210 u84 84) u96 96),Z2396,Z3372,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4124 u48 48),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u27 Z1339 27),Z2430,Z3443⟩,⟨(R u106 Z457 106),(R u1 Z1647 1),Z2745,Z3783⟩,⟨(R u110 (R u70 Z677 70) 110),Z1889,Z2846,Z3920⟩,⟨Z1034,(R Z2191 u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4006⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4143 u48 48),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1468,(R u57 (R u51 Z2502 51) 57),Z3521⟩,⟨Z507,(R u106 Z1727 106),Z2764,Z3828⟩,⟨(R u71 Z729 71),(R u70 Z1950 70),Z2891,Z3938⟩,⟨(R u70 Z1093 70),Z2276,Z3293,Z4027⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4165,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u32 Z1496 32),Z2570,Z3591⟩,⟨Z567,(R Z1795 u115 115),Z2787,Z3866⟩,⟨Z814,(R u71 Z2000 71),(R u121 Z2936 121),Z3962⟩,⟨(R u71 Z1152 71),(R u110 (R u106 Z2366 106) 110),Z3320,(R Z4047 u84 84)⟩⟩,⟨⟨Z368,Z1575,Z2687,Z3716⟩,⟨Z616,Z1837,(R u51 Z2811 51),Z3897⟩,⟨(R u51 Z911 51),Z2060,(R (R Z3099 u108 108) u122 122),(R Z3981 u84 84)⟩,⟨(R u57 Z1225 57),(R Z2404 u48 48),Z3378,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4089,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1269,Z2414,Z3386⟩,⟨(R u1 Z383 1),(R Z1584 u96 96),(R (R Z2698 u84 84) u115 115),Z3733⟩,⟨(R Z627 u69 69),(R Z1849 u108 108),(R u51 Z2819 51),Z3903⟩,⟨(R (R Z973 u28 28) u52 52),(R u57 Z2080 57),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z3988⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4130,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u27 Z1348 27) u59 59),(R u110 Z2464 110),Z3477⟩,⟨Z474,(R u65 Z1676 65),(R Z2752 u125 125),Z3791⟩,⟨(R u7 Z697 7),(R Z1901 u69 69),(R Z2857 u115 115),Z3925⟩,⟨Z1043,Z2215,Z3254,Z4011⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4149,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),(R u121 Z2523 121),Z3564⟩,⟨Z527,Z1746,Z2770,Z3837⟩,⟨(R u32 Z751 32),(R u7 Z1968 7),Z2904,Z3943⟩,⟨(R u7 Z1118 7),(R u110 Z2304 110),Z3302,(R Z4032 u84 84)⟩⟩,⟨⟨(R u71 Z313 71),(R u32 Z1537 32),(R (R Z2591 u82 82) u122 122),Z3615⟩,⟨(R Z578 u108 108),Z1800,Z2793,Z3876⟩,⟨Z854,Z2011,(R (R Z3050 u91 91) u115 115),Z3969⟩,⟨(R u32 Z1168 32),(R u110 (R u106 Z2372 106) 110),Z3331,(R Z4055 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4106,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1295 u28 28) u58 58),Z2419,Z3412⟩,⟨(R u65 Z405 65),(R u32 Z1595 32),(R Z2721 u61 61),Z3756⟩,⟨(R u6 Z638 6),Z1860,(R u51 Z2824 51),Z3907⟩,⟨Z1004,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),(R (R (R Z3183 u46 46) u58 58) u61 61),Z3996⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4135,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z1426 u84 84) u91 91) u96 96),(R Z2486 u108 108),Z3509⟩,⟨(R u27 Z484 27),(R Z1687 u105 105),Z2756,Z3805⟩,⟨(R u7 Z704 7),(R u70 Z1935 70),(R (R Z2881 u52 52) u64 64),Z3931⟩,⟨(R Z1053 u69 69),(R (R Z2220 u105 105) u108 108),(R Z3258 u125 125),(R Z4015 u84 84)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4158,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1486,Z2541,Z3572⟩,⟨(R Z551 u28 28),(R u51 Z1754 51),Z2780,Z3858⟩,⟨(R Z786 u96 96),(R u7 Z1978 7),Z2909,Z3948⟩,⟨(R u7 Z1126 7),(R (R Z2328 u105 105) u125 125),(R Z3313 u96 96),(R Z4039 u84 84)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u32 (R u27 Z1541 27) 32),(R u51 Z2610 51),Z3627⟩,⟨Z590,(R Z1820 u52 52),Z2800,Z3881⟩,⟨Z863,Z2042,(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),Z3973⟩,⟨(R u32 Z1181 32),Z2393,Z3339,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4111,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R (R Z1319 u82 82) u89 89) u122 122),Z2424,Z3432⟩,⟨(R Z443 u42 42),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2738,Z3776⟩,⟨(R u110 (R u70 Z668 70) 110),Z1881,Z2836,Z3915⟩,⟨(R Z1027 u5 5),Z2183,Z3211,Z4001⟩⟩,⟨⟨⟨Z161,Z4139,Z161,Z161⟩,(R Z1451 u61 61),(R u57 Z2496 57),Z3515⟩,⟨Z496,(R Z1715 u42 42),Z2760,Z3824⟩,⟨(R u71 Z723 71),(R u110 (R u70 Z1946 70) 110),Z2886,Z3935⟩,⟨(R u6 Z1073 6),Z2232,(R Z3263 u125 125),Z4023⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4162,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u32 Z1492 32),(R (R Z2563 u52 52) u58 58),Z3578⟩,⟨Z556,Z1774,Z2784,Z3862⟩,⟨(R u1 Z800 1),(R u71 Z1994 71),(R u57 Z2927 57),Z3959⟩,⟨(R u71 Z1139 71),(R u110 (R u106 Z2362 106) 110),Z3317,(R Z4044 u84 84)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1549,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3670⟩,⟨Z609,(R Z1824 u52 52),Z2806,Z3886⟩,⟨(R u51 Z902 51),Z2049,Z3085,Z3977⟩,⟨(R (R Z1214 u84 84) u96 96),Z2398,Z3373,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4125,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),Z2432,Z3445⟩,⟨(R u106 Z460 106),(R u1 Z1659 1),(R Z2747 u125 125),Z3784⟩,⟨Z686,Z1890,Z2847,Z3921⟩,⟨Z1035,(R Z2193 u59 59),(R (R Z3236 u59 59) u64 64),Z4007⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z4144 u48 48),(R u6 Z259 6),(R u6 Z259 6)⟩,(R (R Z1475 u89 89) u94 94),(R u57 (R u51 Z2503 51) 57),Z3524⟩,⟨Z513,(R u106 Z1730 106),Z2765,Z3829⟩,⟨(R u71 Z730 71),(R u110 (R u70 Z1951 70) 110),Z2892,Z3939⟩,⟨(R u70 Z1099 70),Z2289,Z3295,Z4028⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4166,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 Z1497 32),Z2573,Z3593⟩,⟨Z570,(R Z1796 u115 115),Z2788,Z3868⟩,⟨(R u65 Z837 65),(R u71 Z2002 71),(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125),(R Z3963 u48 48)⟩,⟨(R u71 Z1153 71),(R u110 (R u106 Z2367 106) 110),Z3321,Z4049⟩⟩,⟨⟨(R u1 Z370 1),Z1576,Z2690,Z3719⟩,⟨Z618,Z1841,(R u51 Z2812 51),Z3899⟩,⟨(R u51 (R u27 Z913 27) 51),Z2061,(R (R Z3101 u108 108) u122 122),(R Z3982 u84 84)⟩,⟨(R u57 Z1226 57),(R Z2406 u48 48),Z3380,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4103,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1291 u28 28) u58 58),Z2415,Z3388⟩,⟨Z391,(R (R Z1585 u91 91) u96 96),Z2700,Z3735⟩,⟨(R Z628 u69 69),(R Z1850 u108 108),Z2820,Z3904⟩,⟨(R (R Z975 u28 28) u52 52),(R u57 Z2081 57),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3991⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4131,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1417,(R u110 Z2465 110),Z3488⟩,⟨(R u27 Z477 27),(R u65 Z1679 65),Z2753,Z3792⟩,⟨(R u7 Z700 7),(R Z1902 u69 69),(R Z2858 u115 115),Z3926⟩,⟨Z1045,(R (R Z2217 u105 105) u108 108),Z3255,Z4012⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4150,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1480 u89 89) u125 125),(R u121 Z2531 121),Z3566⟩,⟨Z528,Z1748,Z2771,Z3839⟩,⟨(R Z761 u48 48),(R u7 Z1974 7),Z2906,Z3944⟩,⟨(R u7 Z1120 7),(R u110 Z2306 110),Z3304,(R Z4034 u84 84)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u32 Z1538 32),(R (R Z2592 u82 82) u122 122),Z3616⟩,⟨(R Z579 u108 108),Z1803,Z2794,Z3877⟩,⟨Z856,Z2017,Z3052,Z3970⟩,⟨(R u32 Z1172 32),(R u110 (R u106 Z2374 106) 110),Z3333,Z4056⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4108,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1316 u82 82) u89 89) u94 94),Z2420,Z3413⟩,⟨(R (R Z417 u89 89) u105 105),(R u32 (R Z1608 u28 28) 32),(R Z2722 u61 61),Z3757⟩,⟨(R u6 Z644 6),Z1866,Z2830,Z3908⟩,⟨Z1013,Z2170,(R (R (R Z3184 u46 46) u58 58) u64 64),Z3998⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4136,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1428,Z2488,Z3510⟩,⟨(R u27 Z486 27),Z1693,Z2757,Z3810⟩,⟨(R u7 Z706 7),(R u70 Z1938 70),(R Z2882 u52 52),Z3932⟩,⟨(R Z1056 u69 69),(R Z2221 u108 108),(R Z3259 u125 125),Z4018⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4159,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1488,Z2548,Z3574⟩,⟨(R Z552 u28 28),(R u51 Z1760 51),Z2781,Z3859⟩,⟨(R Z789 u96 96),(R u71 Z1988 71),Z2910,Z3952⟩,⟨(R u7 Z1127 7),(R u110 (R u106 Z2356 106) 110),(R Z3314 u96 96),(R (R Z4040 u48 48) u84 84)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u32 Z1543 32),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3632⟩,⟨Z596,Z1821,Z2801,Z3882⟩,⟨Z866,Z2043,(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59),Z3974⟩,⟨Z1186,Z2394,Z3341,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4112,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),Z2425,Z3437⟩,⟨Z448,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2739,Z3778⟩,⟨(R u70 Z670 70),Z1884,Z2840,Z3916⟩,⟨Z1031,Z2185,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4002⟩⟩,⟨⟨⟨Z163,(R Z4140 u48 48),Z163,Z163⟩,(R Z1452 u61 61),(R u57 Z2497 57),Z3517⟩,⟨Z501,(R u106 Z1721 106),Z2761,Z3826⟩,⟨(R u71 Z726 71),(R u70 Z1947 70),Z2889,Z3936⟩,⟨(R u6 Z1077 6),Z2233,Z3291,(R Z4024 u48 48)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4163,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 Z1493 32),(R (R Z2565 u52 52) u58 58),Z3579⟩,⟨Z559,Z1777,Z2785,Z3863⟩,⟨(R u1 Z802 1),(R u71 Z1997 71),(R u57 Z2928 57),Z3960⟩,⟨(R u71 Z1144 71),(R u110 Z2363 110),Z3318,(R Z4045 u84 84)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u27 Z1552 27),Z2684,Z3689⟩,⟨Z610,Z1828,(R u51 Z2807 51),Z3895⟩,⟨(R u51 Z905 51),Z2054,Z3087,Z3978⟩,⟨(R u57 (R u27 Z1220 27) 57),Z2399,Z3375,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4127,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),Z2433,Z3469⟩,⟨(R u106 Z463 106),Z1661,(R Z2748 u125 125),Z3786⟩,⟨(R u7 Z691 7),Z1892,(R Z2853 u115 115),Z3922⟩,⟨Z1037,(R Z2194 u59 59),Z3242,Z4008⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z4145 u48 48),(R u6 Z260 6),(R u6 Z260 6)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),(R u57 Z2505 57),Z3548⟩,⟨(R Z521 u91 91),(R u106 Z1733 106),Z2766,Z3830⟩,⟨(R u71 Z732 71),Z1958,Z2896,Z3940⟩,⟨(R (R Z1105 u82 82) u94 94),(R (R Z2297 u46 46) u61 61),Z3296,Z4029⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4167,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1500,Z2579,Z3596⟩,⟨(R Z575 u108 108),(R Z1797 u115 115),Z2790,Z3873⟩,⟨(R (R Z840 u82 82) u89 89),(R u71 Z2003 71),(R u121 Z3026 121),(R Z3964 u48 48)⟩,⟨(R u71 Z1156 71),(R u110 (R u106 Z2368 106) 110),Z3323,Z4051⟩⟩,⟨⟨(R u1 Z373 1),(R (R Z1581 u91 91) u96 96),(R (R Z2695 u84 84) u115 115),Z3721⟩,⟨Z619,(R Z1846 u108 108),(R u51 Z2813 51),Z3900⟩,⟨(R u51 (R u27 Z916 27) 51),Z2063,(R (R Z3102 u108 108) u122 122),Z3983⟩,⟨(R u57 (R u27 Z1229 27) 57),Z2409,Z3382,Z4086⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
