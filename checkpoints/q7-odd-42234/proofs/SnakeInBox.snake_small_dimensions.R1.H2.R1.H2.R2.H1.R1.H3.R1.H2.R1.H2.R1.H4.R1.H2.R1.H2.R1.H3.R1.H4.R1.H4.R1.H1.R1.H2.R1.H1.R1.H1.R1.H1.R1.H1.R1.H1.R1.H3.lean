import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3244301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104447402121) (lf 15704342582) (lf 128104447402121) (lf 128104447402121)) (lf 44535120453641) (lf 130307766132901)) (node (node (lf 663569) (lf 3359067) (lf 663569) (lf 663569)) (node (lf 11879702701) (lf 136354475212896) (lf 11879702701) (lf 11879702701)) (lf 14698602707) (lf 1071986469458690250)) (node (node (lf 88520954912905) (lf 16912449541) (lf 88520954912905) (lf 88520954912905)) (lf 1116998273120665752) (lf 122610245066955) (lf 15638077617)) (node (node (lf 8264866511433774596240) (lf 15302008932) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691421873) (lf 140202699612367) (lf 1153060608667254972))) (node (node (node (lf 1122437) (lf 3522841) (lf 1122437) (lf 1122437)) (node (lf 102815948431523) (lf 1572936) (lf 102815948431523) (lf 102815948431523)) (lf 129207314768067) (lf 128108608643271)) (node (node (lf 7748434236364146507923) (lf 3309933) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387141674337476644) (lf 139654620758136) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 121510330671253) (lf 130307900350669)) (node (node (lf 120407194820755) (lf 12483354682) (lf 120407194820755) (lf 120407194820755)) (lf 855786745484361882) (lf 68725987057749) (lf 16712130775)) (node (node (lf 29140078338083) (lf 10201137176) (lf 29140078338083) (lf 29140078338083)) (lf 9445602264933595480224) (lf 12987084341976450695200) (lf 1153061708850118878))) (node (node (node (lf 237585) (lf 3473717) (lf 237585) (lf 237585)) (node (lf 11879686315) (lf 15435874376) (lf 11879686315) (lf 11879686315)) (lf 14832738501) (lf 66527500755045)) (node (node (lf 117108525703317) (lf 3391869) (lf 117108525703317) (lf 117108525703317)) (lf 846776247694688404) (lf 122609976533143) (lf 13503584176538449985582)) (node (node (lf 14832345237) (lf 15436144742) (lf 14832345237) (lf 14832345237)) (lf 106115557138605) (lf 139103322218701) (lf 141303956185305)) (node (node (lf 8412490009117514285188) (lf 117659019165736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55531042021443) (lf 123709890896033) (lf 141304358969537))) (node (node (node (lf 647185) (lf 3457353) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 125358687682646) (lf 7449600047) (lf 7449600047)) (lf 16040714439) (lf 16712016101)) (node (node (lf 118207768879251) (lf 12482723845) (lf 118207768879251) (lf 118207768879251)) (lf 66524279119897) (lf 136903762026649) (lf 140203773452463)) (node (node (lf 14966841503) (lf 1187894) (lf 14966841503) (lf 14966841503)) (lf 69823216672799) (lf 69825498701903) (lf 876635)) (node (node (lf 783718705347707014) (lf 123157382692916) (lf 783718705347707014) (lf 783718705347707014)) (lf 56629748359235) (lf 15504007331) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 12886425658) (lf 128104447385737) (lf 128104447385737)) (lf 12101532526851584983048) (lf 1062977070778040484)) (node (node (lf 1712273) (lf 3490145) (lf 1712273) (lf 1712273)) (node (lf 106114751766697) (lf 128658162139236) (lf 106114751766697) (lf 106114751766697)) (lf 14698569875) (lf 1071985919098699946)) (node (node (lf 6789122479188201341064) (lf 1187847) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105016045559963) (lf 999920078253867210) (lf 1153052362329948336)) (node (node (lf 11476967587) (lf 15704662122) (lf 11476967587) (lf 11476967587)) (lf 141300197744825) (lf 9371954918371161194702) (lf 69826438225983))) (node (node (node (lf 73735) (lf 3457315) (lf 73735) (lf 73735)) (node (lf 129204361715875) (lf 15033958496) (lf 129204361715875) (lf 129204361715875)) (lf 6241787981) (lf 128108608413863)) (node (node (lf 46732801122323) (lf 3482023) (lf 46732801122323) (lf 46732801122323)) (lf 103916265447603) (lf 972894631594852500) (lf 15906676941)) (node (node (lf 981871590655615122) (lf 1105992) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570810909) (lf 123709890978005) (lf 1144050661371723990)) (node (node (lf 55528894341157) (lf 125354526933016) (lf 55528894341157) (lf 55528894341157)) (lf 4765294659) (lf 123710025212113) (lf 1148553160883421374))) (node (node (node (lf 1286289) (lf 3408183) (lf 1286289) (lf 1286289)) (node (lf 11879686309) (lf 17046683720) (lf 11879686309) (lf 11879686309)) (lf 1695823) (lf 66527500754985)) (node (node (lf 7822122132367603810436) (lf 3383707) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1396146674501730326) (lf 9076798002144061571222) (lf 16040943791)) (node (node (lf 4228128799) (lf 16644104312) (lf 4228128799) (lf 4228128799)) (lf 139101174472861) (lf 9298167940976811344076) (lf 1153058410315186392)) (node (node (lf 1368103) (lf 126455112319016) (lf 1368103) (lf 1368103)) (lf 97926681079912863791333380) (lf 9445746397716005191888) (lf 17249050873))) (node (node (node (lf 1695889) (lf 3342673) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 138552827412566) (lf 16040468655) (lf 16040468655)) (lf 53331750412361) (lf 1117020816129425576)) (node (node (lf 963853893275631750) (lf 14228168788) (lf 963853893275631750) (lf 963853893275631750)) (lf 136902151184565) (lf 9150593986187843240088) (lf 16040960209)) (node (node (lf 53328528777241) (lf 1573009) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117051) (lf 123710025195735) (lf 8389501021)) (node (node (lf 1384489) (lf 136351522422836) (lf 1384489) (lf 1384489)) (lf 56630687883331) (lf 1876069) (lf 3293443)))) (node (node (node (node (lf 1597587) (lf 3326223) (lf 1597587) (lf 1597587)) (node (lf 8560081976655523119240) (lf 119859250413626) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 120410416455883) (lf 1892455)) (node (node (lf 10403094675) (lf 3457381) (lf 10403094675) (lf 10403094675)) (node (lf 7084346957107568115856) (lf 128658296356966) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 186923151433748) (lf 68726792429645)) (node (node (lf 7969822190145161560200) (lf 10201653272) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015911276715) (lf 999919527894007962) (lf 2023635)) (node (node (lf 12013854883) (lf 16912621692) (lf 12013854883) (lf 12013854883)) (lf 106115557171361) (lf 9371954918370892693662) (lf 141304358953151))) (node (node (node (lf 1122439) (lf 3424553) (lf 1122439) (lf 1122439)) (node (lf 1053937981860438178) (lf 16644571256) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7315628109) (lf 135805189808295)) (node (node (lf 46732801187861) (lf 3424633) (lf 46732801187861) (lf 46732801187861)) (lf 103915996995733) (lf 188022797295686) (lf 139104127590605)) (node (node (lf 10805813403) (lf 14362402902) (lf 10805813403) (lf 10805813403)) (lf 106115557187757) (lf 121510733455565) (lf 206716776947768)) (node (node (lf 99517413499043) (lf 138548666662936) (lf 99517413499043) (lf 99517413499043)) (lf 13624729795) (lf 141302345490649) (lf 70927023808609))) (node (node (node (lf 1417349) (lf 3178813) (lf 1417349) (lf 1417349)) (node (lf 15906218149) (lf 125358553464916) (lf 15906218149) (lf 15906218149)) (lf 14027448523) (lf 57731139051561)) (node (node (lf 1237015) (lf 1106053) (lf 1237015) (lf 1237015)) (lf 31339772813353) (lf 123709622509781) (lf 17114718415)) (node (node (lf 10805829783) (lf 17046757502) (lf 10805829783) (lf 10805829783)) (lf 9298023808194401697964) (lf 9298154428528259072156) (lf 1153058409375531192)) (node (node (lf 56628003282983) (lf 139649252048936) (lf 56628003282983) (lf 56628003282983)) (lf 125908377247941) (lf 9445746397715736690848) (lf 17249050817))) (node (node (node (lf 1433759) (lf 3490133) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 126458467762266) (lf 12819226791) (lf 12819226791)) (lf 14027448525) (lf 131407546245291)) (node (node (lf 18143619768341) (lf 15033475168) (lf 18143619768341) (lf 18143619768341)) (lf 106115288604825) (lf 1794139) (lf 16040927409)) (node (node (lf 106113677910169) (lf 14228267092) (lf 106113677910169) (lf 106113677910169)) (lf 140200551866527) (lf 123710025162959) (lf 141304224653533)) (node (node (lf 89464347826477860678582308) (lf 1572918) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 127008023044291) (lf 1603338648727093284) (lf 3449251)))) (node (node (node (node (lf 73733) (lf 3408153) (lf 73733) (lf 73733)) (node (lf 1400875) (lf 128655343566906) (lf 1400875) (lf 1400875)) (lf 129207314784459) (lf 13208364209916567142438)) (node (node (lf 12013723795) (lf 3408231) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 136355146301546) (lf 12550824099) (lf 12550824099)) (lf 119311307530437) (lf 16980484331)) (node (node (lf 102814874558611) (lf 12080701492) (lf 102814874558611) (lf 102814874558611)) (lf 855787295844221098) (lf 68725718605909) (lf 1728691)) (node (node (lf 8338730055520019054755) (lf 98966247473176) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115288670369) (lf 70925010329693) (lf 140204310388959))) (node (node (node (lf 40134926082057) (lf 3162411) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094042157) (lf 14362001480) (lf 4094042157) (lf 4094042157)) (lf 15906480331) (lf 9076843046387410583718)) (node (node (lf 99516339626131) (lf 3539321) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 1540282755446259734) (lf 69826438324327)) (node (node (lf 10805813397) (lf 15033491552) (lf 10805813397) (lf 10805813397)) (lf 103916399665309) (lf 139103053766813) (lf 141303956299993)) (node (node (lf 125905692598437) (lf 102265856147496) (lf 125905692598437) (lf 125905692598437)) (lf 15235375299) (lf 123709890961617) (lf 141304359002337))) (node (node (node (lf 1679533) (lf 3547567) (lf 1679533) (lf 1679533)) (node (lf 4228259887) (lf 138552693194836) (lf 4228259887) (lf 4228259887)) (lf 13893198023) (lf 128108608659625)) (node (node (lf 47832447000599) (lf 10201636888) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136297) (lf 123709622509721) (lf 131407411994799)) (node (node (lf 12819095707) (lf 11275477032) (lf 12819095707) (lf 12819095707)) (lf 9298023808193998979228) (lf 69825498701915) (lf 1024059)) (node (node (lf 96218610196643) (lf 12080185396) (lf 96218610196643) (lf 96218610196643)) (lf 8412670172895966150788) (lf 15369789635) (lf 141303956119745))) (node (node (node (lf 1187857) (lf 3424599) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 139652607492186) (lf 1450033) (lf 1450033)) (lf 14430150867) (lf 131407411962059)) (node (node (lf 10330428900450345582600) (lf 15436128358) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 864792845361676440) (lf 122610379350171) (lf 15906709681)) (node (node (lf 123705863938201) (lf 14630920282) (lf 123705863938201) (lf 123705863938201)) (lf 9371810785588751483038) (lf 140202833862815) (lf 140754468831420)) (node (node (lf 89464347826477860678565896) (lf 14630469686) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1035945575395639430) (lf 128108474425541) (lf 3383707))))) (node (node (node (node (node (lf 1204357) (lf 3260685) (lf 1204357) (lf 1204357)) (node (lf 101716705222821) (lf 16643981366) (lf 101716705222821) (lf 101716705222821)) (lf 12101532530700077023300) (lf 128108474179749)) (node (node (lf 1187977) (lf 3318163) (lf 1187977) (lf 1187977)) (node (lf 106114751783081) (lf 138553498501216) (lf 106114751783081) (lf 106114751783081)) (lf 14430134467) (lf 1071986469458690218)) (node (node (lf 119307817394325) (lf 16912523388) (lf 119307817394325) (lf 119307817394325)) (lf 1531963) (lf 122610245066907) (lf 1153052362330144976)) (node (node (lf 8265006124671624773776) (lf 15435874321) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691421857) (lf 140202699612319) (lf 2089087))) (node (node (node (lf 1220741) (lf 3211553) (lf 1220741) (lf 1220741)) (node (lf 129204227498147) (lf 14228652116) (lf 129204227498147) (lf 129204227498147)) (lf 981897982156300482) (lf 128108608643239)) (node (node (lf 1220629) (lf 3342701) (lf 1220629) (lf 1220629)) (node (lf 1387141674337476628) (lf 139654889193596) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 990910679573217476) (lf 139104127639757)) (node (node (lf 120409073901723) (lf 1572871) (lf 120409073901723) (lf 120409073901723)) (lf 1548349) (lf 53332555767837) (lf 17114783975)) (node (node (lf 55528894275619) (lf 116558433779736) (lf 55528894275619) (lf 55528894275619)) (lf 9445602264933327044768) (lf 12987084341976450596896) (lf 1153061708850118846))) (node (node (node (lf 368657) (lf 3506485) (lf 368657) (lf 368657)) (node (lf 11611234469) (lf 15704342600) (lf 11611234469) (lf 11611234469)) (lf 15906480325) (lf 57731273498697)) (node (node (lf 117110136316053) (lf 3416479) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163456660) (lf 135804653068439) (lf 16040943847)) (node (node (lf 14832607389) (lf 15704342535) (lf 14832607389) (lf 14832607389)) (lf 106115557138589) (lf 139103322218653) (lf 141303956185273)) (node (node (lf 8412526037914533249156) (lf 119858042454056) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 55530505183301) (lf 141302345474209) (lf 17249067233))) (node (node (node (lf 9961593105864873607174) (lf 3490121) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879702699) (lf 126458199326806) (lf 11879702699) (lf 11879702699)) (lf 16040845519) (lf 15638241449)) (node (node (lf 118208171548823) (lf 12483338298) (lf 118208171548823) (lf 118208171548823)) (lf 66524279021593) (lf 136904298930329) (lf 9372022478413690945710)) (node (node (lf 8191210140627843104918) (lf 12482723857) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11732696719070832476190) (lf 69825498701855) (lf 876603)) (node (node (lf 1035920284480454790) (lf 125356405981236) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 47834058006599) (lf 15772442819) (lf 3195139)))) (node (node (node (node (lf 1335431) (lf 3211535) (lf 1335431) (lf 1335431)) (node (lf 128105521160329) (lf 12482838586) (lf 128105521160329) (lf 128105521160329)) (lf 12101532530700077023240) (lf 1044961022799544484)) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 11879686313) (lf 136354743648356) (lf 11879686313) (lf 11879686313)) (lf 1744981) (lf 1941613)) (node (node (lf 7969714099905612644488) (lf 1105937) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399648939) (lf 999920078253867162) (lf 1153052362061512880)) (node (node (lf 12013838499) (lf 16643981329) (lf 12013838499) (lf 12013838499)) (lf 106115691323553) (lf 8265145767599913156766) (lf 14093889002892771967038))) (node (node (node (lf 188423) (lf 3522851) (lf 188423) (lf 188423)) (node (lf 129205167055019) (lf 15302393956) (lf 129205167055019) (lf 129205167055019)) (lf 7315529805) (lf 131407143526599)) (node (node (lf 29139004497941) (lf 3252619) (lf 29139004497941) (lf 29139004497941)) (lf 101716973740197) (lf 990909030104334484) (lf 15906676909)) (node (node (lf 1286173) (lf 14227767303) (lf 1286173) (lf 1286173)) (lf 11658617006051033448476) (lf 123709890977997) (lf 2039929)) (node (node (lf 95119098552483) (lf 126454038577176) (lf 95119098552483) (lf 95119098552483)) (lf 13356277955) (lf 141302345490653) (lf 2105473))) (node (node (node (lf 1417361) (lf 3473719) (lf 1417361) (lf 1417361)) (node (lf 12685025453) (lf 117661971955796) (lf 12685025453) (lf 12685025453)) (lf 6376005711) (lf 57731273269289)) (node (node (lf 7822230218758660702340) (lf 3441023) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11437260579666835849238) (lf 9076770979996205891734) (lf 17114718439)) (node (node (lf 6375612447) (lf 16912449543) (lf 6375612447) (lf 6375612447)) (lf 139100905971885) (lf 8265136760400524181660) (lf 1153058410315186360)) (node (node (lf 30239321546787) (lf 128654135607336) (lf 30239321546787) (lf 30239321546787)) (lf 117111747289283) (lf 8302034753247350751392) (lf 141304224751841))) (node (node (node (lf 1302663) (lf 3375445) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 139652339056726) (lf 11745452199) (lf 11745452199)) (lf 53331750395977) (lf 1925227)) (node (node (lf 963857191877664902) (lf 14362386518) (lf 963857191877664902) (lf 963857191877664902)) (lf 101716973658265) (lf 1117012018962530456) (lf 16040960177)) (node (node (lf 10625473221738958618640) (lf 589841) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 140200686117039) (lf 123710025195727) (lf 70926889492573)) (node (node (lf 22542605918217) (lf 138550545711156) (lf 22542605918217) (lf 22542605918217)) (lf 56630687948871) (lf 59930162274341) (lf 3326211)))) (node (node (node (node (lf 1597603) (lf 3178773) (lf 1597603) (lf 1597603)) (node (lf 8560118005452542083208) (lf 123157785346106) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 129206509478091) (lf 61029808136231)) (node (node (lf 12013707411) (lf 3506533) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 136354877866086) (lf 12550840499) (lf 12550840499)) (lf 186922681532436) (lf 68726792429613)) (node (node (lf 1269787) (lf 11274616839) (lf 1269787) (lf 1269787)) (lf 105015911276699) (lf 1810525) (lf 2023603)) (node (node (lf 15235080355) (lf 17046683665) (lf 15235080355) (lf 15235080355)) (lf 141300197728441) (lf 9371950412022486253726) (lf 141304358887647))) (node (node (node (lf 1237127) (lf 3457321) (lf 1237127) (lf 1237127)) (node (lf 1053944579064430763) (lf 16913006716) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14027432139) (lf 9076870068535266394310)) (node (node (lf 83418980732527781374738436) (lf 3449251) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 99517816152213) (lf 188022797295638) (lf 139104127590573)) (node (node (lf 10537361557) (lf 14630469639) (lf 10537361557) (lf 10537361557)) (lf 106115557187741) (lf 139103053766869) (lf 206716307046456)) (node (node (lf 125905692565667) (lf 139648178307096) (lf 125905692565667) (lf 125905692565667)) (lf 14161600707) (lf 123710025179297) (lf 70926889590881))) (node (node (node (lf 1679493) (lf 3277117) (lf 1679493) (lf 1679493)) (node (lf 15906349229) (lf 126458065109076) (lf 15906349229) (lf 15906349229)) (lf 14027448519) (lf 66527500509225)) (node (node (lf 30238247673875) (lf 1187845) (lf 30238247673875) (lf 30238247673875)) (lf 31339772813337) (lf 136903762043093) (lf 17114718383)) (node (node (lf 12819112095) (lf 10200743953) (lf 12819112095) (lf 12819112095)) (lf 9298023808194401697948) (lf 9298167940976408625308) (lf 1040509)) (node (node (lf 56628540153895) (lf 12080037940) (lf 56628540153895) (lf 56628540153895)) (lf 954875284410613892) (lf 9445746396616225063072) (lf 141304224555201))) (node (node (node (lf 1695903) (lf 3539285) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 128657491050586) (lf 16040452263) (lf 16040452263)) (lf 15101206735) (lf 130307900334283)) (node (node (lf 10330428900450345598996) (lf 15301640197) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 136902151184553) (lf 12765570287955624935450) (lf 16040730801)) (node (node (lf 123705863954585) (lf 14362001425) (lf 123705863954585) (lf 123705863954585)) (lf 864796144299262110) (lf 140202833862871) (lf 141304224522429)) (node (node (lf 89464347790445215167578120) (lf 589878) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 127008023109831) (lf 1603340847750348836) (lf 3482023)))) (node (node (node (node (lf 172037) (lf 3424537) (lf 172037) (lf 172037)) (node (lf 10994736881380318609451) (lf 136351925076026) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 120410416439491) (lf 1612345848116068390)) (node (node (lf 14161207443) (lf 3457383) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 138554169589866) (lf 12550824083) (lf 12550824083)) (lf 121510599237829) (lf 15906726093)) (node (node (lf 120407060603027) (lf 442375) (lf 120407060603027) (lf 120407060603027)) (lf 855787295844221082) (lf 51133398294557) (lf 135255098540210)) (node (node (lf 1351717) (lf 10200989720) (lf 1351717) (lf 1351717)) (lf 7121298999747529801888) (lf 53332689952801) (lf 140204310388927))) (node (node (node (lf 79790579942186610048679940) (lf 3309873) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4094009381) (lf 14630469704) (lf 4094009381) (lf 4094009381)) (lf 14027432133) (lf 9076870068535266164902)) (node (node (lf 117108525670547) (lf 3187075) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163571364) (lf 122610110881991) (lf 61030076833871)) (node (node (lf 12684894365) (lf 15301640199) (lf 12684894365) (lf 12684894365)) (lf 139100906021045) (lf 123709890928845) (lf 136905775456473)) (node (node (lf 125906229469349) (lf 12886278184) (lf 125906229469349) (lf 125906229469349)) (lf 8338874188302428700867) (lf 141302345474265) (lf 141304359002305))) (node (node (node (lf 918828892453732484) (lf 3342661) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7449485359) (lf 139652204838996) (lf 7449485359) (lf 7449485359)) (lf 14966972619) (lf 16712016103)) (node (node (lf 47832446984211) (lf 11275378728) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136281) (lf 136903762043033) (lf 140203773485263)) (node (node (lf 14966579355) (lf 12080021521) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 53332690001999) (lf 1040491)) (node (node (lf 127004935774371) (lf 116560312827956) (lf 127004935774371) (lf 127004935774371)) (lf 1026937276964839556) (lf 15369789603) (lf 17248821441))) (node (node (node (lf 139273) (lf 3473751) (lf 139273) (lf 139273)) (node (lf 1369121227842879504) (lf 125359358771296) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 14698586323) (lf 131407411962027)) (node (node (lf 101715094462613) (lf 15704342533) (lf 101715094462613) (lf 101715094462613)) (lf 1116998273120764072) (lf 121510733439179) (lf 15906513073)) (node (node (lf 123708011454621) (lf 15033171985) (lf 123708011454621) (lf 123708011454621)) (lf 1144019871287591070) (lf 122610245099727) (lf 140754468700348)) (node (node (lf 128104447402149) (lf 15033172022) (lf 128104447402149) (lf 128104447402149)) (lf 1035945575865442438) (lf 128108474425509) (lf 3211529))))) (node (node (node (node (node (lf 1335429) (lf 3293453) (lf 1335429) (lf 1335429)) (node (lf 128104984289445) (lf 16912449590) (lf 128104984289445) (lf 128104984289445)) (lf 12101424440460528091144) (lf 130307497435301)) (node (node (lf 1319057) (lf 3375457) (lf 1319057) (lf 1319057)) (node (lf 11879702697) (lf 139653010145376) (lf 11879702697) (lf 11879702697)) (lf 14430134419) (lf 1071986469458493610)) (node (node (lf 119307280490633) (lf 17046683653) (lf 119307280490633) (lf 119307280490633)) (lf 105016045559987) (lf 122610245001371) (lf 1153052362330144944)) (node (node (lf 1306066984232058915) (lf 15436226662) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 141300197744829) (lf 140202699579599) (lf 70927023726687))) (node (node (node (lf 1351813) (lf 3277089) (lf 1351813) (lf 1351813)) (node (lf 129205167038635) (lf 14362869846) (lf 129205167038635) (lf 129205167038635)) (lf 1053955576194228418) (lf 135805726957799)) (node (node (lf 29138736029715) (lf 3285391) (lf 29138736029715) (lf 29138736029715)) (lf 1387139475112755220) (lf 8117540287063797563540) (lf 139104127639725)) (node (node (lf 120409073868947) (lf 1572999) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860085) (lf 68725718556749) (lf 17114783959)) (node (node (lf 55528357437477) (lf 119856968712216) (lf 55528357437477) (lf 55528357437477)) (lf 9445602263833815416992) (lf 12987084341976316379168) (lf 1153061708849987774))) (node (node (node (lf 630801) (lf 3522869) (lf 630801) (lf 630801)) (node (lf 12684992683) (lf 16643981384) (lf 12684992683) (lf 12684992683)) (lf 15906611405) (lf 57731273498665)) (node (node (lf 117110136348821) (lf 3441021) (lf 117110136348821) (lf 117110136348821)) (lf 1396149973103861798) (lf 9076798002144061571270) (lf 17114718443)) (node (node (lf 8117414157133615939732) (lf 15704580202) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472885) (lf 139103053717709) (lf 141303956054201)) (node (node (lf 8412526040113556504708) (lf 123156577386536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55531042054213) (lf 123709622460577) (lf 17249067201))) (node (node (node (lf 1302673) (lf 3539273) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 128657222615126) (lf 11879702695) (lf 11879702695)) (lf 8781650092566125297862) (lf 136904835899561)) (node (node (lf 118208171532435) (lf 1572997) (lf 118208171532435) (lf 118208171532435)) (lf 106115288703145) (lf 1117015867454570708) (lf 16040960233)) (node (node (lf 1318945) (lf 12483436602) (lf 1318945) (lf 1318945)) (lf 106115691405487) (lf 69825364451415) (lf 745531)) (node (node (lf 1035923583082487942) (lf 126455917625396) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 56630151028807) (lf 15772442787) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 3260687) (lf 1597575) (lf 1597575)) (node (lf 6789194545579406164104) (lf 116560715481146) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12101532530700077006856) (lf 1062975421309026468)) (node (node (lf 1543675923) (lf 3375461) (lf 1543675923) (lf 1543675923)) (node (lf 12953460909) (lf 138553766936676) (lf 12953460909) (lf 12953460909)) (lf 51132995510293) (lf 68726792478821)) (node (node (lf 7969822186296669536392) (lf 1187975) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399648923) (lf 999920078253801626) (lf 1153051262549885104)) (node (node (lf 15235063971) (lf 16644186232) (lf 15235063971) (lf 15235063971)) (lf 141300197744817) (lf 9371954918371161194654) (lf 141304358953199))) (node (node (node (lf 319495) (lf 3375401) (lf 319495) (lf 319495)) (node (lf 129205167022243) (lf 15436611686) (lf 129205167022243) (lf 129205167022243)) (lf 6241755205) (lf 131407143526567)) (node (node (lf 46731190542357) (lf 3375481) (lf 46731190542357) (lf 46731190542357)) (lf 101716973740181) (lf 990910679573102740) (lf 16980484301)) (node (node (lf 4093878293) (lf 14228185172) (lf 4093878293) (lf 4093878293)) (lf 11658900734477227884572) (lf 139103322218715) (lf 206716776947816)) (node (node (lf 99517145063587) (lf 128653061865496) (lf 99517145063587) (lf 99517145063587)) (lf 13624713411) (lf 123710025212065) (lf 70927023841401))) (node (node (node (lf 1679505) (lf 3506487) (lf 1679505) (lf 1679505)) (node (lf 15906250925) (lf 119860995244116) (lf 15906250925) (lf 15906250925)) (lf 7449731143) (lf 66527500738633)) (node (node (lf 7822230220957683957892) (lf 1105925) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1396149973036613654) (lf 9076798002144061472918) (lf 16040911055)) (node (node (lf 4228112407) (lf 16912539772) (lf 4228112407) (lf 4228112407)) (lf 139100905971869) (lf 9298167940976811344028) (lf 1153058410315055288)) (node (node (lf 56627600613411) (lf 136350717116456) (lf 56627600613411) (lf 56627600613411)) (lf 125907840311491) (lf 9445746397716005191840) (lf 141304224751809))) (node (node (node (lf 1433735) (lf 3391829) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 123159932829786) (lf 12819226795) (lf 12819226795)) (lf 12396576851988690042896) (lf 131407546245347)) (node (node (lf 963857191810515078) (lf 14630469637) (lf 963857191810515078) (lf 963857191810515078)) (lf 136901614280873) (lf 1117015867454570648) (lf 17248936169)) (node (node (lf 106113677910173) (lf 1187912) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117023) (lf 140202833862875) (lf 68726792364093)) (node (node (lf 57728185999399) (lf 139650057355316) (lf 57728185999399) (lf 57728185999399)) (lf 118211393151171) (lf 1603340847951945796) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 3195157) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118009301034123400) (lf 125356808634426) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 120410282221763) (lf 1612349146718330950)) (node (node (lf 14161191059) (lf 3539301) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 138553901154406) (lf 12148170915) (lf 12148170915)) (lf 1531274456545656852) (lf 13429788191944845393964)) (node (node (lf 102815008792731) (lf 11275395112) (lf 102815008792731) (lf 102815008792731)) (lf 105015911211163) (lf 53332555817045) (lf 1859795)) (node (node (lf 12013887651) (lf 17046839422) (lf 12013887651) (lf 12013887651)) (lf 106115557105825) (lf 1843297) (lf 141304358887615))) (node (node (node (lf 1368199) (lf 3506473) (lf 1368199) (lf 1368199)) (node (lf 1053944578930204834) (lf 17047224446) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13758980293) (lf 9076870068535266394278)) (node (node (lf 99516071190675) (lf 3473785) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447589) (lf 188022327394326) (lf 9298226494919463764140)) (node (node (lf 12684861595) (lf 14630838362) (lf 12684861595) (lf 12684861595)) (lf 139101174472891) (lf 121510733455517) (lf 1693423836756508728)) (node (node (lf 125906229436579) (lf 98967321215016) (lf 125906229436579) (lf 125906229436579)) (lf 15235342531) (lf 141302345490641) (lf 141304359002361))) (node (node (node (lf 1417373) (lf 3277119) (lf 1417373) (lf 1417373)) (node (lf 8707709976289488486564) (lf 128657088397396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14966989007) (lf 15638257893)) (node (node (lf 30238650343447) (lf 1089553) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136309) (lf 119311441764505) (lf 140203773485287)) (node (node (lf 14966595743) (lf 10201735192) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401632412) (lf 1826911) (lf 1024107)) (node (node (lf 56628540137507) (lf 102266661453876) (lf 56628540137507) (lf 56628540137507)) (lf 1026932878448541828) (lf 15504023779) (lf 17249018081))) (node (node (node (lf 1695919) (lf 3359063) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 136354072559706) (lf 16040583343) (lf 16040583343)) (lf 15101206733) (lf 130307900334251)) (node (node (lf 10330428896601853558792) (lf 15301910628) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 136902151184537) (lf 122610379350227) (lf 17248919785)) (node (node (lf 123708011454623) (lf 14362484822) (lf 123708011454623) (lf 123708011454623)) (lf 1144019871287689390) (lf 123710025162911) (lf 139104127525053)) (node (node (lf 89464347826474012186542088) (lf 14227767350) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 963883583311200390) (lf 13134568226422339960868) (lf 3514795)))) (node (node (node (node (lf 303109) (lf 3473689) (lf 303109) (lf 303109)) (node (lf 102816082665643) (lf 138550948364346) (lf 102816082665643) (lf 102816082665643)) (lf 129206509461699) (lf 13208364209916567142438)) (node (node (lf 12013756563) (lf 3506535) (lf 12013756563) (lf 12013756563)) (node (lf 837768498751226002) (lf 139653681234026) (lf 837768498751226002) (lf 837768498751226002)) (lf 121510599237781) (lf 15906726061)) (node (node (lf 120409073885339) (lf 1105974) (lf 120409073885339) (lf 120409073885339)) (lf 855787295844155546) (lf 68725718605853) (lf 17114800375)) (node (node (lf 29139809902627) (lf 102264782405656) (lf 29139809902627) (lf 29139809902627)) (lf 9445602264933595545776) (lf 53332555735073) (lf 140204310257855))) (node (node (node (lf 684626317392527492) (lf 3375413) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7315234853) (lf 15033172040) (lf 7315234853) (lf 7315234853)) (lf 14832771277) (lf 9076870067985174806694)) (node (node (lf 117110136283283) (lf 3219847) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571348) (lf 135804653084887) (lf 61030076833839)) (node (node (lf 14832378013) (lf 15301927012) (lf 14832378013) (lf 14832378013)) (lf 139100906021037) (lf 139103322218709) (lf 136905775456441)) (node (node (lf 125906229502117) (lf 11274879016) (lf 125906229502117) (lf 125906229502117)) (lf 1613893) (lf 123709890961569) (lf 17249067257))) (node (node (node (lf 253969) (lf 3375433) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 119861129461846) (lf 4228243495) (lf 4228243495)) (lf 16040714443) (lf 15638257833)) (node (node (lf 47832447049751) (lf 12080685108) (lf 47832447049751) (lf 47832447049751)) (lf 31339638497305) (lf 136904298930389) (lf 140203773485231)) (node (node (lf 12819095703) (lf 12080783412) (lf 12819095703) (lf 12819095703)) (lf 69823216705591) (lf 69825498701911) (lf 1040475)) (node (node (lf 127005338443943) (lf 117659824472116) (lf 127005338443943) (lf 127005338443943)) (lf 1630279) (lf 15772475619) (lf 9482770506747171569856))) (node (node (node (lf 270353) (lf 3490135) (lf 270353) (lf 270353)) (node (lf 97318524526761) (lf 126458870415456) (lf 97318524526761) (lf 97318524526761)) (lf 14295916739) (lf 131407411765419)) (node (node (lf 101715631349911) (lf 15704563818) (lf 101715631349911) (lf 101715631349911)) (lf 1116998273120764056) (lf 121510733439131) (lf 17248886993)) (node (node (lf 123708011454617) (lf 15033573472) (lf 123708011454617) (lf 123708011454617)) (lf 1144019321196232862) (lf 140202699612375) (lf 1153060608667254972)) (node (node (lf 101716705222823) (lf 15301640246) (lf 101716705222823) (lf 101716705222823)) (lf 8486466157489704943750) (lf 130307497681093) (lf 3178765))))) (node (node (node (node (node (lf 1597573) (lf 3326221) (lf 1597573) (lf 1597573)) (node (lf 128105521160357) (lf 17046683702) (lf 128105521160357) (lf 128105521160357)) (lf 99135754491495030974873608) (lf 1062977070778040516)) (node (node (lf 1450129) (lf 3440993) (lf 1450129) (lf 1450129)) (node (lf 12953460911) (lf 126459138850916) (lf 12953460911) (lf 12953460911)) (lf 14698569923) (lf 1062978719843958954)) (node (node (lf 119309428007061) (lf 17046741118) (lf 119309428007061) (lf 119309428007061)) (lf 105016045559979) (lf 120410684874907) (lf 1071986469257216176)) (node (node (lf 11208532131) (lf 15704342545) (lf 11208532131) (lf 11208532131)) (lf 106115691389105) (lf 140202699579551) (lf 8523735135))) (node (node (node (lf 1613957) (lf 3391779) (lf 1613957) (lf 1613957)) (node (lf 102816082649251) (lf 14631305306) (lf 102816082649251) (lf 102816082649251)) (lf 5436448837) (lf 135805324288167)) (node (node (lf 46730922074131) (lf 3309935) (lf 46730922074131) (lf 46730922074131)) (lf 11363464596172608667668) (lf 990910679573217428) (lf 16980484325)) (node (node (lf 837756402579759250) (lf 589831) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570810925) (lf 68725718556701) (lf 16577781975)) (node (node (lf 55528894308389) (lf 123155503644696) (lf 55528894308389) (lf 55528894308389)) (lf 1597507) (lf 123710025212121) (lf 1153061708313116862))) (node (node (node (lf 9887797121271134814212) (lf 3359031) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906218155) (lf 16912449608) (lf 15906218155) (lf 15906218155)) (lf 8707854109071898132676) (lf 66527500755017)) (node (node (lf 6641530511650192507012) (lf 3359103) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1396149973103861782) (lf 8191327264458147414166) (lf 16040943823)) (node (node (lf 1302559) (lf 16643981319) (lf 1302559) (lf 1302559)) (lf 139101174472877) (lf 139103053717661) (lf 136904835801273)) (node (node (lf 8412526040113757855876) (lf 125355600674856) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 55531042086981) (lf 141302345441441) (lf 141304358772929))) (node (node (node (lf 1433745) (lf 3211601) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 136353804124246) (lf 12819243183) (lf 12819243183)) (lf 1712209) (lf 16712016041)) (node (node (lf 711652314142883974) (lf 1089608) (lf 711652314142883974) (lf 711652314142883974)) (lf 106115288703129) (lf 1008925627905638552) (lf 17248936173)) (node (node (lf 53328528793625) (lf 1572881) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405471) (lf 69825364418591) (lf 2072701)) (node (node (lf 1035923583015338118) (lf 128654940913716) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 56630687899719) (lf 8634112179769926238370) (lf 3227907)))) (node (node (node (node (lf 1335443) (lf 3293455) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123428) (lf 117660227125306) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1663051) (lf 1062977070777794724)) (node (node (lf 10134659219) (lf 3391845) (lf 10134659219) (lf 10134659219)) (node (lf 12953460905) (lf 139653278580836) (lf 12953460905) (lf 12953460905)) (lf 186923151433796) (lf 59930565189709)) (node (node (lf 7969822190145161576584) (lf 10200743943) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399583387) (lf 990912328639266970) (lf 2023651)) (node (node (lf 11476983971) (lf 16912449553) (lf 11476983971) (lf 11476983971)) (lf 106115557171377) (lf 9371954918371161129118) (lf 141304358953183))) (node (node (node (lf 581639) (lf 3408169) (lf 581639) (lf 581639)) (node (lf 837765199746654370) (lf 15705047146) (lf 837765199746654370) (lf 837765199746654370)) (lf 7315497029) (lf 131407143297191)) (node (node (lf 46732801155093) (lf 3408249) (lf 46732801155093) (lf 46732801155093)) (lf 103915996995749) (lf 1761367) (lf 16980484269)) (node (node (lf 6241361941) (lf 14362001415) (lf 6241361941) (lf 6241361941)) (lf 106115557187765) (lf 123709890977949) (lf 1693423836756508728)) (node (node (lf 125905424130211) (lf 136349643374616) (lf 125905424130211) (lf 125905424130211)) (lf 15235326147) (lf 123710025179345) (lf 70927023841377))) (node (node (node (lf 1286277) (lf 3522871) (lf 1286277) (lf 1286277)) (node (lf 12684992677) (lf 123159530176596) (lf 12684992677) (lf 12684992677)) (lf 7449862223) (lf 66527500738601)) (node (node (lf 7822230220957885309060) (lf 1089543) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1515577) (lf 9076798001593970114710) (lf 16040911023)) (node (node (lf 10805829787) (lf 17046683655) (lf 10805829787) (lf 10805829787)) (lf 7084401006900703232156) (lf 9298167940976811278492) (lf 1121531562716496056)) (node (node (lf 30239724216359) (lf 138549740404776) (lf 30239724216359) (lf 30239724216359)) (lf 125908377182403) (lf 9445746397716005126304) (lf 17249050849))) (node (node (node (lf 1695879) (lf 3473749) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 125358956118106) (lf 16040452267) (lf 16040452267)) (lf 12396644407632502292496) (lf 131407546245323)) (node (node (lf 1253401) (lf 14630821978) (lf 1253401) (lf 1253401)) (lf 136901614280857) (lf 1117015867454554264) (lf 16040927441)) (node (node (lf 123705863954589) (lf 14227767313) (lf 123705863954589) (lf 123705863954589)) (lf 140200551866543) (lf 123710025195679) (lf 14020102025498287898684)) (node (node (lf 89462576903014139050622984) (lf 12482723894) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 127007486173379) (lf 1603340847951945764) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 3375385) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034107016) (lf 126456320278586) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 129206375243971) (lf 1612349146718330918)) (node (node (lf 10403111059) (lf 3359079) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 139653412798566) (lf 12148170899) (lf 12148170899)) (lf 121510599237843) (lf 15906726117)) (node (node (lf 120407194837147) (lf 12080021511) (lf 120407194837147) (lf 120407194837147)) (lf 102816351084699) (lf 68725987057755) (lf 1859763)) (node (node (lf 15235113123) (lf 92369177608216) (lf 15235113123) (lf 15235113123)) (lf 141300197728433) (lf 53332690051153) (lf 141304358756543))) (node (node (node (lf 1630343) (lf 3522857) (lf 1630343) (lf 1630343)) (node (lf 1053944579064422562) (lf 14227767368) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14832738507) (lf 8781695141208057757862)) (node (node (lf 117108257235091) (lf 3506553) (lf 117108257235091) (lf 117108257235091)) (lf 103916265447573) (lf 1540282755446259734) (lf 1957999)) (node (node (lf 14832345243) (lf 15033171975) (lf 14832345243) (lf 14832345243)) (lf 103916399665325) (lf 139103053766861) (lf 141303956300009)) (node (node (lf 99517413531813) (lf 11274731560) (lf 99517413531813) (lf 99517413531813)) (lf 14161633475) (lf 123710025113761) (lf 17249067261))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (node (lf 1433647) (lf 136353669906516) (lf 1433647) (lf 1433647)) (lf 16040730831) (lf 136904835916005)) (node (node (lf 47830836387863) (lf 1187973) (lf 47830836387863) (lf 47830836387863)) (lf 31339772715033) (lf 136904298930391) (lf 131407411994831)) (node (node (lf 10671579287) (lf 11274616849) (lf 10671579287) (lf 10671579287)) (lf 9298010295745849426076) (lf 53332690034775) (lf 1024091)) (node (node (lf 56628540203047) (lf 12886376500) (lf 56628540203047) (lf 56628540203047)) (lf 1026937276495052932) (lf 15772459235) (lf 17249018049))) (node (node (node (lf 927837191354318982) (lf 3408215) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8781505959783715651750) (lf 138553095848026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1008921229322190992) (lf 130307900137643)) (node (node (lf 10330428900450345598984) (lf 15435874309) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136901614182553) (lf 122610379350219) (lf 15906709713)) (node (node (lf 106113677893785) (lf 14630469649) (lf 106113677893785) (lf 106113677893785)) (lf 1144019871287689374) (lf 140202833862863) (lf 140754468831452)) (node (node (lf 89464347826477860678582280) (lf 14362001462) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1035941177349128326) (lf 130307766132963) (lf 3547567)))) (node (node (node (node (lf 565253) (lf 3490073) (lf 565253) (lf 565253)) (node (lf 129204361732267) (lf 139650460008506) (lf 129204361732267) (lf 129204361732267)) (lf 129207314800843) (lf 131407277777123)) (node (node (lf 14161240211) (lf 3539303) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 138555109113976) (lf 1482805) (lf 1482805)) (lf 119311307415701) (lf 139104127639781)) (node (node (lf 102815008776339) (lf 12482723847) (lf 102815008776339) (lf 102815008776339)) (lf 846779546229620890) (lf 53332555767885) (lf 16712130791)) (node (node (lf 55528088969251) (lf 12886147096) (lf 55528088969251) (lf 55528088969251)) (lf 9445602264933595545760) (lf 12987084341976450695248) (lf 140203773386943))) (node (node (node (lf 756683911430455428) (lf 3391797) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7315365933) (lf 15301640264) (lf 7315365933) (lf 7315365933)) (lf 15906513101) (lf 1908841)) (node (node (lf 99516339658901) (lf 3375485) (lf 99516339658901) (lf 99516339658901)) (lf 828761849185206420) (lf 122610110881943) (lf 69826438291503)) (node (node (lf 12684861589) (lf 15435874311) (lf 12684861589) (lf 12684861589)) (lf 139100906021021) (lf 123709890928797) (lf 136905775325369)) (node (node (lf 6641602578041397330052) (lf 116559507521576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55530236715075) (lf 141302345474257) (lf 141304358969569))) (node (node (node (lf 385041) (lf 3408201) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 123159664394326) (lf 7449468967) (lf 7449468967)) (lf 14966972615) (lf 136904835915945)) (node (node (lf 87421443301523) (lf 1089590) (lf 87421443301523) (lf 87421443301523)) (lf 66524279119913) (lf 123709622493337) (lf 140203773452495)) (node (node (lf 14966579351) (lf 442385) (lf 14966579351) (lf 14966579351)) (lf 69823216672815) (lf 53332690001951) (lf 1040443)) (node (node (lf 127005338427555) (lf 119858847760436) (lf 127005338427555) (lf 127005338427555)) (lf 47833655337027) (lf 15504007363) (lf 3162371))) (node (node (node (lf 401425) (lf 3539287) (lf 401425) (lf 401425)) (node (lf 106114751783085) (lf 128657893703776) (lf 106114751783085) (lf 106114751783085)) (lf 14295916691) (lf 129207851638955)) (node (node (lf 119309428007063) (lf 16644087928) (lf 119309428007063) (lf 119309428007063)) (lf 1116994424494424216) (lf 121510733373595) (lf 17248886961)) (node (node (lf 7084274890716363292816) (lf 15301640209) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691421881) (lf 122610245099679) (lf 139104060407996)) (node (node (lf 128105521160359) (lf 15435874358) (lf 128105521160359) (lf 128105521160359)) (lf 40136939708425) (lf 130307766132933) (lf 3195149))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c59387110f1a1424595c4390eed2ca638c830d0a152c9e3388a7f0eb62a143aa8b1d15052c7e3388a7f0eaa2a0c19e8ac1963619c453f875515822a0a58dc67114fe1d6c542875515061d84536897d127223c429b853900b60cf458d8713163e2c8c5938b210f492c9e58084f9164b087418e4b2386e20dbc03b4b218ce229fc3aa8a830eb61edc5424b1f96360a6c49c88f10532005438c87130ce229fc3b08a6d0eaa2a0c3ad8a850b02106c2888313163b1edc3d24b1b8ce229fc3aa8a830ec229b429b897d11e214e402d833d0eb62a1458d8319048e2b8a58dc67114fe1d54541876114da14dc4be88f10a72016c19e875b150a24e41b8836f00ee2c0458d87910d5e1de258dc75515061d6c5428b198f6e2c5e36887a0962b223c589c8c3115d2c3e06e80db15ad2c2e1628617160f212c56cc8a911352b5e0ea81d70fc71f8c000477d83361832338c6710efa2a1256ac72506e2161c3d44671960e2a0c3388ad5045608b4112897d127223c43ae8ad914da108420f841915ae005403b805b024a0a6c29c8b088efb2c1c5418ad50ce219dc112897d11e21df419f805b086e2b723becb0715062b54338867716161edc3be4b0b960e2a0c56a86710cfa19dc115822512fa24e4478843700b604dc5858b0f06e201dc22d8b118f6e1e82587cad50ce219dc5838a83044a25f4478843700b604dc585867d161b1edc3d14b078ce22b54115822d044a25f449c88f10ea61d5c5428a6d0842107c20c8ad7002a01dc02d8b07024a0a6c1b8814306352c2e38987790f220c6a584c31b02c2142a583c67115aa08ac116897d127223c43a98757150a29b42108b01002a2c0e092850a8ceb0d9c18d467195aa08b449c88f10ce21c5456b8a6d0eae2a0c33a8b02960b1fcc4484af981b20b1a578c3c5091d2bb60e982c495cb12cc248880b95e221d233ac8f112722b54116867115ae19d2338cad5045608944be893911e219c44058a850ea61d745418a6d0246049408e8077159e1a8c02d86810a6e118c284480b8ce22b54115822512fa24e44788ae515061d5c5368123024a0474580880b159e016c2848ae7888a1a02572cae715da19c456a897d11e204dc18a86a315f119c6338851114da1d5c541869915ce19c42888a6d0eba2a143ab8ae3150519d6536875d0d8a2a12338cae715aa08ac116822515ca29b43ae8757150a2a0c33a867116071a6434046718ce21e4c3bc46758e2e19d43bc879706352bfe18d87130f452b964be893911e2143c5808a850ea62a0c572853900b52b9e56a822b045a25f449c88f1061e2b9c5428aff15061d5c5368ad70a222c062c1858100ed2bfe5738a8515aa0c1c4be88f115de2be257ec7ef107e0a8a57dc7230bba1c6a57cc7b70d8a2bde3d18af58e1e1a02579c48f15e31fe44354acb800206a45654ae795aa0c3c116822512fa24e447887530eba2a0c536833f00b62b9629b850f15af1224243801495ab25f44788ad515ae1c5438b831f15ca2b9c54287530eba2a0c536833f067a143c575c53700b52b9e5728ad515ae1c5c18f83210e2a25f449c88f106e20dbc40580770d0a2bbc541875714da16042884ae595aa2b5c38b831f064225f449c88f115b22a141b8836f00ee104c20f8ae495af2b544be893911e22b5c5428af110161a24575831f063a0a6414d8ae700292bae49c897d15ae2a14578880b0d121a0c56a88f115de2bac541875714da107c03b836f15b60c82578cad7150a2b544be893911e20dc418e83210e320a6414d801515d61a1c5778a830eae29b42c1851095df0cfc3514aeb92fa23c4210841715cb29b43ab8a83067e0cf402d4ad795aa25f449c88f10ea61d745418a6d15ae108456c831f15b70a6414d801495b31d4c541833f15b52b5e34386a3067e14e418f87190a1d2b564be893911e22b5c09a8ad5024604945678adf10162a143a98adb15061a8c56c4adf8d061a24129843900b52b5656b813512fa23c45368adf0eae2b5256bc97d11e22b5c092811914da1d743ab8a8515061a8c571c7b70ef12b5e4be893911e22b3c5758123023a2b5c00a829906322b8c34186890d46107c54180770ea62b92575caeb025204dc536875715062bb634c877e95d729b43ab8a830eba2a144788939159e25f408a86a315c12b5e4be893911e2048c08e8ad108421a8c3448a830ea62b5a574c27103312b9e4be89390842107453680770eba2b961b78a8495c705644be893911e209d403b86db08ba2a1456c87530eba2a0c536811d0d452b7e536875715062b644be88f1026a0cf402d843715bd2b86362868295bf29b43ab8a830eba2a1456ec7b70eed2b6e4be88f10ea61d745418a6d067a106402d4ad992fa24e447886870d0a178c2f28015024a047c536875d15af2a14405c6dd0db601da3ffc80b0fcb011c3f287fe95ab1a8c5414ad38fbe0002568c5e308421a1a567c5e30bca0052566c0011597011c3ef88bb0ff92b261628ac7915a2b16464884695871abc02d4ac18eb61a945424abf8d5a016a55ec8970c291a963db877a8d471a94351805a9577107c2c0850895730a4c197831a8fc7018c3f188bd10152ade4058062956b0ebc1d686809567120c24280149563076c31c4aaf818612a2556c0c3057d2aae4f88aa985aa275a553c1270006016a552c023012204cc093806500b5) (q (ReplayFast.packedGroup 6 0x1c22667c7fd008d333604480870c7e1c32665c089010e1a2c38686cb0c7e332630a8984998f1f441d04cc585aa2582661c2e10e6133061b483a0997f02bc2484cbd8c9a32ee1e285ec997322bc3964cb78fb625a265acb990bd932ce4b68cb18c8e2d444c24ad38fc22b4a657c3e7096132b63998cab85b62582654c3a512d1329665288b6994f1a2c3864c79810e31e2652cb9b09211fc616788c50fe222c43984ca3815e0a8a650c3c5193f17b464ecb97091d2f6e2408bda99372e342f74353875a10d41ec435186a601541a84c9988f6142a5e7c7d1192e2e7c3568bce992f1dec3bc85471821304e23a8c12992b02640734b9f86922e7a649c43f0876181a648c6cf03be18d2647c5410d621dda646cb2b0845322e3d087a506da2c6a629c3f318a53226222805b0a861ad2643c44107a5321651e84d71471320e22083d899031b3c3854c7f810a02244ba897d09ae174263ecc7d0da21b2c03b89151282192c4944c7d92b225b432586cb130931ee0198037099e24c263cc04b009a022435a870c98ef29243288a8e98df31ac35886b318dd31d631f8025004e239c325865111f223d4639c5d50c1531c663586af0d5a31be575805b18db0d243bd4c6b8eee1de41a38aea98d30b7401c80f898cf319c52086511391319e321864513792bae29c8aea98cb1174228870a98c70d1415e4c618d9618ca5dcc4d517712c4e589873296631b3c598483383ea20cc3f98b7698bf05f45d747f7908a1fdc3974ac3827a11145614c5d851e0e7262dcb150e593166134870298af0a2410b4c5591962fb4396486191522182629c6cd0c652eb65d6883e98a3197431a4c4f8d9618d2626cb8f115d312e127805a98930bbc3a64c4785de1d2a5b2cb650c2931165c7849498871fe4620c875096130fe3fc88970c3530f63628ac090f322cc43c4c3b901612c261cc8c910e930de5a1888c986b20344528854986706ec331860898631abc1a58778957f0d341a58abe985f0f9c30a4c2d8bae1c6a615c2e5179530a61728bae8fef1fdc45c4bd7803e006c5eb4bcd85260cbc15d481185ca2f323f6c0630fda2042613c89711922172612c7170d05308e41681f498430eac1fb4c1f824a0c8260ec6a900b5306e1a2877a906f1fdc41b4c198d2e1c1a418c8b31061305e5cc8b3e982b007c00e85f098271aa43864c118d5a2b0a5b2cb651139303e1f3861a981b2fdc4174c0b8b0a302636f87a0980f1f5c5fd4ba38f462e8c3d24c0584e201da601c5730f492146428832c98030ba43a64bff918620fa5fec6470e652fee333874a97f3217c5fbc8c3111d2fd6562882c97e722dc5f8c88b103d2fbe3908b3a97db1fc44584beb82c20dea5f4c4810afa142a5f3c33b06352f9636884730e112f8e2bb8b1897c32b6430b4bdf908207d45eec7f310652f6e2bd841f0a212f66359805a97671c945d94bd78a4212525eac65f17a70bcc3a54bd18d961e8a5e7c5450eed2f36147839a97970a3c1d14bc9915e230646188c0978f1f643a44bc589a61d325e1c72109ae1efc2b985d109921334241845307ed2f0600f801b09252efe3ea874c977b196c3a44bbb85d21d2a5dcc47909952ede562883c96b70bcc3338b5a976b0da455c4bb388f213442b984c896e72dcc4194bb186761de25d7c28f07492ea623d8ba8975b1fbc4578730975710842884ba98a52142a5d3c7f710892de61798b78974b1b2c3d04ba38b0e1b4c03b4ba18d4e1c325cfc34700b52e7645788c3107e0a925cdc7f510e12e662498b97912222a44374b9590e22e4e44588429723217c5c7c8c310d92d6e3908b5a971b2c144204b8b8a7a128a5c4c2e5170f06ec1074b859192231a5c1c28f041d2e0630a8b7f968622b25becb150e652dee2be84ce96f30a3c10a4b77916a1cd25bac86116e722a445a4b718cc21d2a5b7c6a70ef12db63dd877696af2d5c4194b6b8f560e925b4c6570e912d9e45b8b6588122d8e3fa886296c31a7c3bc4b5f8f921d22227c3eb0962113c30a4b5d85d22d6e3eb874a96b321845abc7f316ab22d43994b538ff222b43994b518d961c2a5a7c733169b2c4c41f4b4b868a0e925a4c32505412d1e3d6872e968b0b440e982a50c3620f45a1c8c9112d2d06220805a967f0f142f84b3d8e3a1efc271874c965710dc5954b3b88f2134c2644b398c16182422186ab00b52cde305860908860f4a58dc46116352cd6370846100ed2cce116868896631b3403b4b2f8d861a22596c86d111e124c2f880a303360b02590c71f0e352c6e13a807695831c743de87a08f1b178400a46a58872091c02d46718ce229fc3aa875b15062a1458d86a515821e3458d867114fe1d6c542875515061d84536897d127223c419f833d00b62c84285850d0e22104459187a8964319c453f875515062b043c6875b150a0c2458fc7b70f4d2b063388a7f0ec229b458f811d12fa2c6c3aa8a8311e22b0419e805b16421ab43bb4b27844e0c8258fc67114fe1d54541875b150a23c44be876114da2c6c3c6893916020dbc3db8aff0f461ddc19f833d0e22016c21c850e8f2b2324416478d8ce229fc3ad8a850f1a24e44be876114da1b4c580478d963619c453f875b150a1d54541876114da25f449c878d0f2a2c8c22e850d06121dea3c6cb1b0ce229fc3ad8a850eaa2a0c3b08a6d12fa23c458f8ac1067e) (ReplayFast.packedGroup 6 0x34643a5871f0e3a26144ca8d2187ce347e35c86149a330c8c05182cf056e0a9c4ae4d178ca2190c4ac89850e3e2f544b44ccd89ba25b44b883c506032e642f940a792d20c044c680a705e60ba44ac81a712b9029e180898d033633344ac81a712ba2f34053863f1a2d029e0cd8301131a33344ac81a712ba2f340538d178fae341e043808500ce01943a583a30e3a0df2053c19b060226346668959034e25742f48087010a01340258741074a0d1435a865b060226343a08959014e1fbc44c8089010e26143848d058d6e185c67fc1d312c1333604380830cce085a180c0a70fde22bc44c8849060225a2596c6410e590c060cd8301165a256404380850106333416787330e62258431f86410f5608444c281c916a20b144ca8cfd86b60d7467bc3a1066a2592666c087010a020c10b863f0e661cb43d583a5068a33144ae4b6b8d72185a596c087010a069c327895d068a1ccc39682cf16d50c060cd85e9009a012c35a808701060c044ac8b2d0c7e333410b87ab059e1cc2596c089010e020c399872d059e1eac10682170392197438489850ffb1adc30b43018c9e07ae399814985b22582053c989029225640d3895d014e347c4b440a78292256405381a712ba07ac68c895483d705244ac81a712ba066c4c48d2119fa2634180814912b2193c05382cf0e6622dc3fa881f014607ac347c0d912c10f0e1e185ec83d70b3c07a803912d9029e0538cfd131a0c04257814912b2193c0d3895d03361a3c4aa82e30e6622b445b87f90fea211c40f87fd0586028c4b080d9059207ac07a47fd829225640d3895d0fc3334c28d47df8f9e1dda347c0850106019448680c3057e042414b80ec8a3733ec4c440a7829225640d3895d10da066c4c48971014e33b468340a7931221b40a48959034a067c0d3895d19fa223c4c6864f12e21a3c67b819b1212234c03c8069009a012446b8d05132233fc4aa80a70a26345c1608b2d01920f04008808b012a024400084250fbe1f843fe80470a36143c4bc40a78d1e123c24883c1014d345e4c4888f029225640d3895d19fa26346828cd31321341668b897099ff041c67f82c0860305244ac81a712ba25d468283011a330b9c4b4430192ea341467e898d029225640cf81a5034e223c0cd89891a3225c418089911a2f1a3468b4d238f9e1e02180c88f19fa05244ac819b034e06940cf89751a0a34644b8895d10da25b41e2848f0a26348c1a283009a471dec3e883009a3325544ba8959131a2574180864f09a225f44b6803908f2262468f8d23093e12743aa89911a3217b43458d258fa21e0268cc3c3077e3462691c9891a4333dc1604d1f868a33ea68ec1d30c353466167890911a601e425580a3056e346c39a88b70fea207c07c8d1902d22b3268dc7ab0ef5346616780f501a62582682c9891a0a33ea68bccbd12d93456290897c9a2725b4688ccbd12e134160a48959034e2574436819b1a0a255426a896d12e20f1468880a30925344666982c29a1f2b1c1634d05829225640d3895d0336341466982c3093a338c3bd4d0581de069c4ae819b19a63412684c295052e0052347c68f078e17b2682c04911ae0aec1618297019133f60a48959034e2574447886d033633f468289891a0e25c44b686511a11343632d87c90e95342e42388c9102d34264c485ed0d161a344c88cf9093a33dc15f4d0799ee124c05182be9a0b1d143a38ca70bda340e328896c994f02240438ca699fb33f44b640a79212234c03c80a7015a2b3267ec14912b2069c4ae819b078a25c467e8d0185d225a267ec5e9131201340258cfd19ee1ad415d8cff867633d267ec98919ee0afc24e8cf919f71d544c84cf98f921dda67bc29319eb1d8c4b24cf385e625a2678c4d312da0f144b84cef8c9a25b2674c089010e1a2c346870d0fa226423ffc7ff00c505260a489850cba33a2676c3c512d933ae06c84b499d317a4673ccdf19cb33844ca4ce38fa225a2670c75b1311337e0448087009a012c3658b5119bb1ad43834cdb81b20b220a4c98902922ab466cc75b1329335e4ca8aad8f8a25a22f5c2ed042d05264c4861902921a2c34685eb13222ab43bb4cd592ba334e1a28968955b21b455685330ec225e2556c513091e25c230cc64312d90f96057849282931844447819b010e020c2f6896d078a25c430c898d02920b3c10682cf00ce24344b081e705aa0b6c0c8895d155a25520a4c989033625b41e289710c32263404380830e6622b43fc8847112e052410681c90c2e186c35b86b907ce334c4ca41499312066c4b683c512e218644c68733116e1fd440f88ad0ff2225c43a8847077e17a40448087009a012c0a486b70d721c244ca86b507ca186c1f38cd392ea1c943d1835b058a25821f2c6bb03362584669835b07ca0bc44aa8cd5058d334e30986b9132a1aec35b890911a601e466987a70e4a15544ba8b0f096d0f96033806506b60dcc1f2895d06760a4c3bd849d05810f964b0890911a601e414f82fd058e135458789748293185430b83e707fe0f944ba84d512aa258466a814912ba0b944b44cd59212234c03c80d301aa2b5a0a4c90911a601e416380f701ea05240528ad68c330224043808309a61384333897512aa1c2c108821707ce1adc0e482cf0c32258444d80d90fe6212c1644cd38d6e2c325a8c089010e1edc5a84cd18dc6))) (q (ReplayFast.packedGroup 6 0x187e3dd871b15f617544c48cdf0c3e1e8c67ac36919e91fce31f87f29acf074c4ac4d5b87ce0f1468dc4b11016123a572c7b50c7e19143a589591a960bdc1768d1b12aa02bc4ae478d921a235c2ef878c8b57169c2d589688fdf18fc385870d0d961a9c4c28641130116ae6b685ab12e225d46ad898d15ca1554289804d00921fbc4aa8cd11ade15b465585510e66359c31f8089010e02141a283a10f3e1c2a6b7c06900ca26542c9852d13221eb46964d6d8b5625c44ba8d5b131a2b942aa851300d2019402680490b22154c4b487ef12aa32ac6b68cd199a222b26b6c089010e0214399863f0e161c343cf877507411fbe0428083021e042c17882cf0146256424887ef10d916ae0348065009a01242d585910aa635a63dd89689ab701a4032804d0092356c2d585910f6a154a6adc97101062b940428d69021e25543a689750aaa144c043808500ce0194389871d12c2355c43a87f910d612440578d5b12ba25a41d18d6b865e0df26b4c97512e215542898d691aaa255261dcc3b092135a66808d679a9e25726b1cd0112b9353e057849119a221aa572c0d112e225d42aa8513010a020c6a7895d1ac626342598ae510ea028c05787f912aa22b408882cf0e6625b432989591acb0bc44b44d6392e2144c2aa8d4f12ba03444ba8d6312aa02bc5724d63810a020c032890d01da023c0888d5585ea25a26a7c085010601944868d4f1aaa263407582ef022135560688975010a020c032890d096621d43fc88ad01d6044416782eb0e662564329896c9a9f03444ba80a315c91fd64ba851300d20194486804d009213d42a885930a961ee42d38d4f1aaa1fd2654cc3911591fd64b8871119520b3c04280830fea255408580a31aa6124462482eb10da26344ac87ef8fde22bc4b68d618ca61cca3facca9010e02146ae82cf0aaa0d6c665887d0fea21346afcaf912c135761d089689953021c0428ca89ab7028c05782bd12b9353e27a804d0092152c2d3855112f225c44ba85550a26353c4aa8ccb10ea1fe44358d5b197e25726adc33b1ab31d944b24d5781b212ca6a7c971010a020c032890d1a9e354c6ab4d4f92ea02140418065121a353c6abc10b1aab026c0764d4f810a020c0518491056e21ac08787f901a2353a6a9c04911ae02540664d518ff2353e43a84b29a8335041514d4d86760dca6a5c089010e1b1434c8708999b262405387f319a617bc44687f9112e33942f48089010e1ef466f870b130a1adc30a8ca787ce25b23f9c0a713121fcc4ca8ca712da17bc44687f9112e33326a4c56d0b9d1fce0538d4912da2cfc3f989709a9322343fc865b12da350c4c24d478d6e18526a0cc391079346e4b68989014e346c4b88d410fe713744be84e112aa029c3f989950aba329c2f78d45911a33463fc887519971a3c2594ca793120224043806900ce1a2c66987410cb633423f9c4dd12fa329c05389890112021c38e87bd0e96196c4c283e71a861fe444685ef0d161a3438489910d6e2b746658533113625e43f9855710f612c26a1c3e70f7a1c7443a8897096218542aa86b70f41329e2f480a71312022404387450e8e329c38585ef0d6e22343fc88970eb6265466f8d329a8318fc3218651130a2564679871f1a6a1d2a669c68d19a5346e1e2849310de1fcc44885f3167e1a3431f8cd39a362642180c0a71312028c18089550eaa26446a0897119a625b41e2849310de1fcc44885f3167e18fc68dc7c9194d334e4c68989014e0c044aa8d4112e2028c3aa899112da19341e28b3f111e22443f787f3115e21bc24a85131a761cb44ae8cd31a3535063aa899109c2030c24e898d12ba25b43268d3b115e1fbc44785ef0d1634fe56e8cd89a7b338c3844d3b998a1cca180c3010a3534e669a870c9a6f0bb43a54d358fae25a2699cc2f130934c645787329a571d544c447e198b617ba180c7e10f6e0c02690cb150bdd0c0607783011312019c025804911ae1dec24e80cf0192003c14b809104620c7c67a4ccd8c7e196c69089848fc3029c3f08ce306023334695877b1a5f01340248d2e9a57029c07783010fc2338c66680a300d20194026804911ae1dec289849d12e2032400880950122109428885911a56263467885f3172e1252695c97d132a1ec46954ccd999a25e468bc52d0ef53336044808500d201942788ccd093a13442c985ce999b028c666898d12e2345c4b64d2f893a152a695cd2b111e1fbc4578d2d99561cc2695c7e1014e34aa3f0c9890d1a264467187e099d3109428847e186021a2c4c4868d0ef22642180c9890fc21a344c88cd306012dee3928b7a86031f84180898d0646028c053895d05c20a9c41f87ef115e1ccc4c4863f19d225a23f0c301131a0c8c05180a70fc2257417082a710821fcc4488d2b99de17ba694c087010618fc327821712b1345e65e83c517310c0607780a3014e012446b8d1712ea1c842698cf112e2033c06482b1001e004404a83010bd2262404480870d161a344c887c90e1a196c6944d1781de17a404480870092235c28d8d170d161f243868cf90e76196c24e80cf01920ac40078011012a34a62f3871a9a4f10942874d178a361f2468b4d198dc61c2a68bc0a71a2e18fc2f7888d0ff2225c4b68d190cb6261268cc63f07ce186c3338cff12b1345e4b680a71312345c2f7888d11221fe43f988971082) (q (ReplayFast.packedGroup 6 0x182a438c87117260a8a66accab0112021c353870d0ef218fc6bd8cd49b9b1c943d04dcb8d4e022404387089abf19341e28b13891e2c4c4364d4f8fea0b1a554caa9131a0134024849709ba1544271895512e225e42dd85131abe26542b28d4f12ba37244b44d5f892e2aa44c684e312aa013402484dd0aa225c42dd84e90a261c743d2835b12d225846e4895d05a6357a6e4c087010a0ba45a54d5f81b202bc24882c719932b144354aa992f2125c2dd8049009a2aa42b28995199216ac2a84ba58e462e92699ccab010e02146bd873312ba22b41a288c90742211c6af4cc992f22aa42b28995092e16ec2748089010e137c29e896d12aa33246998cb18c7e32c2699c733116a22b445488c91136211c6af87a70d6e1b2c6994d5f86b6357a6e3c0d91b870f9c25a4dbf97021cb2554c979155236fa6b6c6550c0d34be6628cb39ada2572554c4970b7602240438d2f155218fc6594d2f892e16ec662895d1ada332624b8049009a154426f8ba199562552554c4970092013439988ad119221d4554855109be2d42554c733115a232443a84b10b7613a4554896c96a3332c4aa4aa987ce2e8224bc97909d202140418049009a25f42a5854f1a5e2aa424b810909aa1384167897512da26342ab875d132a2d4439988ad119221d425883e70f6e2e865d089850e461e8224bc97d155213a424b898d09a625d42ab8dbf09a625d44b687b50e3a1e845d0c6b70112021c365898507ce12c443d88a91136185431f86431741125e4aa849712fa13a43ae899519921eac65587ef0e6622d445688a91192226c42388751b861c944b089751b8b155c6ab4dc38f421e944b086b70d960d6c4c2861507ba0b1c26780d912e91fbe04480870fdd33263ae899512aa125c4be84e90f6e370c45a88a9113637144ba872512da133c3d08b5107ba1adc3658cc89b8b22b446488750aae332a6e1c72b12da13b45a88be70e693706031880d114a20940b54aa9955236fe3ae89949b7b1adc3844dbb992a1c6a6acc33512d12aa65548d589b472d4c4234be79b4625825a8c63f0c8e2d444c24aa981a213a4043808500ca24346d78aad0f4a1c4c38e87230e4a26344b0898512ea03ac076855701fe025c259896d07462f9c43a864715522d4a563cac70e61222644588889b5f0da44b44d9f802204946744bc997921dba463c0d1058d22fe042808305de13846d04885910a16823f8c7990d0113a66cf8aad09d236bc6cf88c712ea144c3f88968910b30e444247f98c7e1cb23f8c9911b6e25844c88087010a0e8c1d082cf064636ec45f87f10ff22634423871d05e60bd43d1895912aa1b2c06c898503a60b226ddc089010e1dbc3aa868b0f2b2624362870889d336bc4c884e90f2a26343d9897d0a521d5c4bc4db98c7e1cca3cac7ab1b5e26446cf8087010a1e544b483a31b6f0da46dac75912c91e566cf871d0f5636bc4c88089010e1e543a38db38e1636c63628d2a9b5f231c274806900ca14cc29e858a8f2b1eac3a4863f059e367c4b482f318020bd432d866112c225644ae8955130a25b44c081d30072069c3ca81f4978b1c845e24dad80ca243407d808f01cd36ae149831a918f231c6cfcd9f1b5326446d3c753132936961ad83230735368e0428083059e0b5416d895d12aa13546d0c0c30221367e274806900ca14cc29e858e9b3b0d6c16247958f2a365a6cdc35b0f4536661ee8d469b07028c6c14d97908e225c162861706b61adc3d148319062221a6cac0bd0581360e1de84a89adf35bc38d4cf7834e17ba463c57d12f2012402685730a9e1edc2d5cd4b0ec22622274c04d009213a42d585730afa152a2d5c5ab09d225c42aa89951b0625f467286991b1618fc46387ab0f6226344b487210cce19843bc896d12b22604191834512ba35fc16782dd0e9a136c4aa48c79b1618fc34c8089010e338c38486b712d233dc46387f9111a22b4396898d0cce19843bc896d12b226041a283c512ba069c2f84cf7810e02143c5835b0ebe33da6c9c4db1891362e34c8089010e362a6c8c089010e1c2c3b887069b1f022404387c91b1b196c3854d8b99c61c326c4c68b0bd9361e05782a49b0b074c30b4d83932a13a42b4875d12f1360633089809aff069c1508b8d167d35f634c86e297432e844c04d7b815e35d665287329ae717743404d6d810e02141678b4b12d116ae274804d0092154c2b4855089d301a403284e90b561642274c04d009213a42a9856d0aa113a62d58d6d09d21c7427244e980ca01a42d5858b09ee35b42aa84e909ca25c4289808501060194486804911ae1ed46b98d75001e0a5406680ed1af304242734d758f6a1d2c4ba85130cc226043f98d750daa35c44c24d758e2e019c02587a30d120c441174d738e2e25c44ba8067121a1d1c2738c4705ee25b467a8d7303c235d44c08d778d4e18226bacd5b078a2614247863910d60f746214d7392da1c5c4ba897100d2243446b801303220fd459b86391302356c4c24cf58096235c0c581be8feb21f430fc88b109913a63fa871b00ca01a42d5858b09f235b40438085121a235c4b487bb0c3e35cc2ec85db0bae00544c48d7509d233d408380ff014135d6032890d0092235c6ba82f505d203ac06780a09aeb1eec043808519eb33d41d14d73930a25c44ba85550a2626046b8cd5b12d935be00780110bcd) (ReplayFast.packedGroup 6 0x25c404280831a861eac4b48d3312aa21b46538adb01a212d2436c87710ea230c464886d115a12446ea873295b70214041810b021e028c17382f112c2257456d89589a871904484807911a62cb46e888b5115a0f0445488c9194e226c43a844f0c3612d45878960988322b44648ca7188134f6189812696bf2d4c2584b07960e0b12579c7b50e3a1e8228dc4971a7a14cc4b8851b130a03fc6af87c913022d7c38e8d4b15e62b946664b5f892e34f429989711abe260407f852d12fa146c4c28513132a15746b84af3892e34f429989711abe260407f851b130a144c38e8b5f0c7e25b41e28af31a85357638e87bd0e9134f627489910ea626546d88ac08c3318644c24d098d2e34aa55ec4fb0e35218e4648abc8a37146c431865b1b15306646b890d1a11218e431865b0a36177424b871f01fe13a4024804d0aa611ec38d8c190bba12bc486806907ea332636186329833177421085111bea0c5c5974acf8112021c3618c1891972ab43d048638a36196c04480870d861f5438547f38daa1e8228dc65b0a3518ae5cb85ec8a37146c38f8d350e91146e28d80ff0c56357c673462b8cae1fcc4c040ff892e13a4032890d12ea120407f898d0e42218c26d862b099e36ec4ba84e901fe263424b862b10c63574274849712ea120446580ff131a1c8431584cf1a7a261438b80d110c625b426d89550a6625c446b890d0a262b3c2eb8097011e26044b0851119e2190c6b48673193a2cfc0cd8d9112ba02bc16982c7199212526c8c0ff131a218c4658089010e0b0415f87730e8e1c326aec4810e42133c26d8065121a01a40268e009a7b01a4026878d0bba37fa315c97501fe26344658721121a01a469e83b50c5534f607f898d092e25d4390848109d21c6c69e85111bea0c4c18680ff131a232c04380850f92357269ec975119603fc4c68721121a01a41d8862b8c560fda40dc8b31035218e274849712ea120407f898d0e42232c2998971099213141ee8d3d12d1187e30f88629a7b2584032890d00d201343e68dc90e9a1d244ae82f505e618fc4aa80e7192a25640578dff0e36175c2ee8981130a2b6e0d38b449197232c07f898d12ea012402684d309ae154a465c991119634f46da849701fe263427489750e42120426484c5010e021446b890d15b60ec41d5851109520c341898dad073625a269ec49701fe263427489750e42120426488cb098a24340348d3d01c21c6c3c683b507ed35f63eb8bbc9a7b1c8424084c900ca235c4868069009a039c04784a90e42120426480110e3637fc2eb83d49a1f1f5c6004cb38cfe1442465c4e901fe26340448085009201346ed855281ff25d407f88ca96970224043868b0e121c34361865513121a344c048c786b6231a465cdeb1b51213e3a989908ac71ae46c240ff92ea37ac07f872712c225a42b0c995092e14b44be87b10a6625c42d58731116222cc46588b51152226c45788c310da2614484807911a6144c3e88cfd1afa3784427863f0f16158c2b086150c2e124424783a9011a2b5a2d5c087010a2d2a07fc4970a5a25f44ba8deb132a12042748087010a25842d584c5099e034407f8cb316970b3c16a896912ba1f445a54cb38f62343c398484f932a125c296897d0f6235f431f872d115a232442382c705aa32ca3b8c859109d16ae6f5862b092e14b44be89950ee21adc2d5898507ba1ec431f8dbe8ee326141ee84970a5a25f43d88d910c7e1cb445a88a9113634f43b88de10c2934f604480871a7918ae24b848109d2019c02588d7121a01a402683f10c561c6c56d8df50a22109434c86c30d060654117462b8c4218ac6c84deb892e12042748dfb0f6e1fbc5d2898512d2373435b872512c234bc39988b5115a22a4464889b108e18546f583dd1bfb03442674dfb932237f44be87b31bf537f63928497090213a4044808500ca2434034804d0f8617446e684d90d6e1b2c362896d12aa26143238cad116a22a444d861507ba38042674dfb8e4a125c24084e900ca01244868069009a154c6fe872d116a22a444d8dfb0d6e1b2c36289850c2a0f7455484cf09aa38060738dff8022025c6744dfb89d237ea6fecc7f130a13a43658dfb955a37326fcc67f063d37b633f83209ad31c5c24b80670096235c486835b1ad226541ae896512d20cd418d8319024a065c56782309ad30d6c2748d690f4903fe1ad8961010e02141ae896512d20cd41cd80ff1bd937de0dd820c9beb01940248df3813a049a6f8c8d7121a342438d4def85e20e6a6f6c065121a039c64a8097063537ae3dd87a51a5e0d6c1634ba58f6e2e926f4c3e71bcf12c430a8b5395b221ea44bc61516a6225a2d5cce31af9125e2d58ce3092d16ae24b89790eba16ac4ca4de587ee004400983b51bc70a7438d4de18112021c35b86b90e121a644c44d7d8112021c03380691b2235f43864dd38c7e199c6e94ddf99fa25825dec71f177933f6043808519f9375e0858954892f13a424b8049009a375a6eec1d3007207d26edc7d50ba1376632b86349baf0224042854f196e17426eac0a3059e04426e9cd670c2d37463968dcf989a123a6bdc7250989357e3538089010e1f2466ac6610e1931fe323896c955311e4262449789d201240268513092e16542dd8aa912ea31fc26884d9131a25c42a8896d12aa32ac6af8cd513012e4e2ea81bb0cb2)))) (q (q (ReplayFast.packedGroup 6 0x31ec6338e01193e2fa45298a4117f226aa64fc9f513e6266c5fcc3c5007217b45fc840898f727f45438a3f138e192c5f4c1d3160e1852448c7211c2e32143de84af0afa12043d287a1187a31ec369807702b205742858511099e14dc5f4484599e21c8470b87bd190a12bc14f88450afa12043d287a118f62c8c369807702ba362a422c29f19e21ef43908c9f1122383c005800d11a224f433086a70e961d243bb8ae309a6135c0a18c87108a0cf42a58c7d087a06fc101870c9c1f1c8470b8c850f7a2e8c6788c9f11221c8470b8c851646211457186a71c1d33c63908e17190a1ef43658ba5177a196c3d18587097618ec602c0351809327e3908e17190a1ef434c86c515c61e8c678830716461a140068c8c91231c8470b87bd190a22442698e031c260cd470d8925160122463908e170f7a3214448868b15c6327c42248918e42385c3de8c851122327e64f8e1b8da638661b787a2993f385458048918e421ef442288910ef6199c289874b05e6327a70bc5851631327e5118c9f1442190c5164c9f993e38461e28a209123384c26987bd108a2b8c35386990d161dec2898c850e4222443658ba50cb61e8c25d86330c76178401a827103c122466338e111c321e9458c8e1718ce0db44484e118da638443d14e198b0e161470bc0771c2b24d43b089449c271ef44228ae30d4e1a64345877b0a26321439087490c7e199c3728dcd0f4615f42c285871c06384403b8929122a24f4699892c9c230dac4488a2a9c0711e464b8aa78046009c25448919c02069c2f78891115221bc5118af11441211667886d30da21b1464287bd0e4212bc4228aa70afa120429b87a518f601dc0ac815d0a22133c5f4c3b108492a9e42281430f7a321467886d10da61b2c5538059068e249439080770b0e1e940a9815d17862cec2a54aa7908a1dd40a1851317d233c436986d10d960a7c642834f154e161c03b800b11a225044948915037e2e7c5e7864b088224b463e893d1a67069c1e28ada98fb19843074aa78e421ef464286d10da60c8c3d2837f06da1d343a5807718fa134c3308929123a2454496893d05a235fa422c7210f7a321467884af15ba094c35386ad0dca1d2c3a482cf09b6135c422857d09021e942858159026a2a9a5f4c7210f7a321467886d1053e12bc333874b0e920b3c17982f709ae35a470182530eea1a9c1a7813517d221124d0c4810a15211639587671a661b1442289a11c1f29bc3b08a8893431b2c19183c5134229c453e89ab0a2a02bc706c871091d380e3bb870d0286092c1a74d698dd235a2678cc850f7a1c846e687a30ae616142c38cf11c060dcc1338e0b8e0a1c2c35684769c071ef464287210f4637342c2858719e215cc2be863f0cc2199c6ee8e029c13249403b4e0386460dcc13387090d161a645158e011c0e0b444f84e0193861d844e54de588f2134c2534ddd8dee35a623b8d59887a1dda678c36b068e0d241c0807711a2304402d8777087a1c22642c7bd0e4212bc043808901fe357c6a58add0ef626043458323190a33c43d1870b0c7e199c4ac8d5912ba381c16889609ab3019c0328dc906e533c634587bd0e421b2c37289850e961d2416784db19e2029c4aa896d0c8617cc4478891118622a441788410542257417689591bba2582642c7bd095e03fc6ac877a960301dc59185870f4926863db8add0dca1d2c16787490dd61a2c19188450c860f146bf85ed111a224446488a910820a8c15080af0336244446c8997007a08444cd81c91b2d211656e86ad06461b4c36886c511ce321449489a1182202bc09a82a31602211451d88590a2a21cc2484d338d961b443698d331ad2379456e8d911c061b94700874909a623ac608833f141e1b143b18a649c0f069c6ea8cf69c0738044a48a6700ee11e470184aa9c0b252403b4e0380d6161c61087a502ba133a700c71d0e4a299a6f2c6c51c01362e6f284ce9ad31b146c58d691c0329544748add18220cfc3b18a0c96032c046fdc50b0a1a0edc2124d698d8a1b446b48add1b221ab423d84ab004e36b46088dbb826a143a6b4c6b70d961b1456e8d911b7612b46b488f91522304419f8763142d376e60681f49ad3380c26e8ddb11ce23c46b488ee9bb71374608833f1bb629cc3b18a109bb738041f386431bce155c3b08a7e9b771adc36586c515ba364435686e50d1634cc1de802718220cfc6fd8dbb1bb6129c38887491c072a643b08a74901322ec4044ddb804e0a7c24c8a4507aa1c746ed4e018ec2290a6fdc027053e2a4c38e874909320f546edc01100260ebc6f14dd5971a0a826ddc3e70c8630da6d6c3ad084930de30a8c370bd93646011813f1821362e36288f515122b74608833f0ec628526b4c3e70c86155c6f34d338f6e1ef454f4abf95ba1dec6998abf08f235a46088d718046009c2554d6988f204fc1a684a709a627a255fc8eb157e2772699c9db11d22afa465c9851a66265439184e90d96232a6a1caad0e1534ce2b0884e90db33bc4c645618a3626344c0856119de13a428d898d092e14b44be898510da14cc4b8851319da3742436c7b1174a26522b0c969092e14cc28d80ff0a26263443686111a6615844b04d33930226343208d2f0e6622bc461888f107e1eec6a580a70bde1a2c5718323068a0a844ae4d2f8f7634ba56dc48f172e17c2436c9810c82) (q (ReplayFast.packedGroup 6 0x18fc4b888e90c8e190c52b8a51051e1c141798c1d06660e72700c6770a1d2ede16782d51c592c06098839e95ef1c8c3d14ac38e3a1e8a459ca590eaa2952458c21d04ed1a863508681086a181a44dc15b063521d623a85ce84bb0a3c71e897111d2097452c83350742211e3bc8ac30ef509763a9825c903f1a6c34e805a9013089418c4613873a0cd471b43e39012018a12ece3d13ea389452b8a3714b609745278c031496184c16782f113461ccc45688c910ea0f8a309ce2514ae28dc71e8a5b04ba293c6018a4b13ea24b44b888e9051e0e741d18323065e05f44ed89a3007a0b5439980d9176e184c45a865d1152294c44d8c2e84bb097452d8e3d1c4a295c4b885950f6629641478335073a0e841788d691c020c7457f829904de1b145718401848e08c212eca5b1c7a27d47128a57146e2bdc17882e51346276c66188ad119221d412e8a4f1806292c1f1cceb1aae0f9c2aa8a530e461e9212ece2514ae28dc52d8af705e2268c17289db13ea330c45b888b103e22b44648875108e22c44598887116a22a444d88af118620fc1678e3d0c2624b44b888e9007a0c0c4b7892b0b2a0a3c5808a4b01b20b1c164825d03920f8c20083230542066c108865d1c81100670083a10e2605943d280f70aaa100425b4e4388821832601c72518052bde71e8c5d066a2bdc52c4e41985e294a57bce3d12e223a4147839d06660cc402d87550eae295452686c50d36106457b4e3f8d6e15543d34e3d8f8a38ee3e88e3994b638de3a98a58986b098412f82c4815702ac19482a287c70f8c2af855b18690f8e2d184b702ce0f8c61a4805808e220c4024e358e320c6a715c517149938964b888e905e61f5c7128a591c5638ce3a98a5a9c6317143864e2f8e0a10fc3854e2d9b2e276a715c6670fae0bcc38e874a9c5305541d14e2781b20b4c16487f5096d389619a87790ef60e741cf824d088a04f402d4dfd9bfa0b22711c7ad0f62296452783350ef20cd46088e2182f60e82700ce0107412c063928b008c271adc3d187a70e4a1c8c2aa8a4b14a6036439988ad1192211c43a82c90c2612da612cc250631387e19180a30545387619a87789c2f024409980cc9c2b06240e24e138322063c18c4bb7842e08540cd81c905422edc1644e0f81b2268a705c2430631380e0ea8616986b018c61a83629c0335a418d4ddd845a0c62263c711098d365e0dd8bcc96031e8c3d285850da62c026c5c57d0f5135be240871a9ad3053c09881809a9b05d4091816299e319943a54c9f8f8a1e92642cd51115931ee1908319026a2b7a60ec6ab1839027e04f8d6e98470b544fa4bf98efe1bd43bd4be988f614cc3bd8c9906ef142412981351656016a1bac37700e20dd25e1c64707ce1cb465484b6974709bc1184b918e622d341504b658a8e151402d4b3b8a82150c02d4b3780ae01641a74b238c821cbc55fcb7f0c3526ae15f82bb027e0322448cb37111f009c3054845887e11da157c84511220abc035806d1232223c4d58ae30d3238524d5c3451a99223e157884512321c843de87a3111e1b9457183451249223e3de87210f461adc67882af1282211448c891d12522acc48a864b0d8a25140e986171132230c4478c851c2e1e942b98d6900da22443a5874905d2134c5fc892d0d161a9c4d5893c9567199c69b42af8e42385c64287bd17461c8470b87bd190a0abc36982671b9a15cc7058667055e099c36987bd190a37342b987211c2e382c6ee87090d1618fc1b5884519e22cec55988f913ca2904608834d0ef6325c2898ca114a52ace3de8c850e42385c44882af0da6099c6e685731c1637743848699156628043b089f895671ef464287211c2e224415786d304ce0dac6e685731c162cec6ee87090d322afc5598a2e957f1a647004ab3855e0dac3de872115660b3c16b874d09b6267a559c1d3055e099c36987bd190a37342b987211c2e382c6ee87090d1618fc1b58891108a1cac2578d97119222344d58abf0eea288c2698e0293571d842f683c514750abe64287211c2e2c8c67887bd00ee161c1b6815302ba1e845e18d69055e120c1fb84cd09b626ac5598b3b8cc228aa559ccf10f7a211459d81e50e321c543908e17190a01dc2c38c3d0e960b3c17c8bf90d4e1abc47a89fd150e28fc4d489c704662acc0e980390c9606646cb819b1192308a59dc7150e42199c3a582ed11ba278c55986a7035e18224d5c7211c2e321403b85870f7a30f459188451356199c3a582ed13ce1d8c4ea49ab8e42385c64280770b0e33c40ae82af09060fdc26684db1676054c5e1836d1646288c2578721190a1ef467888451122385c03b85870f4230f45b289ab18ce079438c87151ad22fa43728ae30286152c0298059156608cc5c8819897d3319c3de874b05f22fa45fccae30e1a0d2c1484be98eea1ab42a5814105822e460cd8adb078a290c3b18a0a96cb1ef456e877b0dca1d2c17c834d182223f43b088ee93571ef4395851315ba1dec55f86e50e960be41a68c1111e2145447742af8f7a1c842c387a10d6e057459d8c3d06da321470b8b2306b622446788d8b0992133c26d83dd18420fdc1da871b17d22b8c15782a918fa1d2c31f866714561ddc28989ab1c02267c5108a23078a00e45b249ab94a629044d589c9078a00e42478b9108112fa635b868b0d4e1b943a582cf05da) (ReplayFast.packedGroup 6 0x3a9628f83c7091d2f8645a81d317c126de4dd82df13ad26d64da82d905be274a4dac9b505aa26da751c75f0eba2842750cea11d4629b42b28a5e9d4715642ae8a5c9d432a14535855714f13a7e10f86849d3b39ec1da84ca9d3708b463d4e99818a0d0c15e4e9781b212da4cbc997136e0b8c4cd499785b60b644cb4e9594021a344fe4e9380d201942c74e91951e193c4e84e8f82aa0602746cc1d00b60f443064e8b84de09cc0cc4e8983be18f2743c22d103e1a0a742c81f0d013a0e03a845b1d031a2448e822e9cff1d643aa8a189cfb117c22d83ba9cf700dc01984ca81d7057c0754e798eae1d545394e7786ba27c2738ce711ceb2a743468a8e9ce7056c0934e718bda2a3a737c301130139b634685ec911f00944474e6b93a22a5c68e8a069cd301c42c84e67804a008c15f458d8bca0a5438d45898b1a01cc2c44e6580de01ac2c84e638dda1bd43404e618eb21d4c50f4e5f88fa178c38d4e5d89661fd63fa82c89cb7057c0764e598bbe18ca72bc2bd05860a540e0403f810600fa70ac8ff131a016a6ffc003000a0a726cfc4a90282128a49cc4e90a6224e26bfc75715cb1d64508495184821a0a49ac00f052e24d24a6c057024d252601280230585251601b80350c79250630689198312246249ec1a7169124e627b8535123a016a49ac0bd12630afc15e824f038124b623d8421083213dc494c3d5094524962eb847b079e248621083ba923b1a0412386889233090c0df4915834a17ba488c71d15c924363228e069217146c67c401591d60052481c8e9122123be472890c91af237c48548cd92062332464c8f11191230e47f88c2917b241c45e48bb91fa22ea455c8e7115522a646e88a8914b2364452488b91f2222a441c8f51105220646d888090fb238c43e485991de216203bc8d700ed215e46b88569073235441c4031804200c2415c017105523460128e14807f008401f403d804200f200cc07b0052006203bc8d100ed003600680768017002c03b4009801201da00ac931002924464968014921b249400a490b923a0052466c94d0029232649c80149187252400a48bd92a2005245dc945002922ae49480149153246400a48a592220052445c9410029220e49e80149103245400a487d9242005242cc9350029215e48680149073242c00a406d80da0052035c06b002900de01b8014806b00d400a403180620052415c8cd002901be0378014806700cc00a404790ae011a000c8570001018e44180628fd3220c3f44803914a200a3f5c8a50fd51f9e45587e6902b22f440a4829917620e2406c8c31019209e4648880900f2164403482190b22082407c88b10f906164548829030920364138184900f20ac0c24063901e018a401c80d00c5011e40380469003200402347eb9006011a000c7eb00011fa63f480008fcf1f9c0004b338bca2cca650c6511afd2c3e3218ca095af00ac5874847805a2b5a04fc085108d027604e809e992312246ff4c8b8912367a638c03719152f4e3e88c708d43175c3504bd18e462f4259ac66517a52cbe3228cf68fdf1edc3f743c98bc2324213dc037166905ae03f827a81671774597403b80fa05aa00dc01b0165007e00f83c88033006401d446f810211ba236c08108d938561218e149cab1f3470e4e5385d22f326cbc2e51b2d37263e68dc8908b02244224acf8caa2b3a610c0371841352e3db8d4a990f009c6434c83804e320a64ac03319290ff601b83fc87eb00dc1fa43f9806e0fe21fdc03707f50fde01b83f687af009c1eb403f806200fa23bc08908ed031e01180c68197008c06540c980460322066c02301990a46043829082ff02140bf403d806200f20c0c08503012c6e01b8b1a81cf00cc07340eb806603aa074c03301d1079601a81e483c300d40f040ed806603b21e9c02707a5033e01180ce838f00940e34183810a060a0f1c03503c5079e01a81e687b3009c1ec43d5804e0f521edc02707b5071601281c4838300940e041c3804a070a0dfc025037d35a60428d689c2f008c70b4dad886a36b21a9c02706a53946332874e9c9f06b40db82309c9b050c2a98e4b80b20d6271ec7d11c79392620f85089c8f107c3434e45866a345a719c3f30c792f562e785c902fa13aa12ecbd504ba0da452d897111d238cc52c875d18e22932720c6990ef138f619a8847074938ee20f86809c6709741b48e329c6f05dc1d24e2588c611543854e238e0a115c3864bd584ba0da471d4bb7883e177436b86809663177431e461385a62be212ec28f0c261eac4b888e916620974391871f14b6388c52b425d9662184c3d5825d0c7e25c44748bd314ae2f447118a5a9663294c71b8a368c270a3c51b8e3714a63894309872314b61b0c41fc75b14a9184e51b8e3714a6389412e863f13ea24b44b888e91c7a2f5452b864d14a21b3459885d5176e184c17289db0e6222bc461883f1c820c8c19983310542307402d819b0e1a10ec3074e4192e223a41d0816d02ea30743868c9308ed184e7128a371c6e294c3658a5b1c7a184a5eace3d146e38dc5ea8a529c7b28dc71b8a531c4a1b2c71d4e3784ba18fc4b888e90c8e190c52b8a51051e0bcc3eb8cf1073a1c3c199833100b63074649870c9c4b097431f8e3d146e38945298af714b638b452b864d14a20a3c38286a71c6d314e3938c529c5b1c7c5ea4e2584ba))) (q (q (ReplayFast.packedGroup 6 0x160c03b86d31c361e8c1b58355129237fa7e5c7130e32001c0298ac1187a1e9436986d1084a01dc7e4c1590a213f1e32d88f89f8b1c5c01380251f89349e69388e49f8b19843054fc3800e00140018667110232844734fbb878e2b361e08acc9a4f1f5c0018005000e3eec4668d2711ba3f061498d718eb2238a693c8f10e3235c44748003000a001c7dd88cd1f82237c29088eb0e260a7c14e830d060a1d4c48387a51a4e155417a8fbd1149349e46f87191ae223a4475871300460084003805300061e943d185551cb6118c7de88d9021205c403b858b0dba349a7e0c8df0a4223ac38980230042001c00280031f7e22a414e8753120e0da43d287a30aaa396c2318fbd11b20bd4084839d02e209a403b4fbf85d225227decd57101632fa7ddc8e50f9a3ed43bd4fb988b6143a7dbcfb511c90aa66ff82a91f613ed60028003068a0cd414e4fb38e32134c5534fb19bfe25241a288e4909b0364163884d101e355a7d7c15503053eb606182bc9f57015c02a86b49f5312d45a9cb530c353e9e1f3864b0072186c613cc2708150fa61f483eb0fc53e961a5834d00b52d063bc877706960d345a04c4b8ef21ddc304814318953e8e19e833f16ca016c22187769f432fa4299877b0eee0cf419f844300b53b1e08e850e8c3f292451a872114d61c7c54b83e71d8e0ef450382cf05ea0bcc4d989d101b2074c32580390592187c2044f978d2e1c0a763cec71f2d3e6e09b831e95fb2bf44244f978e221cfc4d98f970e4229ac50380d90e3e2a5c1678f9b107a2b1416481d313a23e7e1798a349f3b1c4c18d8321048a0d627cdc73d0e1e0b3c152819b0c1628d454782f3034e27427ccc31b048a0c827cbc0a3015e12a452d44019b560c7c13684009f2b06ec3044f9388f63d7c2948f350a1624b42874f9182aa05fa7c7c6710eca284a7c6c7591f1719c45094f8992fa002c00488c89597068c5654cc98bba3322438c3250a3221c25e6c2e717993e1e0ab80e69f0b177c2f088ba814b029415146018c02180c2234e818e2e3a027c1c64f0e5d3e06005800d00653dfe36186349efb132c22f8c209adb0f446b64f7b810201ec206896a9ef31a9c3bb4dcb80d2019c3718dca9eef11d42e94f75915e1cba7b9c28d0e11208e0d3882305492d360578cc3169a0a8a7b8c4b31edf32a43984f6d904221fa7b5c17d0b993da61d583d49ebf11ec29484a696d31c7c5b44ea79d4e150c7af4f67815e31a27b2c085011203fc2e74bd98d622f627b1c1f9034e25fa7aecf5d010a022427485d29ec314f423c84a69ebf3a9c6dd834716753d7604280890ba13d6e017802b09693d6638f865b0e9d3d5e1d68f55886a0f527a9cf3509553d3e3ac8f4e9ea31f5c51a4f459e8a100a721c5d71c86175c30686090dda2ad41e94f4f8ebe2a8c77a8f4d8fa228d21efc3df09613d2e23d8533094d3d2621a850e9e8f0f4c3064ca385ba328a7a2cc3910b93ce679c85089e871a5c3034f418c1a3cfe48c86869aef19542ea8d769e7b179438d4f3b8072102279cc15b0a1d3cde21088ee9e6b04cc04880c69e5b3cb43984f3386ba3cc632481d315932b243974f2f8fa227c2796c8b711123aba795c69f0efd3ca63e889669e4f0f742054f2585ae274a791c43308ed3c864ae8009001a002c4544e2b8a4238aa78fc47909513c7632285f0975b2eb41514f1b8016220278cc00b1185023604684b29047028c253403b90462adc01d84690b453c5e20c84769e2b0f3c2514ef59dea0c0c7304f1381521242788c69115993bf62898efc9e1f1dec3bc86b315d53c361e284089e1715742594ef59dea3c263af8aa28b3b210c5f88b9b108221840578039078a2bc4634859d08193c1e1de860a9e0b063c1174ef59d521d7c3b18a9d132a241c51a8c6b9dea1a8c635487190e21242781ca35132a241c5e94f019e0228c20fcc07b00fe07e2780c98d11fe2f4a12fc25b04be07c277fc0a919493bf6191877a9df7196c5164ef98cc223d277bc3c509293bd629c8c6c9de723ac46c8edd85ea1c8476e4ef18d4e23d2777c5e504461a0a776c15507413bae006800900693b363058607030e3b32772c5d50d2e3b92774c6970c193b9e2ea8ee58caa18223fbc7f70541385634583bd088617d43278e149dc7069c2fa43778ef61ddc1bb850a9b771a8c3bc4be98a661dec3bb825308f635c45f48dbb0d3e1ac402d8135027e143c2558ee188b636b26ddc5330ef61ddc129847b1ae22fa46dd813f00b62cac28780911ce536ee129847b0a6635c4255844307aa016c1d68dba994b32943984edf8a46147c3f24edd89b61d3240ec86110393b6e5c682a4972b2e5424a4ed18a3e3b4276cc651167d228e28a8af0808f1a5402388a29daf134c39087489dab260c49f87fe9da7069c6c1cbf717fe17c46c182a49da311ac2cf4ecf8c16181c766c251037d3b2e64984769d93310c4564ec785ea28d2762c1e10026061c4484ec3815e14542484ec18cc2182275fc2f50ea13af61ae82c69d7711841fa4eb988fa0f3c1dd4eb78caa18ca75ac2df0e613ace31f85ee9d5b13847564eb18cb61d2a757c08100fa168a4bcc6990eed216e75385470a8a1a8c5cf8778803f25e4006800900162162000c01f0002216a756c2f50e993aae38e87a49d531d7c3b28a789d4f1ddc3bd83490d45209601d87eb1049) (ReplayFast.packedGroup 6 0x14001876d119a1f24420484381c6060a2cec1a70b3a0a92420c003000a001c3b688cd05523ecc47487130e2e210c44787490e9623d426d82cf11ce22941e280af1082349c7e888da90873be415484af11ca3bcc5df88e705523ecc47484af11ca3bcc05783c50c7e000c00280070eda233442085ed0d163ed43bc4841912622545cd8ba705463bf424a476d800e001400188ab1e8e210c42082a91f6623a4027802300423ec447a876d0e861f544788521154e02bc46c8111021a05443eb81828edb0aa47d988e91f6223d41e28f471086210431f84af0e26001c00280030e9a3edc4778ef305e602bc4408aa7034e1db476d85f49f6f0aa47d988e91f6223d44218fc310813ec633088409edb01cc1fb4f47908621041548fb311d2001c002800309b6135c47388a511e202bc2908aa71df134f63d185870b0a0dac03b4aa7878a12544398ba7054a069c55348439a7a0b3c3898007000a000c421874c9a7b21041548007000a000c26d88a5177f0b74553c66711b521063898007000a000c42082cf0e96210e3eb88ee90831c5c44788f505523ecc474871311ce0f14553884110862c145cd8bbf1a7a236c7a3874f09ae125429088f09e8f0aa47d988e90e261c64003800500060bdc24a85130a32148442c88f10ad2142c26b8f87099134f638b888f11ea0aa47d988e91a4f239c1e281a718ea17c25dfc2a91f6623a43898bbe954f0aa47d988e90e262a9c5dfc0af11b2136c7e5874e954f1c5c44788f50042001c0028003004a0a940d388ef11b60bcc41ec28f042d0aa63898007000a000c4758d271a7a2a9c47482a911522efc45280af1e8e23d43ea883d0e96239c1e2849310e623bc5d382f31fbe0a9241ec0af000e0014001865b0cce222c4738881034e20f41524f47800a000c00382a91152349c55388e9177e229405788eb1a7a1c5c01380250c16195c33288e71116220401c83e711be03646758f6d01e920f61f380390c7e02bc420883d1086218461c8b9b17e2102c657849118d2119c2aa851302ca35062e787410b952efe7e58d2709c61c4c5df4aa78e32137455342a98006001400382a91f82233269ec003000a001c1548d270e26014402782cf1a7a2374149894911be0d543ec8c0109c6229416b8ab311b534f61678d270e2634f446c84e3177d34f60018005000e0b4c46b42a99a4e1f2c1548fb70ef5169e0578d411aad0aa60038005000622ac693853d11d223ac3e58003000e0014296885905523f1447a82cf0a261c4c1e2848f10d62b1461c8d3d0e92138c2d388a51fc2159448387a506b62be446f4d3d91d6349c29e88e91f8a23d42898d3d0aaa3f1a69ec2a90e8e18fc28988eb1a4e14f447487cb0006001c002852d10b23f1447a87131a7a2ef447c4d3d878a123c4358b4307ce356c30a85650d6e1e8448342a991d6349c29e88e90006001c002852d10b2144c3e587130e2e014c012874d0b4e239c15488f51e8e1a7c3b088fc85531c4c3a58fc70aca241c15487a49a4f3f6447588f1000600140038d3d119a349c2898fb111d23efc38987170f921d2c7ea88f51f8e239a7d8cfb1120e000c00280071a7a23347f28d269fb323ac7d88907000600140038d3d119a349c7ec8fe58a663f8e3ae88589fc3001c00280031aae235a7ecc8f111d23efc2898007000a000c7e588a51fb23f7414e4fdf834e22027eec2e911c93f66003800500060a4c4548fbd11bd3f1e6ad8fc69fab001c02980250bd23bc47a34fcb85ea23927d8c8eb11e2000c00280071a7a23347df8d270a261c4c38b804f0046008402987b51f963ec414988a911be396c7ea8fd911d2152c7de85810b06236403b82f506de3ebc3d1810b0dc21d1c445888f11ce3f6e6ad88f49fb33f5416788eb11be000c00280071a7a23347e587b511e23efc38987190e2e2a9c270874711ce229444780d91aae23d443f877105920b1c0e4835b0f461adc23183f50c72222c1f386431bcd3f564758fb111be349c0018005000e34f44668fcb1cb60a4c45487b511e23efc389874b0e9a18fc7ea888b1fb2138447388a507ce32bc16980d910fe1dc4163835b0f461adc6f34fd991be00140018007052622a42898713009e008c010805311d2152c7de85810b0613e446c807702120dbc0c187a3066a09bc18e4fd5800600140038d3d119a1ed43898eb09f63000c00280071a7a23343da87131faa1e8c3658003000a001c69e88cd11d6349c7e588f11f7e1c64027805311163f642c1854b154e138447388a5195e21fc3b888df1bfe3ec406c82cf05da0b240e988809fb3001c00180051a7a23347e587b50e263f543d184630da601da7eac003000a001c69e88cd05530aa44724fcb9faa238c003800500063f2c7ebc76510b13f5638987b50f4a2bcc13a83711fa71b4403b4fbf800e001400185550aba155c4838fcb10b10aa61b48dff05523efa69ecd2711e223ac02780530ece153c69e85550aba241c7e5c7bd1f953f361b487c10f4934f64758d27009e014c3b3854f0e32154c55380070006001427088a51f9a239c7e288f51a7a222c1f386430042009446f8e9710f62b6430d81c903a6236c1098fd185e6239269ecfcf0e261c6438b804f000e000c365863307ea01cc2c084590f5234f42884fcd8e8e1d043b38fcd1f9f1d4c4834fcd8e2601440278fcb0b02)) (q (ReplayFast.packedGroup 6 0xc5df88c306da23c464f88eb0f8a3f4c3d2855500a2008c0038005000600946ff82bf1df20b9c46688a50f663f663988fd59952355a7e9c0510046001c0028003004a1c8c6ff82bf1df2222c17282e7119a220445287b30e62074c06c8fd1915a2b141644c9f86da327a195c7eb10a60caa7dbc007000a000c6a7836d1f6e005464fc7250b0e327a7e5c3f7099d3ede00380050006237c6a78bbf118601c401080251f6e18fc365888b03ce192446d828f04213f1663988f89f87001c00280030e1e1c8c7e1888a9f83160c2844fb7977e1adc7db8007000a000c46182d50e6622d456c8fc09f87009c012863f0c82182c47a4fbf8af21e925dfc36d000e0014001871d0f821e942aa858702be05544758fb5114a355c43d887f15b21dc406c87c10d6e00840038005000600945df88a905a60b240e48fbf11b638b41798213111618fc7e0c61507ce239a7dfc1d31f6f1b2c47c4fb58046008417a810890e302bc4384bbf80a2008c0128bbe9e231ecc3984ef980a2008c0128ef5868a0b026ffc051059e0b546ff4e6780a20b3c1688dff9cce23725dfc2e9057d2a9e19783188853109c214848e91fb0c2c117476d8e260da43e382a98ada1e92028c007000a000c02882a9119a1f4447242a99f9e01443e288e484f308ac341405191ca0144003800500061c4c3b6890705521b4c36886c500ee23f41b682790f490aa63898007000a000c3d087a30aaa05841ad82a906d6237c1738077114a161455388ea8edb001c00280030eb61d4c3af88bb119a21f434c8e1c80a3001c00280030eda241c4478005000e000c02889030eda241c01380230e323f94255476d8eda2efc15488e4977f000c00380050e261e8c3d286d30da21b1403b88fd04f3160c3b0885880a31db438988e500a2241c13c82a90f461e9436986d10dd638a403b42a986d237fa13cc8e500a2241c13c8fb515c509e613c8717004e009430688f511ca001400180070eda22a415488c3119a1fe477c8007000a000c15488c311aa233c0108017004a1ccc45788b517ee2ffc56c82a10546069c0d181a9015202c446d828f1f62197410688e7111607241e2861b0bda0f84788427980a2241c47280050006001c3b688a90e260c8c3bc88cd064a21f41b48e1b0f461e941cf86d102aa01da028c8e51df2001c00280030552230c3b688a90e2e009c01282790f5a2334028888105be2efc306877911ea0c8c76dc1a7169f2d3c1504bbf800e001400182a911861a2c77882df034e2df42f74051800e001400182a9118609e43d688cd11ca3be43b688a90e2e01440108025051e3ec432e820d0cc6239c44581c911ea0f145df8733115e22d45fb8ad90bda2dac30b868b11761adc3418e1d04d608ba5dfc007000a000c15487f9118509e6003800500060aa4461876d115209e43fcc2d511ad09e60028003000e1db445488e50ff222d456c88af17ee3be438b8021004a09e45df8663051e197447a820d11ce222c0e483c516d6185c2f688bb0d6e1a2c341826b03cd2efe0028003000e1db445488e50ff222bc5ff8717004e00944408bbf06460a840d388f50c1a1a5c3ad88fc977f001400180070eda22a447287f9115e09e44408bbf116e2fc41d281651db622940578c6911553b6e47280050006001c3b688a905521fe4457827911022efc1ce83a502a60d6c4568ac50f06122c3898717004600840be8ef510fa0d9446f81e100ee0b140e982c711f20344366810d0c7a0fcc2724bbf97fe001c00280030e2e009c01286f90c1a23d40d382a106461de4447c753119909e60028003000e1db445488e50ff222b456288b517ba22bc5ff8ef90e2e008c010888f11ea3ec444081a705420a9419180af11b23edc13c828703e23b6c0be839f022204245df84d901d93b6e0e48007000a000c440878309161c4c38c871700a2013c0298ef510fa237c0e988f91db618d436184610dd61d741188077084a1de442c8efd0aa614227dbc007000a000c7d888810f061c4c38b839d074a0d6c0b88ef510fa0d9446f807703c20b140e988f91f671b3431a4fb18042009441e4ef9800e001400182a911861c5c01080250c7e223c47a864f1df11fe6003800500060aa44618731000e001400182a91186008401282df11b60a3c3fc82169e8f193c0d38d210e5d3bf60b0815b06392efe011802102e60574084476d8eda2efc4834ef9907a236a5dfc29312931d7c471476d8e261db44a485850b0e01dc36987a306d623924a4c71312911db6389876d12931e943d086d30da201dc1b688e48edb23ac3b688df12921c4c02780230042000c2aa8e5b177e2a9c46c810d021216cc7d783830f46353e3698fd2954f001c002800305522a9c4614bbf8aaa23ac003800500060aa446180230042055408488a5154f355c06c82db1a9d1db646f829311c61c4c1ad835d120e1e8c362876311f90aa638982a90eda237414988e311be2efc4a48ef9154e0d6c1ae89070f461e9436986d10b0e01da77cc051009e1f243eb8354954f2efc3b688dd11be0aa47d988e90e26001c00280030e961d34559863f0cc2196c26d88e7110223d444588a505ae2a9a76dc7130e2e36f63198d278c721b3c0f04bbf8eda3f7446e4aa780720f14420c1d3058a21244258bf717ba218456c85ed03ee103430b868b04f2119c6de476d800e) (ReplayFast.packedGroup 6 0xc7464e8780063a1a74dc0031d3501b6001806c9ccb000c7324e8580063a1249cc003127101ae001806a8067000c019406f800601ba01ac003006939ee0018e7a806f000c01b49458006251274ec0031d39027e001809e9c7b000c71e4b6580062d9260ec00318392cee0018b3a98f7000c63d481f8006207a4d5c0031355325e0018c969913000c6444c11800630425e7c003179d31be0018c6e973f000c5cf4bd380062f4a575c00315d51a9600186a49673000c59c405b8006016a56fc00315bd1a8e00186a295df000c5774fc58fde1cca6a4c089010a35227e1c7190a1e13a42884df587621654274806500d21c641f8858b0a1e37d41898aad17a13ede0a181370639399e38987171ccd3ed622183d49f630f542554f1f886a108a47ec24511f93be609a81269de7090c1174ef182720e82774c00310ae2f4c42c87d1068a1de434c876111753b6609b81288fef0b543fb4df785ca37da733c6d50c79380e2ee87230c7937fe15e82c105da07026b8c0031ae12b2e1e383c11595097e299847b0efe387c25541d182fe173a0a5c5dd0d8618da079c1d104be185a06bc0d70966052c0794d718fa63a9a69ec1a30549342e06c80f2989b31342494907815e241a64dc6670ea131d62ee86d904f1317636a87a297330c9c5c84ac38dd2173a483c3c51732237247fc3e711eb155c25848f18c8a0f9c1e28f3a91d722bc5fb8b3e91d31b143d148e7873e1bfc1cd48e58a5a1dda46fc4730e051da63b48dd091b3155c25948cf8f821d2a429c3c50c57148424744958c9e1cb21c1c50906c7118c34040778db616043d440538f521bb43d2400380062392028c5190921013e3ea8bbc804f135478f402584561a22011c27506f50086115836f0641005e6548cae800f1f3c68b400582a203b2001c007000a000c00b890700ee008447f88cf119a0cd43e680231a2e3f8a011c0770006001400388cf119a0cd401088ff0f9a1dec2898e55004a394c4548017120e237c013802311e20e0c1b188a5009e12a423c885311d5013e16988f10a261a2c028804f000e0014029800311d2152c0578ac3002a1c84240874d0e921c6c179863f0bee220447a81a719360a921c1c8f1066a1f343bd85131caa00140018007004a394c4548051009e014c1c180151de61c8426982d311d2152c47380af09021c6c24a874b05e6220463a8ef10b3b02bc2ce44958d1618fc2fb88f5078a18ac24a4383866a1f343bd8513000a000c00380251ca622a442988d905ea1384474838311cd214e003800500062b0c4298902977f03d4563cd0b05912b0e2ae8fbc91bb069c76c402180ee014401180250042237419782c091f31b3c135863491c7078431e402180ee237c00b8907000e001400180211102238c47a8ac3119a009c0128ac711f219546394ac785aa2b1c5a388b515b2009c0038005000600940e98b6b1176175c7744ac7804e009431f86491f892b0e00380050006220447183350fa23bc43bc49498fa62dba471c007000a000c3a988cd066a0b543278733115e238c0d38bf70bdd238e0018005000e233434588db8fa21de246ac731195212d2010c021119f005c7e7402191be0b5403b8017120e001c0028003119a0cd401088a50fa2233c47480af11aa1dec289852d11e21ec465248d5800e00140018fe2919f001c002800310a73f8c01380230a661fae23d84aa865b0cb43f5885280430bc403b833500420014012828f1f62233c106865d06ca079a467c7d118b921563d88ac6870715740138007000a000c012877b0ef2144c1c1874b0e1e1c7c3058fdb11150e0e2ae8fc71de10d8e011802100060bd476e8111021a05c407641d58e221d3203bc0171292241a00bc007000a000c1b188cd1ae21f140018005000e0d8c46f8bbf1f6e0e0c46187a310aa160c2c0807704ae001400180070e4a23ac391888b1f8637fc39988ad116a2b642aa8783002e075242ac003000a001c466875710b121363b882c890070a1c1d043838e3a1f043d14363977e237c3dd83631bfe23fc5618fb700062efc4018e5b11be0d8c6ff88ff000a001c77c88a905a623647da87bb1cce236c71682cf004200941b581e7071608321b1c8df177e3edc40180031cb6001c002838306c6230a1c1c80311d61eec2aa804f00a61c743d1835b06d60db403b85810aee213446c8ead1f6a152c1c1877a90071eec3928d3c86c70014001800711be1eec7db8bbf11c60d6c3d187230e4a3f0c44588eb0e6622b461c8fde802f30e446a88cf002e12cc25880dd01b60fac1f4880300c6380c42a88a706c61d8c3604fdf8aaa001c00280031faf32bc45548e3800a000c00387bb03aa1e8c1b4836b06da238c03b85811fad07562aa88d5119e001c002801700061c8c3928fc3111623ac39988ad158a30e416282c703ae075406e80db07d212c27dbcbbf11be008c0108007000a000c01287c50f4e0d6c1b5836d1f6e233457987a11b9a230c39188eb01da37fc7e1888b03ce1ccc4568ac5058a0b1c0e980d911b62364178820d071604227eec7110f413f4e38e8bfa9f6f1f143d38d7186d235c26a7c0dd0965327e3e287a0977f237c0288023000e001400180251a9e0db45df88c31f6e237464f87c7180615e447587a50e463f0c6ff82bf11160b941738881114a074c06c8fd10e65327e46e8007000a))))) (q (q (q (ReplayFast.packedGroup 6 0x19b4333895919c21d041e2862d130a186404480870e8a1c2434586990bda26444498deb16c625f426b84e312ea23c44aa47458cda33843a0851b0d8a1b944ca8777109d19b631689850c32338404480870e8a25d466683e719221adc362866d1bce2654386855d0faa25f2648c089010e1c1c385868b0d321f545878d1513211d16316898519c2022404384d712fa1d1464887070d161a646f5899099230224043866d1a711d1667084d712fa18b44c28089010e019c034898919a637ac4c887c9055e3462316c5e90bba196c67346198c3218fc2f48ce10e1e021c04185dd0bc233743168d0312b232443a2821499bb0224043804b009a363c66e502b930a1794025829f0bd2071467080670d162cbc4ac81e71f9d407638a8fb5998212aa670cd3519c1381e1d783d89ac704942874ce18e1e1d2433089811eba25f438787490c7e1d3428d87150112021c0268bbd0cce26144ac896d1982128c4b883c519c226446f5868b0e121adc70385f1034e358a703c88d1686374c4b04ce19c0e265428d87770d323382703cf5d12fa1c3c3a4863f0a361c540268bbd0cc226144c0896d1982128c4b883c51c0e26443bb82af0d161b944ba85ed0f4222342aa902a9c0f1e546f5c521161d1e5604480870d161a343ca4cdf814603e2660c3af07a92e86043808519812a963d58ba113222a944c6851b0eee1a6466f4d1385a2243266fc7ab17422644552898d0a361ddc38a870f1abe33844ca8d130dca1d24737891112e2372c255491199be261415789751abe26044888ccc9a272e844c88aa5131a33844ca8cdf130a357c157897513021eac28d87770d161c543878089010e1e8438585550c7e25b41f38d131b96128c4b883c5096217b45fb88769b970ebc7da4d13954a26345d0899119c226541578975010e02243d5870b0c7e357c666898099bf1b2c6c74c9180962acc0e28fce954b2e844c887ab154a32442ea85d71b953246552899512d22e844c887ab0ac21dec19a875f12c92a963958ba113221eac38a80850106012c034804d1a96337c4c28d130bb2176c353842510ae1ddc6f580ff09d2125c2968c8b0a663244288896d09ca2a94085901d12a9344e4b487ab174226442b087770d16352c4c087ef0e2a34bc5be85ed0bde0ef405384a31a25337e5d089910fde352c3d58089010e019c03280690c22175466f86cb1302232c32e87090ef62564345832312d234bc60d8e071e4140a658a8cbca04b1b1473f4f6592ea15cc7b2501d99561c3c32383e70e6622d44568ad91872185435b87a10aaa40ba5d0c753132a1eac5d089689baf0cbc6da4db787460da41ab4c85810e020c0e481d312b20bcc333821497431c3c6db8db10f45236670981e0813712bc5d082cf010a020c033806500d2148465280a30216034407684b311b2026c04b85550a16007a620c09b01d92e86042808300ca409a347cc41130a2e8432a8dd7174218fc642896d188240744c088cb0e5a22bc5fb8b8f0d1d375e6208dd713092e8662089851742375e2ee8ce0974325b480e8c41190a03445d08731115e2e3c5fb8dd71302232c326868f8d1e25c44c0806700ca01a4026875d0ea61d7c3ad801f132225944c4847b09460ef41ea85ed075a1a2c2878687061e1dfa347c0d1010a020c1e2868e9baf375c4274f4b88fa3c526ebc6a7203a32140688ba10e6222bc5ff8b8f00ce019403486070c120ef40cd90251e42375c4b88f4b0146128415383230efd3d2e033806500d23d2c8104dd7810a020c24980a3015e375a812c6090c0e0ef40688085010606d481289710d1f124c051810b0d1e2552812c3cf10ae11fc05e84a71e96125a5d0c08501062e82642d01d095e021404180652052019c0328069190a15942ae902d003e40944be5029a0521cc231dc70f0c7540be74b8960a05b022404285550aba172c4be5029859e32ac4aa9027821e044404780ec97430b3c0878ba09883409c6209028a05730e4657502998fe407439650278aba25f4032806700d2159400f80850aaa02242e590258a5a213a811c509003d40863ae801ea03f030c253501d8f561ec47ae897ca0370a3c3824c5d8e4631727aacab51ea940664f78a1f0ac6286280bc22d0d0d403e15f82bb027e403a80ac2930576404e19b833900b5404614a85db057e0aec304860b027e110c807c25300b52ba62f2866f04a22ba463d500d85320a6c46b500b86de08ac36e90098f52401e3878682a00b1c4c18d83210286091402d500188f24002801c4890afe0484285500189a6128a7ffc4450286016a7fecff90a862cec6088ffb867a1de27fcc77b0eee0cfc608434d8d460d343bd4ff78cba3fd60ee863487871a441e14ff38b0e3fc61b687a49fdf1eec3708fed86d61e8a7f5c7c11c593fa64b0800b0012003446b4fe78fa20a3c3864fe594663f8e3d68a349fc30a5c2ee8713052a25141498e81076218cc31e8fdf8cba07827dcc47b1f7232627edc9550016003400488a4812b02540654cb5878a32d27e7c087010608443a3820c973306a45cc4fc7875212c25a0c06700ca01a423d84b10aae007a001c00316813e860018fa09f47000c7d14fa580063e927c0c0031f012f660018bd89b77000c6dd485b8006216a753c0031d4d312e0018c4a86ef000c1bb4f0f80063c3a635c00318d53bae0018eea9d1b) (q (ReplayFast.packedGroup 6 0x14b424b408b811625c41c9898112da0f1430c898d19de026c4c88561154a149439a88af17ee16ac2f646798c9a0f1412f467385c22d321dac3b507ed17de3458adc8b571a2c67187768a4b18644c6809b132216ac4b043a98ac21f4460d408b809a0e4c660808a84bf1cb458a85f081170e4c4c0809b1322158438a84ab09460c0404580d78d321f7a045c06500ce01a412f801f013626441c985610e2a12ac4c084a3060217942f18857017a3c8405b89550c32263417080a3154a17744c28b2d115e2ffc69e88b717e222b461c88b515b2023c0458641121201e4469897d0a4a19e44ba80d70aae12c41f48d4b07521afc4ca452584be0e4c4c0809b1322158438a84ab09460c046a58e9284bf026c4c883930ac21c54255898109460c042f285e310ae02dc4aa8619131a01a40338065017a3c841708aa50bba261459688af17fe0244287867304bd13a62998496872717542eb809b13220e4c044808700ce01a435387070e1a1edc37143938c3226342ea89850bae262404d8991154a0224043863f0bee1cb445a8ad912da0e4c07f83e70c2a347c35b89950f6e1c221c9c5d71312026c69f89908137026c1c986110baa232a1c9c9850726334c4c043938c32263404d849709d2144c55287170e1e1d4c5968995115e230429281cd0ede1d643aa832312ca262455685e30f42215c33d821b824a0c7a0e6caad0f29026e0e687450e2a013404d89710946330438a84a3075e18644c68aa50e1e01a42ea898507ee31fc554872d12ea22d456c821a8137026c05187450c322634552871500ce0194034804d0d2217542eb85d9130a1094284801f18fe0e4c02846918e8a021404481cd0b9625f4290809b014618644c68aa5130233bc2488393971e32e204dc619131a1c5c04d895507260b3c170895d12d2375c15e45278d1a17ba1c9c745010a02240e685cb12fa1c5425389710a4218644c68aa50e6222bc5c7848f19a625c4676898081371d1404281cd0e2a129c4b8870f0106044408582cf01a2026c3c68985072625d426283b510ae14962f28d2a872718644c68aa5194e235204dc745010a02240e685cb12fa18644c68aa501c225d47b7809a8653021c041806712c2079c16c82d512b225a46fb895c843718644c685d5130a25b432383e70c2a1adc43341cd99a6019c0328069130221b466c85dd0bca178c4c2885701160734167821b1e420e4c4b88619131a2a9459688af171e2ffc5cc85250162242403c88d30a4e2b2c194452797ee18644c68aa50ed217b2292c90900f2234c69e84910926149c2928acc819f041c067439380d2019c0328cd90bca0e4c2f188570e8a1c5425580911932147233cc5e30bba1c543878fca87531c54387861507ba133c653897487270134660421b93022a9430c898d19b217744c28b2d115e2e3c2f185e510ae21b438a804d04363ed42f185e510ae26045528619131a17744c28b2d115e2e3c10d81cd0e8a1d9c38b87150112021c03380650096012403489710d2207041608757003e14241d486730cf20d541c987088d232a9430c898d165a22bc5c7821b0e8a1d9c38b806700ca012c024806905ca0ca40cd82c106aa0ea428ec757003d0ea638a8b0286532a9430c898d165a22bc5fb8328839b26045528619131a17744c28b2d115e2e3c5fb85e30bca215c38b8715039a086c15f819b0be20ef4255897106532cfc4b6421b8e8a1c54033806500d2028c04880bd0a1625c4028801e839b26045528619131a17744c28b2d116a2b645ee88af17fe2fdc45c85e30bca215c045866b00ce019402580691e42071428e86910d2633744ac82df127a069c2f880f3065207341d48cff0c35073646980791002242410d81cd0fcd0ca61948b908437242403c88d31002333c3f388290436201a66ec0870106019c336c1e7041914765528619131a17744c28b2d116a2b6445788c117ee178c2f2885701161d1438a8909010e020c03c806700ca234c034866d0fc217b459781a903460ef42168959041a072430d83a915a6333c293851d12e2007c25580910a15336643689810c3226345528989014e1a343f0486d9302186443647458e8a369a433c089010e013466085f90bfa1c1a3a2c76710ce33644c2874512d93366025804d0bba175435a4745955a155430c898d154a191c66987451eca005e00b872c99a7175c6954745954a18644c6864712fa1cb445788c110ce1a2c3b38715009601344c086b5198237ac2f285e30cda25c442b8745094612ac05b84ec90cf2ab404480871b621c22236c86708d92d16033806500d2148428c897d0ada007a3a2c06700ca01a42be8573003e145c4be466d8bc6179442b8aa50e2e1c54033806500d21dbc3ab87590646007c4b281251bf2143a316c5550aae408a30cc6191302175c4c48d5f19f51866670851b00ce0194034804d0bd2186431689850cda134c80e897512da028c73783e70bca178c42b80bd1e42334c3a2866712b2069c5a2896099a701a403380650cda013428d8ce10bd2407473785e50bc6215c05e8f21012218b44c2896d09a625d41f384dd12fa1c54339902b0a1e223400f8c3911e91d1604480870e0e1c3436287c91b5119b64b8896d0c5a261430c8ce10cda2624666897509ae25f43a2890b132232463468dea8e8b26242f4804b009a1ad41578cd88cdb) (ReplayFast.packedGroup 6 0x22dc44488ad158a22bc5ff809b12fa1ec44b485e9010e021419a808d198e17a42b0896907121dea046c06900ce0194790833512c2158404380850106012c026839b06b62be416382c512ea0724106819b038a0a946c38013014603c44b888671f61006e4b4801b12b20bc40468960803701a4033806507523c8439f898d0ebe1d4c662801b12e223544578bff013625f43d8807911a6069c7a382a1054a097c11f80b1085e0cb2046c73f131a01a4033806507523c8416a896911aa22b456288af17fe026c4be87b1010e0214041803b0336069c4ac820d03920b14164835b01a20e6c70f8108803701a4033806507523c8439f898d198a258400d88d5115a2b144578bff00d2019c03283a91e421cfc4c6809b12fa1ec44b48087010a020c01d819b034e256410681c9058a0b241ad80d10736042419186908077021c04280830fee0a9419180a30736231c084401b813625f441184d512ea157439f898d11aa22b461c896d07be122c07788b711122b144578bff00d2019c03283a91e421ec44b4890900f2234c178895912c2069c3fb82a5025a023400d8813102a2b4c0e582c506be0d8401d482391aa22b456288af17fe01a4033806507523c8439f898d12d21a3c4ba80ff08f22f9c4b08aa505e2208c4ac4aa5810e0214041810f022203443488da5058d2356034806700ca0ea4790873f131a026c4be87b11986255439683a90e7e26344b485e9009618fc327895905e2235469443a9909e25a42f483a8925312b4253847d07a922e6043808500ce0194581480785922fd40fa473f92d21f5c39f878319ca0224043865b0d861c2a39fc96d100e25c428d89690bd2026c4be808b009a261469a8aa512ea15741f3892909c2255439f88b9002211fc1ea84ab01261c6a45cc985154a25d404d897d0aba25b41f384e112aa1cfc5858acd0e3222e2585c783010e0214033806505d22c0e1d18d6b07492b362708aa500ca26144ba809b12fa15744b683e712aa01a428d8067009601240268f21018e12ac1ea8013038a2614033896103ce389c7e78d668e7f021c042806700ca01a439d873f12c20e8c1d28d071d2e0d6c197887f1e421dc430949298bd225a440389711a6a2a9404d878300d201942c8851b00ce01240268929159a0f5423e83ad0a124082566c4ad09461c447568c01018d24a6008847f12512a9628d8049009a1c846f284d320023b7460083d50022031a403c84f100e261438f896900ce019403487cd1b9238b479089590cb61d2c681809b12fa0b3c17a89550b3a25b2403c06700ca25a43a989910f9a377c4038783010e021455283a3074a0cd41be4aa5859e0bcc4b08959190a1914585480792d2026c4be8089010e1adc40389910fae1c243458deb12d924f62708f58854f2ffc15348f1878e374246ac7e7038922e6045806700ca01a43ae871b10db11ec00f4867813625f4033806500d2120423c801f12e2156428a85a09053061c0e048078f923782400c489090e215a3f3c0870106085c0c382148e8b01940248745001e08b4093474580ce012c42b8125045d1afe1d883f68cdb197c336469181460a8c061895c83d7049464c409b996e1a4404d8991011202142e781eb0ada369a0f5c1eb12e23d74268897500ca01a404480850d22173c2c984dd131a25b426f89550aaa1afc2f98cd10e591afe34881eb12e2026c4c88089010a1eac7ae84dd09be13444c6895512ea25b43d68995195617cc39988ad1872173c2aa8cca8d2307ac4b88529092d17ce0448087196107ae0f5874513291496042808300920444087808f019907ae3e187e70a4a3d74271898d12da17cc31f8691130a195432e898112b20f142478b8f115e07aa348c7e712da026c4c886910d7d1f9e04d8991011202142898b450b9d1afe04380890e121a2c5878d0913011a462928f5d12da3d941f385f30c7e138c4c68089010a020c35b8de70c2a155444c889d15b2173c5c7880f116a144c25a87330922034416780a3021117ce04d89910112021c6d94525891617cc25786910f563d7427586910f563d742f98955013626440448087010a019c034851b0b9e25b42aa87e712d21afc386870b0d1614944c286e3195e1a5c43b898117ee190c65d4525810e0224385870d00ce0194034871f0d86149459a874b12c2256416782e901b2355c01c8f2110fe02bc41080f48fcf155438e8b4512c2355c43b8b8f091e32fc1e2895d13021eac3308d010e951e3604480870d963632348c9550d221e34696898c8f1b1d144ca8cb701362644033806500d2146c6a4851c8ed3195c3a54691996e022404287690aaa1a442e74769915a30e45a885f28e8b026c42746bf8be6255433086670cb625b44c08959130a23c4349c3e718862172348c48b196e3d742f984af0a3613aa33dc4870e3517d62448b028be732dc04d89911eca369a2d5c0c90581026e3e7809a87271084284409b8136022404280831eba173c2aa83930d1616ac4c685f3059e32ac4aa84d909be25d44b689710d4e1a644c080a71cde0f1432681090bea03446a8888c8be717cc2d5898d13020e4c3458f5d12da193439988af17ee17bc34c80a68c3334bc4b445f38d4e0e4a2d5cf5d09ba25c426b897509c625544b683930112021404d85cf0aaa357c34c852593020f1434580a71a8a17ca1c9c7770137))) (q (ReplayFast.packedGroup 6 0x6e00d8995014e1ef412d80a700f2255400d8995013625f4033806500d2073c4c882b11e4205a40e68667130a25644b68b2f11262e6c18084e110a625c2180c0a7056201e44aa83011aaa1492180c25b00d2019c03282b11e42073c0e680a70cce256400d899502d226145978895174e069c38e851b0bd20134494874d01460b3c15242b1902a073e00d8995014e1c7403c89551a96073c45f8c49122225c20e7c0a700362654157897502d226146a581cf0e3a022c38d807912aa0214041806506020ac44ac8645199a31040854301814e006c4ca82af1a96146c3bb81cf0e3a022c38d809b00ca01a41808d530e9211ec37283a88563006c4ca80a70e3a01e44aa82f717f5096e053851b0d16166c1e18388839f029c28d801b132a096c23582b1039e1a2c3bf89910f7a0f0a0e7c25b052a11ac15981cf12b2028c03c8955014e22fc4b8896d0ca232d2235c07912aa029c12d82ef052e0214041806502120444217c4db01d9096e4b0801b132a029c38e851b00f22554033806500d23c8412d87b50eee1dec345832312d23ab417a89710e9618fc4b683c5085e3f4c4ac442f85a2069c6ea8ee284b7029c00d89950f7a029c03c8955003626544b482f50095073e053807912aa021c041806705ee19b410b41cb8322079a0cfc1890381059e19d877e815b08b434140a78b36263400d8995014e18fc3f781cc814f263400d8995014e264405687e312d103562408b7a815b25a400d899500d2019c0328f21198a026c4be89910f6601e44aa804b05e225640568f748097021c042804b009236dc1d240ad97ee0f0c67b40a7814e2632055cb8f091d029e0558985003626544b6808701121b2c384868b1a9617a42b080ad115e2fdc2f68cbd0bde0ef44b880a709461c640e740ad8bee019c03280691a763c82055c96d003626546a580ab115a30e44578bf70bd215843bb868b0bda32f41de8971039610bc23c83e712e902ae00d89950c321cca03cc0ab015a01e431f81cc80f3006c4ca809b12fa059c4c28079160a22d40568991077e263438e80ab112a20dc4468ac5168625a40e6866712c225644b682d7190a374c01c861b0d6e11340fb81f507c2096c0cf80d51b360b2a1e1c01b0f2a26521dfc6410f661cb2056c079160a22d40b38985015a26343208cac815b25a400d8995015617a42b087770ef611ac191868b02ce2614033806500d20d14790890d12b20bcc7e940ab8f5601e458288b502ce261400d8995165a1ef44c640a5813625f4033806500d2148428b886d12e101e600d8995015a01e45568991003626543ca8eb3039901e605689910036265404d897d121201e4033806511a601a44b487c50f2a073431f85ed10463c840d381a903462564333898d12da1ecc39682e107860efc4578bff01561d64667896515a62e8419180a4904702b440ac991003626544b488138f8a1f8e6da878d865e2e8239fc6c50f8a1a461b487a28c5b1d644b2806900ce019479080a31e6a0a8c1918daf06350d864b2832306c225a22cdc01b19ad02b60568167130a006c4ca85e9013625f4033806500d215846a587b70eee1a2c4b686430bda0ef40e5847908f625d400f858b0aae3f7435b8de8815b17a405685610b3625b22fbc3fd12d1166e4b8801b132a02b42cd898d0bee32f22cdc01b132a352c48589110d16166c6ae40ad92e2006c4ca8991015a1ef43ca81cd0b3718fc67685ec839b006c4ca85e90112021c38586c518f102b64b8801b132a26340e6809b12fa1ecc0b38985165a22bc4608b8f0c82148403c88d30bde17b43b783c704761d642488cbf015a0caa235c96900ce0194034834512c20b4c79043fd8f76306a196c3dd013625f4033806500d225d41fe84b107660ec4316416782ce25b20e5c4a31cde12aa0b3c01b132a2ab400d899502d2263436581cb02ce1c8c2f4808b0112021c033804d0e161c2432e868b12b20b8c01c832d0c7a2df40f0801303221ccc1ea88b517ba07d468881cf8036265404d806500d2073c23c847b0753162c7ee432d865a25820e7c5e90c22232c00d8995039e128a196c3dd00720b8c0e5809b12fa059c2f486111196006c4ca8733116a22b445b8bdd10c230e45f881f5081610240d3859b077a0f144ae897512e211e41f884a31832073e57d80a68397006c4ca864d131a05a63de878c82cf006c4ca8723011607240b3863f189d059e00d899512c20cb404d897d12da0724391808b0112021c1d4863d0c6a0f7432e865b12b226340e581cf00721ccc45a88b710c22fc4205840908d211ac1df80d501ee059c4b4868b0f8a1c2206ac90900f2234c06a80d30fc5059e04d897d0e6622bc5fb890900f2234c0b38169156e24543f2459b81b23a5c2cd80f6885f026c4be8479168225d21d4c01b0d9626521c4c77713210d863e28ba086bf197410a432d85ae0b6c4b489591fd6263200dc73f131a33bc00d408d85320c6200dc84f0bd20cb4465873f131a01a4033806507523c8404d8783011a3d3c4b28959034e006c4aa82e111aa22bc5ff8bf712d2012c0248335054a361c05189710efe385425584ad08f213b2196c06900ce01941d48f210f0602347a7896512b223544578bf712d217a4597868b0ea626442b080f1866a3492046c75f12ca213c034806700ca0ea4790873f131a006c4aa82e111aa) (q (ReplayFast.packedGroup 6 0x1c3432a8f4f0dc6259419a8b6080cb01941de8d2f013601245b6409b8a2613a47e28dcf12e1024e4c6809b12fa006c4c08089010e00ec3d9868b1b4e1f142f98cc50e121c345a587350cc6261445a895915b23412045cdad0a11021648c831880cb019400d89810116012430340658036260403286611319019600d89810caa01944ba898507ce18fc00d89810cc625844ac82d903a62afc399408395b2186a032c01b13021984331898d12b205244b0801b130219844c68655130a18fc39988ad158a198c4ac81d3058a0d6c45a8ad9095e03fc4b480651b521c943e287fd0f4501960248b6d0fa233f44ca40498036260434586a70091012e01c8bdf1b0d01264c8803b92d2012401d8813132900ee04d8065131a00ec025897509ca1a3a032c9690092006c4c082e90fae013438e88b8809b19845ae404b8106022c033806500d21d4c3ab8995003e1c946b74049809225a4025806900ce0194790876712c20b444ac80931b4d012e034806700ca3c84662898c809301244c6875912ca0134034806700ca3c8401d89710ece21cc5d3875312d2265404987c112b22e84025832305ea328c4aa404d80922634034806700ca3c8401d8971013625f4290876712d21d4c4ca87c100960bd465f8954809336d404d897d0f66020c01d89710a42013402487670aa6006c4c0806700ca01a43a987550eae3c444ca8989003e22bc460876f12d20c8c1b48ba106360c64116874510021084616878f0a11020e01d8971013625f4290804d00921d9c2a9808b00ce01940348719010626343d980851e421d644b282990536215c4b082d50e6222bc4568b8f18721d5c3a98755003e26542478989084214241de83bb0afa37d41964085852636d2041c083053636d2041c01b13021984041871316ba25a2041c0a5013625f401d89710a42006c4c0808b00ce01940348f2119ea020c4aa80af010a182c1de8b950116029467a801b130225640418955007625c4034806700ca3c84042860b013625f416e80af0e26148448488d3194607ac1928327033a259414c885703c225841d38cbf10d621bc4398ac517ba20841d5896d0c7200e44c280f50c96074c06982c503ee1fa412c883b02d5021600d8d80810700ec4b482f500920334042808300ca073a052c03b12e2026c02680490ece154c00d89810cca0644052885683d7361c16989608127024c3e082f30095073e292842f02110296034806700ca024c79087130e32026c4be85210036260404587530eaa1d5c3ac89951312007c4b284211f8614244b083170aaa15f434489750f263ef467882f712a900ee00d89810076263405280670cca0ea4043808319e608543f381e68323006c4c08087010606bc0c882108127006c4c08665010e020c180403b813625f4033806500d21ecc0e78f210076255466182e1115e2ffc0f58049018e024c3a9862d132907ae04d803b075201a40338065039e3c844aa83610eae007c23d84ab0e56129c2768c2103d6039c5bd8da683d701940338069013600ec4aa81cf1e421d5c00f83610e5611fc25384ed0ea61d644ca89650afa07aa01dc0a51aca006c4c080a5071206bc1d48329033601a40338065039e3c844c2809b12fa1ecc398896d12c222bc456864717fe2b1401d8968871302946b280a50036260404380830cc6085a0e7c389014a006c4c081bb1832073c06183c385d60afa0e7c09b12fa1ecc1c483a9130a31fc0e789550e5a22b461c896d01161d4c6f889950e4a25846e389748713029400d89810116012400883cf08fa0e2425780ff094612ac26a80c70376198c305438988fa006c4c083cf0e56026c1e184a309560e24235c0c309d90e2600d8981079e11f41e184ab0946026c4be897500220ea44c287b3014a0124063810712da191c1f3872d116a2b6433183a9130a02940438083042a072430d4361813625f43d98361071223121b0c513013625f43d987530eb21dbc1b089948787125c1d4801b130201a41fd89251a550ea60528da70e46006c4c08659011631840528da7075218bc00d89810cb202240438d4287531c8c00d89810cb2022c627438997da330a180c1bb0bd505a6391871a814b25640528169130a006c4c08acf1a5505a6325896c814b256404d897d02d226343d980a5130a258416c872f116a2b641808d1d194e25d43928da6860305a44c681cf014a261404d897d0f6625644b082d90e5e22d456c801b1302022c033806500d21d543ab87591a3a1c6c4c4801f12ca0f7414d8299124a215a0e7c06700ca01a423d851c814b026c4be8169131a1ecc4ac801b1302019c032806912c20b6439788af11821d4c4ca87230d9602943b783230eaa1d5c3ac8989003e259423d8c2d039e25a2052c753132a1b2c03380a50ea62654391808b0036260438d825b0caa18d212dc19103c1073e391809b12fa019c1b4829b053223643d488571bea399a0e6c8791aad05a64ac825b039a26140b48da6839b006c4c0896d09a625d41f38611039a255404480870cc2073c4b487d70e961c2c4b082cf0d6e074c06c861d109a227a0e7c01b13021984044808700ce01a438e8739039d0ac632b871f0e9d096e00d89810cc2006c4c08089010e019c0348d5d12d21f5c5b481cf8e1a1c2c34b86e2839b006c4c084e10cc225a4053c7d71d7d01e638e87c11d59) (ReplayFast.packedGroup 6 0x17842ef803299df0b8c01c873517e72fcc07a483385c600e44194ced88a60fd2673c4df0a76129a672c7c50f4d338e01f84e50219171e01f810d0212171c27248d38ade234a670c297052a22f266ec64105aa1cca66cc4450f9a33641d0839d027a0bd402d8247063a0c646b4814f053614b40944cd9888a093402d81371f6e0c6c13182990d3208c266bc65d1fcd169e35c85a6899b02fc15e44c7898e133266ac6ff0dea0952669c3430682016a666cccd0a15334623d8c99199b142408e841900b5332e48e81ea998f121c244888a998b1c842698aa890130cf44044cbf8f72300a65dc99f05b627c265cc5d31f22172265bc7630ec2284265acb99195a1de43bb8545182132c63bd8777195b1ab46084cab8c6a3aec31c4c7f88f211ec52e8c7f0eca283a651c7c50e22328c36986d100160db47df4ca78da2002a114c2290015328e3888fdd0f4605842bb836b0015326e37087a2992f1bf42e64c8986660cc402d4c85867e0cf402d4c7f88f231fc535847b0eba297263fc47918fe29a43db8c7b17320cf45b24c7f88f211ec3ab8a5c98f71edc6214c4b8f9e312a63cc315121931c636386c9001131be63785e30bca2202637c6810d0e09bc363897c939327244e38649150d2726320864f139131ae546864f139d006e00d8ffe98c3006c8024c4f80364052625c01b1ff9310e00d8ff89883006c8084c1d803635c2001c01b0005306e00d8fa09833006c7d14c1180363e925ecc01b17b1302e00d8dba90b7006c42d4c058036312a1bbc01b06ed300600d8f0e97d3006c5f44bfb803631aa5fac01b1d192fb600d8e8697cf006c74d4bdf80363a12005c01b0015002600d8008801b006c0064bd3803638f25b2c01b16c92f3e00d8c1c9677006c59d4ba1803631ea40fc01b103d2e7e00d8d909733006c64b4b95803632225bec01b18212dee00d8bce96a3006c6374b4d803631c25a5c01b173d2d1600d8bd295d7006c575427b803609ea352c01b0d492ce600d8b38807b006c01e4b1b80362c6a02dc01b00b52b7e00d8ade8d47006c3514aef80362bba5a0c31f0632056476c423f8c8206a42f7823f05412c3e00d80890012003400580370a992c2e32085ec96071a643424afd803614d4298805a95d3030c09d813d1f5a1c642534acf849e0712566c5e10bbe230a565c01b1f4a1de412882c09587006c0068f18956f006c2c085831c092ab6221844509552a9600d81bb1f2a182c221900e93a72d0c46d49958036404a4c8c25304a20b0a4c6c0bf05ce395a4c4c01b0d461a0a4c2c01b067e0cf4184805b15d6106428649818dce2b0a4bec01b001a3c6a44dc45d10a3120428880d50a120a9609b87388473023c07341f182c2226a096cddb1e3903ce16881d30c8a069c2f8888d112a2d0c5628837174e185c30d82c5059203cc0f882a1054a11340a68239025a0f8c42849759e8a12d229dc01b0a7614fc02d49718a62143a4b6c9650912121c4b4c8cd0ea622f24b2c95d154625863ab8a7892bb1d4c3ae8a7692b31a1c340826f045d255607481629253006c0058009001a21f2488c68112221a12492c70f0f361a0248ac01b0d8a3a1434287a312231794486c26d045d242e00d85370a723e946dd434d80360d343bb490982820af247ecfe5153d23de00d87ab0f621eb44f08ea713d5236e0e9864b0c35236617987d71935235622c83b108451076009841d0461234e00d841900b614bc08b850a91970a6c14c88a8918f1b843d4473982ae1ce2462c64d078a100a45fc11d063d22e616d89d290f315dc58b487385021c22436c1c90c2d219e14683a490af006c3828703051a11d459d8b9f0f010396072806a909f0574050483b88a23c8a166c35d0599208e7a789d4902b1c1412082909027006c2db817b103e1c22400c4d709891ff61f386b9186d1fbe00d842108320474092805b15d201b23b5c3c5195e1dac43b47e988420fd23c2c3c507ce190c3b58877113232bc3c286148ed72fdc5c785ed0ed6123a3f3c43708491f8e50a81a713711e560ae83728f1b14442848137024d1d1602a85528e73025c09346bf803600247c0468f9c56293c28c8a6c8cdb0d4c2888509026e18ee22085528c6f1614316c6db0f41187e36e87a28c332bf457c45fd8036002c0068009119917de1398089803602222cec2dd0b3910be387842e8be7006c099805a8a9b18ec31b45498a92015c2a6459d8ca2167200ec01d15950fa601783e88bd71a5c72145a78c8e37a22cdc2df1e8d158616985a68a4b01f46e0451b91ee3b52274c6a91ad9125e2318e82885f1c5474e43a98e4a302a1c4c6cf1fed0d862f08e88865b179480b43298daa380a193c4d11ec10c0638e861e84b3176475c41eb84d63c120e7c4590d7d06762fe8dca8323065447e416b83123bca0a4c0971f0d03fe2ee8f8481a7006c0058009001a222a052c01b1c11026e00d8009001a002c4a2409380363012044c00b1dd5021e2908dcf0e6901a6410887280cf0cd43bd401b803625b2024c35d0589006e00d896880770a6438d401b809200ec3eb803b00362604044808719a9019639284790e3500ee033895d00ca264401d868b00d2022404387c50e121e34812406580d201944c640698092019c4ae8da9068a236a033c98d0126264403280491322006c4c08089010e019c03487d10e12)))) (q (q (ReplayFast.packedGroup 6 0x4947e983090efe3c3c7f18eba9f4f074c7d34fe386de3d827e9cdad075a01ba78dcc9d08f63d1c3bf8777070a3d5c78d85088fc71f8c4ea47fd95162a6454f8a4514ce2a4c34687fc9f9f281c16a89ec986f2a3c5518a6b149239d454b83e7186d3f162d785b10e113f0e1d583f49f7f2a6c35c8a949f730bac15e4f87887611da76ac47b1eae142264ecc9d06a63e1c6db87770f2e3b5474387d106f53ed635c8de89f4b30e43ad8e9b94863a6c5484f878466327476a8f871d753e8e00683d69f431eb44614f91962a39b27c3c3531d0e0da47b0cf8501493b5664e835304660dbc7838ed50a1d38f65558a308e6f1cdc38d4c9d86a63a1c1198e3d193a3d841be43818fa23ddc1c087809ec30d4c7438f85129a3d842864c9d86a63a1c31f837d06a63e141de894d19393e162c085091f03121c244806e993b34ec286800d001217f42b689031f1222ec4418521193a39b24a6c00d001225341ec4f778fa21c227bacef90efd3dbe7b2875f0eb628627b2ca1f0ec62a727b0c7970eed38f61a982331e0e38f42874f5d8122274a7a3ce7f143a1d8c54d4e3d80e238f278dc79706e93c1e243848900d93ace7a78a089ce339c45514e3d87ae0f6c008894c9bf310ec1ed4233846638f4787800b1d6637e41198e3d1e1e002c1b78d431dab0c243bf8eba9bf308cc71e8f0f001609b413a847b1e0e176c30183d10d0636b46a185091bf204d43bf800b04da176c13a86831e363b527a2c4bb07e93c6e13382750f2e15b478cc4770e113c3e0b0815919313c1e75980711c7a004c00783d500ae049c6a14eb38bca3b8a71ec23300263acc71e85db0c063c1c005812302c214346d6841907a53c1e14c82711e0b089c0cc4ef386de0dc40054ebb9ba63aea759c2331d653bae730875f14393b8e13a826d0d053b664e88aa113da0b7c4e88a9715423cc45034ed59cc23aee7468aa29d731f6c3844eb380260f5c1e985db0c06015c21a8df99bf23a1e0b081590a1937e6007800b0126049c136850f0e3206624e9c133024d08ce03989d300ea08cc1be4dc19bf22a847438aa29b7729ac54b8c0f149108ce6dd847b13a601d4039800f0b022aec2848fb90822117409380550466004c1ea86030bb6198c32a8dd50e261e843e283729b77004c6e08dba9d4f31343964d7b890235ea74ecb4b0efd36ee03989d300ea36ec1be4e9b995e2992743c7b3150936ee4e980730026003c69d812700ae0f4a6dacdbb14a134ee2c0850c93a701d414c8db51f720c544e985db0c06198c32a8dd493a736d47dc83090efe11ec00983bd0c7e34ec333865b07aa10d41968db10a1215ec7468a4913a22a745518a8f14d62a5c50383e71cda274c4464e8580ea01cc1bd4d3b9b6a3ee4184877f1a76116c196863f077a3a142b58e8d1d0d3a4e4da872e9d1b1d4c3ad8a9a9bf33a246fc8a9e9d131eb43d88a829ccf0b9c7d64d3b9b6a11ec0098e670a1123f669d88fc9d0f2a845518a850f661cb458a8e709d0b004c6d88e6788220f526ebc7c30b9136d60098db50cc20f5a6dac013077a18fc71e865507a610d41968db51bae15542bd856b1cce2d14741ce2b146939be4db87349ccf390c70a8dd3153e291c53485a71535390e5508aa314b62a143d98dc89baf38f400983d3086a195433186030bb60a6403a8dd70a19371e3968a929b6b16043688dc71b6938f600983d69c5b1d6c54c4e2b8eb628ba702ce0513d9387e03a8dd49c2b1d4c54a4db18b0236c2704c7b304bd381655089d1151e380e0d3825e9bf31ebc5404df7852237d63ee87089be32a344a5898f152a273c50280f313d537865518a690aba2a0a531ca7d0aba298a6efc5e11641376e35c8de69baf0c546eac1e50331374e3a987551539372e542862b14b537262908dd09b8f004c24085091b8310441e946278c4e06626ddc52114f536de28683090efd36d630185db0532004c1e9843508761434232831507f218a40cc4db3909222bc3968a03135e184c5334c098e4630226d8c5091b5f11ec1eb4da9867e016a6d3c43b07a5369616a8fe89b231c9c2654d8f823a04fc18f4d8d801200346c6875910f9363609b805718c21d4c6828d8186d20292261c11d0e42120428585690afe130c25e8d0500123e2456187b11b021dfc6b64d81801200c41918995027604fc79084a70216240c3398fda9ae31d4c6824d6d9a0a35ae3a985fc9acf016c20c8bde9acb0a4c341869b103e22fe4ca88be82af05740ab83209abf09c41bd4d5582ae025c0764d538c82185c5bf872e9aa30a6c1904393890e0e4a6a5c1bb05ca0b0a5fec2e117f934160058d049a931f6c7bb435f851e0d7a6a2c3c5015532b6656877a9a8711ec7dc8dad0a1d2eb625580a3175934fe384870304c6090433182909a7b1c3c5ef881f1ea934ee7f18a309a731b543d44d358e2e0afa697c1af112134b61de8b929a5706dc1614827904e22b2013c0c3004d34a62ea86590c692c363698b0c9a4b12a46cf80c69a3b3c1c2494c518d96314268cc3f1006d341e6818d069a2b17dc31c4d118cba18e2684c2670e11341e0b0846304ea3416004800d1179340e231816104ea002a680c6e50eed33fe3858703049a0a42672c6cb19c933f6210895899f70fc41f98009006d33de006800900160052310cb0f0136188438a84ce99eb016c1e884a299e7) (q (ReplayFast.packedGroup 6 0x8cc64e8afd20ce36ca834c9fd05aa278a6d9c233193a14cc1de837500ca0eb41d585290a6a128424d8afd090e3fdc75d848700220d6c31f836f06d235ec82f800d20ba060c07687010dfa115460485110cd20c541848255033608240db810b1b66097c5155067844a1a1a832ccd504aa3424378906388ca003282fc36f06e200342c086d108c940de33183d4a03b29942ae8a7e9ffb15ec35f4ff782c23ff2570c7270e360a6c14c8e7a80cb08cc81b853300ca2bf41ba901d0c062b84198828d04aa3db61128eba95c308cc81b853306ea407430186550bf214a40328afd08f6416c3ee904b15c20dec39480730246058482f8ff695c32b847b6837aa09701d482550618532070a82fc2250e361a0c378830495c30dec0ae8161098d019680e8663046640dc294853306ea0da482e901d0bf22bf45708064a0bb4174519406586ea08cc82d903706e240742fc803f0a520da429a8183094211043018f4905f604440328533146219541ad83bd0c7e3a4c45a88ad10c22b1479d8755192b29a44f58a050c2626c2032c47b0e4a15f40328c9509912b861128ae0a0bb28c43d98a289af715f46bd4f4985263d22829c3150a213d866c685fc86232bac19e8c00860b0c441828254892f1e4438d437584663d842fc83751dc6414c0098379092e0584006437d82c20df282dc49b190d414e8298233190e14cc82ccf4f1cc22872829c3751ec217e4119905309ee1e7c340505386ea08cc1bc905320af14a464350558eb2286a829c23306ea0de481b853315fa0dd47b085f90d8a1a04341841f04823e1c38490518f8a410a1bcc48706f1413616c8f30a06b1c6c2c6829700d50de6008842106f11dce3e68b5087b33d3c50f4375a09a0f64119877302c20dd4818837d0b2209d413385a91d711dce7b0903507b2058411986030af615a40068f8704da099c7a38aeb04aa1dcc684504f8a5e016a826d03507b205842b687970b020034825cf871a113f8e0368fe287b340d424383ad07b208ca706ca57139a26bc4f480af05ba3832824cdd114b1411e0a08143058140c60399030a06b08cc81a9037990e08ca811c7bb16a13d8611990372046058427b8f61203a2ad4822c4630019391e111800b0bca391a821ca3320831d64504503f864a275a81ec9b7146140ee5028a95153e3cc44e7503999a60af281bc233193a40d62998f469a1309d468450338fae3dca818c07506f940be26387390a2140b608582f8a05717f455b9025801a002c0048f891176220c3d9868d18b617b2811cc9d08f608cc80e8011075a0de280ec23308820f527fec07302b23fde6d685109d3b1f3476e4d07851a3dda5cdcc111bc5224e4498b05173622d4396848f14ad3276119850188820f6a1ecc01106f3144409b8159024d08ce1198c9d06f23a742fc86031dc614041ec83cf1e1e341c7fb901712d13fde6688c99044a0c243418fa38de20952683c47b1a0e1e7c3ce868306221c6a683c47b19a2326411283130d061e6c61645019e560cf419f830700b610d434343d987b205841bc8c9d1d3a17e47718501200a341a280ce9d0bf20de464e83d90f3e1e747aa86830a020c4461643d986f2327480283d89e9326541604e9d86f23a7423d8fa30efe0cf419f83091e92016a7d1cff71d3a0de47d18ffd193a3c3c7ab8d079eaa118c6b58d069fef0de47d18c9d0f3e3fda7fec379193a09d47fbcf571ea93e8e76a8e9d86f2327411983531d0e358c1ec8e9d1eaa118c7d14f558d021a1438a83150a1d3a7613a8ab500d90f66284850d0e2a0c543434379993a08cc1ec85f91dc63a7478783d11eaa0de41ec8e9d079e08cc7878c9d0bf23b8c7aa8497001224a43ac88cc9eab3b8c64c8e49024e015448686830d8a0df274ecc9d07b217e477182331eaa058424b800d12990de63bb8e9d06f13f8e0048ac3001a240c2b68dc91f113d5664e83d90bf208cc1c9894c9c93122472480089c0f056403584890a1525368028fe307a50de63cb837887b3381c1198c9d07b23c3c1be8233193a0f647878e0708f62aec0068ed50f3e3d544a683d49c0f327413a8f551ec136ce54589e90be22fdc6d943d986a63a1c7b083d91f02142424b84631c0e253602c891087b30d4c4a6800d0a1e0f6438a8fe380b225627b0c2751b6f3a7c4884c9d846632743018ff71fc63ff47b087770efe0cf419f833500b610d46db879706f53d861198fe31ec23aea80cc5f51fa614227b0c3691ec13ff603a826d04ce3c1c6d68d630a1e01b4184811d079a3ff280bc00908b6358e2448d629ec33fdc1b78f610b0202927b0c36f1fee17d47e98f609fc73f8c7a38777070a1dfa6cac2971b292d9e5508a4913a227b454b8a6b13660f9c5fe803916cd3cee52189cb1522299479d89aca02b133c26284db0291404e3d68a9b14d22a542d38a469f4f291454989cd1406299c7d389aea023285c80c89b89f4337042b58d05001a00247d085fca01f3dcc02d5005886a0eb41e94fff99a60b027f1cfe306e93ff612a805a9e770f9c79d4fe39fc61e7c7fb85810ada3e1c3cb8d0906e53fe6243848911dd3fde0398dad1d0d3f8e1198fe3090e1224783806b06e53f8e285850902b236b478dc07506e5327664e8f1b1a860c243bf8fe306d23aea7f2c5911cca118c22a83cb075e016c39b8f729fc7327478d82331a86) (ReplayFast.packedGroup 6 0x196c0cb81211cfe11ec6ea90571b663d5c02b80590882439c269873b0a12143c79c8e730b22003c04e80750d8e43ba734c0751cd143be1178684a1cf11ec83e84a6832f048473f84dd1ebe37540cb847b1eae41f284ec47b20fa350c6d680731eb9415e03281211cfe375423d871d1b661ef40298f5700ae25c43d185830b021b4c22b4e7f87ae37563308120929b427454a42a985820aec17780c8846b1c743df82a8824325340908533190d048611a8655024241624e2cdd1144504864a6905b088208d430185f900ca18fc82b8c8708f614d42508afd21c639fc3d5905d0cc643ac35b86d30d8a1b4487390a1048a334c44b8ab700a6144438984571baa04844614897938a1ecc54a8a69139e291c44b89ea938b28f452f8a7d138a225c4f04e7f9cfe43b682a8a9e9cff01944a6905b046a415c64390e315fa128429a84410c0617e431f86630e5a410c45a8ad921d61adc8738e7f21d32a545348c2f148d439e14687c507420e7412a90e721d205c417f50eb8f8a3dcc3d384551f0d43a636986c50da2002c11b50e79ffe0b9c3898e8f00a5438e3928d7b1b1611841fb4e7f848a438c35b86831cfd2dde4308b76a1c71d645058a17185e283a82bd057129943265128a2d21c6288225ec4bd0e3525364a690c9168a3aca808cf4f20223a4a799ca1913963ccc50050e5890215a428450e38aba169a44bc2df07ce225a870c7010745437e35c8b80a1bb137c80f50d78a1a435c09350db948a3ed453350d9953629fc3158a54a1af122428450d588be0fda04bc097006540465bf9010a1a71c4479c50d1943a284c2908a0c8b6316c42d790cf9a7e1a0a866c56f193241e40a786ed21971bbc2e750c9929a4162863c56f0a1a053c2e74ce78182339a1c1c41f070509fe13f82549e670b647994363883e0d8a862c41f0ad61422861ca23146618ac514494d95ba2532860c50b0a1e16046d642fd807a0bf410650bf94ca355c4d649a7949e27841f289a6929b3f044a650bd8cfa088c2869051822e016a7e0c58300e6019402987111f82142c21a8dad0d8a41e24a6c065129a11ec828856d2172142285dc0090236424c02d50b98ada1f0c85090a98d8a1e9a5c0c3e7170141464a6847b1e8e2aec7c382350c0617e436282290d0641448548c990f1e1c2469f828d050e08ba854c6c50d0608a485390a917e941467a386c500ca41443d14b01826a2c0285bc3e7216b22d4859cad911b542c617d8108a15f1f141d086f10f4537ce1f388da93ff27cc65789fe929b08d40328df30e223d1c03b894c9b932b0c0058f890bfa372448150ad8f6617f2855ca53149632bc51b4df3846a37cc55d894c9de304fc77850a9a126115a853c055023601b411750a5815e3a9a757ceaf12f51fc63f88508929b17e4362822912993f8e2c08fe31199428e1ce83a105e235a2850cdad211a16043d34df3846a17e480283d30a12143c02b843b0b02115c6f986d30e361e3c38482871fed04be753812f1ba1427e04d8361128942762908a7ca1370b9415f50998d0209bc343509785aa0b844cd509583560662849c6dd043e1a0a848c12100d534e63918d38a11f06dc15d504b8ad22aa276aced51a86412c253508d88ba36b2845c245058108d611a8c9d15ba0f5c5bd8eb29b5f1d7c50442359b5e08d482c50899cc22a8a843c2d91fd142167a78928845317941148682a10717941118686a0f3045c090907900b542067758a34a0ff2c5478e507d8a12412c287507b9eae19a43618d72a0f33bbc035506f817a23ba11ac065046a41bc362863f1eae0f54815868100ae01642aa857d0e1e24543d587c5146241de39688ad187241cc3ac90759416283c6578a16a0e729a454a8caf148d41be2ee8c5d1eae398a832cb6b1459412e0ad8f5c926b1b3c1438eb8846b08d47b74005822224d4002810c9ce32a743aa8aa296ab2a845038e7113662c1416d8b549d2b27f474a85ec936f26dc517872f115e2fdc5158e6d146540ae7ab83d5088214227fbc233146508d66d782349fcb069c4f54c9d8a66320a39bc2870e11188e2c085832055115e0048126832f14a464141938bce065c00581930da61e8c37f827686eb2a2c5288db51ba108d603282351eae0f541eb866900ae10ec22089711b623f04284812700121b4c14287090f1e0272182ca8d148e2a5454f8a6907ce32ec59142358e461b2c7ab83d507ae1e8c3d4805700b225c437f85830b02049c6f9800f001208d413b86230e3508ce3aa8a2e80cb0194330837500ca41bc24383af0466327457e84a10a5241147fb83ab075a004c33384570e6e0dec198830520c2070c17482bc860b08cc64e8afd06ea01948378487075e41147fb83ad0756115c294873706f60a3424d8ffd0a6a004c00883051fca419239bc66704ce412c39b90610609115e1b7905f20d62b0422b800ca0e315ac232506f80ca08cc2208db29ffb11ec66287211ffa132a830c29320c136ce33083d480cb01941ba8487208a3fdc6d98603046641bc575833d20e22d14571837aa0e309b41338254a0cb121c2888315061209543809064a0df36cc119844106ea01941d683ab090e41147fb83cf1d76121c1b7905f001a11542398511026e154a822c3af075a121c3438ee3156a0c542888161208941b639384c4a0d70dbc2c0800c9b6701941d783ad06ea))) (q (q (ReplayFast.packedGroup 6 0x18f239dc2210331064e23d83d70cc211ec0c983d68a07230c45488831c0622020fdc1fb04ed0efe7f289ce8327195404e847b0326401424084e51fc6122438a80f50c7e312c1df88c3115222ac03688cd00de331c00a8da507ce1ccc45a8ad90eaa22ec6a38680877f02740c9847b200a12042728c4b00ca0cb41df43e58fb62f521dfc48108f613948778eba83271954301848908f603d404e83bd0c7e0f4c8028057019a064c1df8fe30a06230c0188903115200cc036806f1b4a1ccc4578b8f07ca2294085817d11dd140e04e847b200a3f8c1e9843b00b2015c24083f90e321c5407a80650a060d643ed8bd50ad6415a281cfe30e321c5418d8e130a063c142e486ed20e10efe0c9848908f60ef431f83bf118601b4466806f00d623243d98dc8877f11ec0c99005013a0cb475d819308f60f4c21d90050c061c643888715013a01947e08b2700a61f142c0905683270274625809d0efe0cd43bb87ab08f603d424483d300ae03341de863f0326230c0188903115200cc0358ea7015e060c08588a48327120423d809d0efe0cd43bb87ab01ea12241e98057019a401430183bd0c7e0cb456e8663007e0efc2aa8faf0326042c068873b115a39bc6e38a4514ce2a847da8a988e77155461c84b314ca1d6c535419396ce28c40c98e6e893f27fc4fb43bf807e120423d8489019a1434091830f030603b4085848109121c6438a8e7316cd064e45788b5171e21844d390c91e750486116832081eb02740328293024203d422084a115fa26547058f4881eb048423d809d052603d41df8193093e1d1c39d83d5057e1c6c02c818d0cce07020c9c0f50cb6048423d84a7017a407c39e809d01ea0efc0328f5707aa40ac4b8819310f62084732487b8e4215ec1fb81490995208607a809d0242059c23d83bf00ca40ac7ab819311cd1a4e5218a910d263cea0c9c55508f63ce425380bd203e0a4c38e90e30b021c6c0c988ab1116229400a85e711ae0f9c74b887b15b2236c3338c6e83271c7419681928e7b048407a84dd1ebe0314032847b21ba02741df8f5707aa40ac79c8059087615ac39e86670faa07047298cb88e7b0a4c005822706320cbc3ea8cb8877f0a4c2fc860307a21c6c39e8c4e81eb02740b3812108f60a4c03283bd01ea127c1df8f5707aa40ac6b18059087620845708afb1bee01b41188319065e23ba6fbc47b1e72059c14985e1097a1c6c0b484ed0c4a164403a8bb71bee06b41e14bb785260cbc7334afb9e722edc2ee8afb097a1642570c2930c7e19a45709065033606b44618883119a382446450658cd20f0c2768cef8afa3aea570c293065a230c44188cd11921ecc12f819b213623ba410c12108f603d404e849f077e40ac0b388210cba41ec566c56d1d752086032812108f6027407a849f077e134486e8f571ac640ac79c816721de2084473c32d1d7520862aa90fc877f180c1e88f4881eb02740b3812108f601941de863f094e407c05180c5017a41941df86551eae0f548158f3900b210ec747865d20f603d42f08acd00da43d207ac65d052618fc38d816915c218946e0859100ea37dc19788e7059e33bc4e68a9f148a2a2c5338a99140626bc01c868d01b217b407a8821112933be39688af17ee43e44e78a69148e281467789b0a1f33a5487c8e6d135228fc4e38cef14c143e65218a65135a33bc4e550f5919a01bc81243bfa0ca048423d84a7017a031480f809d02ce01941de863f21ea0efc21a8f390a12155487c88c300da233403788c9114a1ecc6b890fb911601bc03688ab21c643ec67b50f9813a048423d863f077a01940b3901f094e031405e906521ea0efc21a803d0cd23ce487c832d1b623aea87bc68d145d0efe149899500b60c6411082251186220c46688c9111622ec7c883bea1eb0a4c2fc860307a22fd44ca90f4a0cb048423d84a7017a0314051901f013a059c032863f21ee43fc32e8f5707aa40ac79c90e521de10ec83288c3115601b44528881002a235c7d08cef81b233ba832c56b20ca002c37f8287197143fe23d84a721ee02f480f8f570cd200f48158f3921ca43bc2aa856b21f243f646188ab00da229444580151f4243ee5e180d911ad43e614981ad0016089c0ec828506320adc10650f7817a031414983d1132a016c87ac319044a08847e9c8cd1cff1d5445d4121990e02741498065024239fc1eb85f9097a3f4c33084e4897b120425e85089fa7019404e812107ae0f4c02b86030bf23f4c87781671d7543ce16081070575437e54f8aa3152a29a454d8a4721be1cb2878c07503c943be2b680530e2214227e9cfe31ac616ac196806f1fa539fe73f83d6a1cf148452a50d9915e2e3c86c50658526178400581df044e09dc19086250a061c6a82bc00b1e0a3a2c132870886eb0dd45464fe3824615bc2864e7f8cc239fa782cf0500153f4e84c80a49cff180c04e80650242358c0b3829307a6015c2d58b271d76358c19688ee9ce728c45178e73039206644774e738e5a22d456c9064964f0f4c21d8dd720ba2c9a2d5c293065e2f342d54b279f820f4c21d86030bf202746b18065077a18fc593871b0a121e642c0878f1fc61c2469f800b04ca0662593c63f0e223fe402985810a062c9c6e44dd78ada375a0cbc6c51acd0486149843506a6265430183191b563d2409285f3044a08847e9409d8242) (ReplayFast.packedGroup 6 0xeb41d78193090e143c08e8f39002601940b487ab06a6370447e8fa1050e09f449a843b0b6e32241d0427d86ea0d4c6e0856900263e8447e82870f5615541de863f04fa37e4339427d86ea004c1a98fa111fa0a1c3d58065079619a402d8c8904fa081c1ce437586a6004c30183cd04fa016a1a9c5810ada003482e8f870e6d09f647e8fa1191209fa0b4c191090e0eb4287811d075e064c1a9857d0ada3ce42c0800d1f0e23a41d5801100ca0ef431f87370da63ebc13e865d0e4618f40e4826b1aaa0dd40b484e5007e0a4c066810b207a28c4396825f21b10dd632e8bd1075a121c287811d075e0f2c02d8375061a05a212fc72d115e22b45fb8ac504be29844fe8cdb13510dd639d8cd484fb1cdc4748555077a18fc13e8375153e30663968bf5915a30e4839437586ea2fd454c8a93148a295c6488a8097eb1cb47c88a2e84fb23a436983af079619a402d827d0e1207ec3c7830d0e3525a63aa90be91d30f3402d821d0c061b4c140870904aa1e3c186882a9073265418c473ba0c20c6213fc21d04fd130e6ab899e83f708740fd825488ab0b644dd443588aa118c384435383220eb41d78ebb0327121c79c8383213200320c8c191032610d40c88cf9013a064c1a98ee11e720644261873b0b021fe4005482b8bf21c6a3fcc71d0f7a386a39dc3531d7517c63498a6489873b846b18fd286a706440c98353086b142421a8db2877f39ec732435380ca027423483bf0322064c04e86611eae0f5c287830f0d0a1b143768c1b06a512f634383170e350efe032809d189e06443bf83530e3a1ef447443538322198404e8f5712d106461df84bd0326027403284c30322142c66685f1061e0cc457d88fc8323019404e8193097a0efc26187ab08d206441a98d630a1e3ce4036830f0d0a1ddc3628fa086a71eac21a83531832322447e856d20b90646032809d032612f41df84c30f5617e43bb819117ea23f421a8c8889871eac6278781098617d466688c3119a08943d68afb1179130e62784c31ac63ce446188cd00da1ecc7d0856d1191130e62787ab0a0a0c6c18e829b045619f40358aff1f410efe032809d097a1cec2348193077e30dc81b84351ac6143c18786850d8a1bb445e8777111d11a619685050241100e38b85051bd90efe261873b0aaa12f41df8193013a03d403283bd0c7e313c61b9037086a358c79c877f118622a4415883900da222c45588cd110601bc3fc872f116a22b44308c3911ae1d4c45e857d0ada33dc46483e717860f7c591840308d22b5a627c2991bb930de1df86690987198c30185f90e7612f41df8193013a019431f84c31e5630dc14c822d1c26066261bc383186e25a428285b1063525a66b18968986f1b142c1857d16d608a400a88c31116220445583e70e5a22d485988d6898717e439d84bd03260274032819117ea10d42829005024232145fa85050b620c84261822502be01ac02d813f014116c614d896889872fd42828383185a0c84112822b0cfa016c80b8333098604fc73285b1094d2fd6287830f0d0d06460c985f90706027436285830ada2dac34182291f0e01b40c88225185a359c3c78333219d048614c812096d7160c14d81250042405a39dc1930a1210d481b873b01ea12f404e8193199a089428581230a12107c1df8065077a18fc5b58319184a41847d14b6b8bea2ca4198824f164e17945f38e8b00152c9e46188a91106222c4408e6f034e41fa57dc6c520111cee04e84bd0326333411285f90d06180c7d184bd013a064c284841f0a16048c66682250bf21a0c2fb86030bea2ca4198873b11dd12f625e87ab0eee2daa3fec2910e1119ce38486b7186e404c3fe44bd877e2bec33984bd03260274032863f164e1554770850f1e722dac5fa83d70efe2dec60c830f0dda1bfc627800b0af628d4518872d1f4a22b2627c1d904ed2fd657d84bd01ea18fc1de8e051c5a1d6c54489e71c06272a5b5cafb1d7526de4db89fe964f12f40c9902a95f719cc25e8193013a0194860812315f63d5c6d8800b0da6089c0ec828504ed2bee25e83bf0cd11cde36987c50e6d27fe54c89f78eaa2a7a339c193013a40647708d63117627fc04e8193097a40647708d6300da0ef431f856d15ba188a25ec3bf0326027407a863f0bf2180c4fb800f0532198c01f8b2718de1ddc5a28c4b0efe1eac191833d067e2fd457d8faf200a03342878f39061e06640e490f10532164417d84bd0222313c7168e93116a2b645168b6b13ce295433989ac989f313c5504c6f877e17e430189f70cc62c9c75d4c4f93da296c33989b2964f02740c982990e363f0459385810ada1e3c5eacf8720ad2c9e14c850915f636b41108e1e95f71424285843515c3047402d49f78326027480c8ee11ac622ec4fb89ff8eb622f24fbcc7b134f1d5446643bf877e1954313482182460c82313c65d20f517c60c9809d199a0cf43bf43bf8326027407a80650c7e195432e83d71eae0f548158d431ac63ce402c81c7104217c414c85e1077e1dfc38d830f0c4d0efe0c98655013a40ac03288211d75097e12f85ed0d1a0efa473c5e1007521ee54c8a8913ce272c50081a70fed17c61de88c3115201b44418881034e0b7c2f88b05116a1cbc3d58fa118321e02410cf571ac60ef431f872321de2f446d886cb0afa1edc7e1862306c201b239ec45f08c6)) (q (ReplayFast.packedGroup 6 0x1b4c14088b09057180c04e815502d2110480283d3090e0eac28881370246016c41c833d18021bf4376882b19a920e604e8169088240140aa83d3090e144409b85f900b6419c75d4305937e074c4fa41e59532374452a40f588e641c204ec15500ca027407a871d00a503d60b4853301ea3aea0c8cf490526090c41c40f5813a19847ab847b02aa14440b48441198236cc2998afd00ca2ad4568909920ce1b1c3788245001a053c0c89080813b07940b4853301ea0274100cf4703f71b1455a409d80ca05540f28169088202747b480f5075a09fc57e86690516126c6bd805308f614446aa85290e261c3c29984a1077a18fc8338123136e417400686d3043a07ec13b8337039207fc10089ff021a1cb471e8305115e22b45fb8ac51d2a1d541648a6501b226b213fc6d10f4e1bf423240f582d211041ea809d82d214cc1e780f50a5201940f2849b21c6027430185f915fa128429a815508820ef431f80530cc61c4c630803f1aaa049427f812320ce09fc82e8183021621cc11081990392225c74989fe91971d5454c4897916a218456c8f3b0eaa29a45238c0f152921ce44088d7002a22ac461888b115242dc75a427f8c7e43ac43d827f0d6e1b4411080d319ee2b0c4558c2f112e2dfc74941e582d214a42998afd0a6a126c23d81550882019446581e51ed21314387871310e60eb4288902f20ce19a409189b71ce22c9e3a98a32936f0a2c64490a306321bf4376882b843a418a0f2c8cb02d214a42998afd093611ec0aa844100ca17e43018663079e02744db8511024a048c4158713159a08840cc887b03ca1f7403a8bd4959b00dc01984c6936f13fc0e78c610989232e0b485330a52370457e863f159a21cc465823321bd232e1d783ad20ce4202439cacd02d214cc43985291b82110403283bd0c7e027407a9037136e14cc2948dc115fa089446587170bca3e640928b26959b05a429988730a522bf423d815500ca2b341d683af0a2219a475d828d15a2398c12290a2959b21cc0b485290a66370457e8535088201941de863f013a03d481b8c89159a2d9c18d8319024a08842814b678606418414c829b04fe01bc6f8806b204a230a566cc89044a313c0e1887a90e705a429980650bf20f3c04e88731d76232e2998afd0d0e13fc6e485b11f3121ee1468c8904a921ce2998f6d15f920ae465829b10551d0e33083da86c70914343435399120c720c8c3a10e860e6a0aac19102d213dc22080650cc236cc7b48cc107b6126c299835302aa15fc6378ffc86a71ef464b415582d20644330844107b614cc75d81690322198422083db0a5214cc57e8cc11b6613dc0328ab515a20d8c73186f1044a09142c881551905097e5a28672832321cc1a98191193a01940b484f915d6097c6a38f6f0be30cf4592425f90e605a41a9852d0a722bac12f8c9d032213e422080650be121ce0b483530a5a2bac0c885810b061edc7c3800d0da621ca2f8c3db002215541de863f0cc619545a284e51f5e3dbc01f833d1b56033417d811116ce1d6c2f8435386a63274677435382d2110412f887b0aa6050464e81910a263aec2c085831f0e0d4c006873707b600441de863f0c06198c7a3803f09ca15547a48e5b05f604344e289e914ae299c5018fbd135d25a63948de290f73274566425f993a05a42998f4702d214cc24d8191193a0eac12f8d7b1d75097e032816909f22bf47cc82930a6606441e78529094214d424d8c9d002215541de863f1cb637b42c085830c463e1c1a986d30e6e0a0410e8faf04ee0c740e4832304be19740ff820113fe04443968305115e22b45fb8c3912d23a5212fc03f10f6042c81e825f146137b60b485331d7632760c883af002605a427b8441077a18fc56883632132336c0068c9d1bda256402a82450aa6398c3bc4ded8b06144c1128aeb1b82390c3a98ddda0922a7a64ec19102d213dc1d7909906c600342c1853315a22bf41208245044a05540328e6319070e84840419182d213e427a84410a2601941de863f013a31840c88c83193a2bac299882b067a372414d8c011206230c3d58dd0990711041e9844109f2318482d84f515fa14a46e48f99053640dc1de863f1196320a6e4c29904420c82641c06d0c460efa465c63f1056195414c900d1116230c73d88cd1192220445580150f660f9c85a872c832305a4032809d01ea13dc28983bd0c7e11a40c887170536232c806868711860b541128afd1626240a0c8c44109f2318427a83211056089457e8c8282d306440b483ad090e14226e3c7d5218d36c606489309a8f15ec2bf800c99f3134c7fe4cdb8ad615bc0064cc7a1ce29fa65cc293065e0ba464dc31904c60e72648ca431396279c52a8907135909fe644827f00b505a60b48cf91921325e38e8c96992306441d683af032632447a34c978b02160c3d186d3001932460b48cf902d206441d783ad090e3ce40c98ebb0b021fe4006430d861a418412a4c6fa1323aea61bc713063105a60c883ad090e05a42844c1b9486272c41989ac8e77325c2e5416983220eb4243801102d21cec2878f391ee924d68098a9921b62a4a474c72319351cee0c88169075a0ebc0c98f468ce728c42d3ca350f6228a213eca2f144228942d38a2c82d305a463d827c86eb276c0d389be84fb06441d68169075e064c13e83351d0509f63bf81698322) (ReplayFast.packedGroup 6 0x28b44dd8f3113e10ad62c08b1684b3198c0ab80650c7e18340cd82590f8a1bb41898293037a06d457e849705720ad427e8ca70f223fe438d4ca785261eac19084f90f521c946aa85c714621cb422a87550c062a5464eca4707ce29a222ac4551521180e45a8ad90eaa2a544e78a4711b6281227ec293061e08c4783871b0f1e180a24bc2930bf2049427e84ff0e361c943c88319046201d403683fb07750c4e3e287c30cc6246418981bf15fa0a64726831f063213f424b43138cc624643e187ab049e06cc39d8c9d043611ec1ad87910f2e0dbc1b882210e360034189841b0a21096612c89fe98371b4438447fd8da21e9a12cc0650c1a198c0ab863f04b206f40da8b9b0ffa2654197843d086e4174313872d116a2b6460d836f06e20a4438486b716361b4482f8fe901a600246c2888098370a4c331863f0642049427c81230f4e1adc36986d11fd225f46c280d28ffb0a4c2fc811d09f213f402d871b087a306c1b783690f361ff260dc3190f4e1b4c11842598cc6055c48c8c1b04b206fc57e829908e2050c726805b06d210f4190873709f2048c65387a688e30a6418f8319023a0dbc1b48ef300b60a4436884710e110966331891902ae092412781b30e76086c64e835b06de0da41b8825920ba088212cc00d0da2106c384845304b1327648c815509f22fca60dc663123215b45cd8249049e2fcc1b7836906e22f940524bf386321c4c029415780ca055c5f985d70c1a306c1888c978bae198c37689190d050c46188877699070cf45754c6f801223ba5f9cbf31e06055a616c8ad1f4a1d6c80e421b8536086a60dc167037a2baa5f9c157168a38aa5b3cafd095523de14981250c0617d22f5c4870b63142c284811d082a016a27ac1250bea3e6418d851115fa2e6c0a184370aa5055e032863f0cc63aec2eb89af04f2055c6828a971542292427a85550ade15fc6e0801714d513d62eb89af04f2341409184f5052618340de81b517e612042858c2d0a221064210805b18c223dc45e44f58bae26bc13c8d05024616c409084f48b630d6c1b388fd1db113d63068155923205540df415782ae3aec2eb866300ca16c4149860d037a2d9c2bf81f1067226546b384190dde111c39484f50e3516c62eb8279135e250456886870a0a35ac0b081210b620c820abcebb0bae09e44d7866300ca18fc2f588330246055c149860d037a06d45f984810a16144461688d315fa10642108c610aa6230c47bc15d11ed055e2eb89af04f220cc30681230bae066c48c8ad10d0e306c20c81bf00b631bc14c81211b1e33440ab836702a621cc0254c6f9232306c0df805b0532050c18f4c1b849e06cc18f829b118520ce0048ac28bd73aec2eb866300ca18fc2f5860d033606f40da88331b821eb45cd85f5181f0e4c4664833852620cc5b38bf397e6121c244806a97e71ca46164b678bae09e44d78d6a90670a4c2eb8279135e12046668753152a273c52385fd140a048c0e985111066106421089b100b601ac07188f7828202822f5cebb0bae09e44d7866316ce370447e87ad11ee2a544e78a470bfa0b7c091836702ea2ea40b180d11ac217ac45680e31872370c5344b6796ce3aea5d1c6830d6e2e8a5eac71906412e8e45a8ad90ea643a213cc6c904f12e6e295904e96cf385431f872d115a2b1433180650bae26bc30689b5033624643a98683139e27ac50286c903a61fdc2fe82c50646048c1ad831c956b073c26749b7801a1afc7e549af883e1b1c340480386ca200a235c4a308d612aa4d6c29308f6003c09285f5017a180c29881bd1e9125a67cc8afc9163106c03747458836003239dc0590e89189e5d18d3e8c07144421b89950bf336ac18f826d046117ae3d68a59152a273c52389b105be00e45fe80af17e5012e5498a57139a29144f48a03135e0b440e9804a8a031364263c17d0e7511564e58a0103a6306a1f6c24f06b1088646b888b118641344404169890214440928221043a00dc1f6827e82ab093c18e40658006196c001815500ca05a4391805284ff121c00681230a2105a60b484550a66110413f83da88ab000c13f86271d7509fe32a8002813b0cf45714003813a000c2808168846f1b4c3d342018e42133a001c00302d2110404e8742800709fc6ea83ab075a121c008809d02aa05a428982010a7214b42888739024e053c11b88512046139400883bd0c7e198c3db8ae3007e000c19180cd021611547064237813a05a4100827f1baa131c3018013075a2bac0088539090e0554288812700e21ca411b85eb15a209143bc42378c0617e411b844112d22e6c66a8002898f05a4220860304fe37541d68201002214e424381550a22049c5a2814f0e7214b41d5809d099e40bc38984ef098e03343318872912f39dc51a4873807e42c2263cc1121e5080613f8dd50402131a22aca2313e2115458944c784fe37541d6848702aa14440088169026e049c0a7809d0882016c1d580130c0617e42898065077a18fc26385eb156a2b443788245074221ca263c511026e049c03880730882016c28983bd046e1b8c2638873051a0954669896890e723f44e28a30898f110409b855300b61ce426385bb0b723dcc8404839932a0a4c15448018e422002415c5c1074109fe04e815502d211040328663105640141e9805300260eac630827f03c604dc091800d00b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x173c0bc8131134213aa7d8c5e5135e3ec400542078282411c10382bc99fb004c2f18cfc938b27145108fc1878a288a7dac8ef014a3ec636482289f4b1f6c61442fd85fa3baa6ccc5e308420eec6cc8bde9f4711ec02c852917520e4c8668f5d1f613e460368f489f1706ac11182549f0f0bc40be83a49f0b178c210891c9eeb1f6c0ba8c289c870a5c7214f4980d601bc0188035041a0b9405242fd8aaa055c31f82fd0d161a74668872d115e2fdc3a98a8d1c2b291c65e8a589adb04745cd8603174704ec2e742fd82ae0bf4447c753151921b620c832c89eb10640a0805a85fb055c738886d174638542aa8cd11db2089402c82fd0bca06ac14c8eef212a21ec7a442fd8aaa334476c828b044a016423d8f5f111e049414d84f504361444198824f083e1f7423b8d09109e02dc0f382fc974711ec2aa8f5f0a522ea486285f5199a04740918f3b11de14a423d8ed9051608940328ded0fb60cc443d8207074a05f40638fb090db18fc738855517461cb44578b8f116a2b644368d6d1f0a33327b6c9030a4223226b6c5551ebe35b4116822b1f0a3dd42a984191ed93e1624087531bc13dd60a0811d0a22107c447884f853613d442780089adb15547af8d6d0aa6106419686870e2a3db62888125111d35b608e8143063e086c38b8299135e09e40358d6c9ebf178c21089af04f209fa484c90900b53cce08e8510917f0a4c45f805a90db1cec14583930bea21b45208a53129a2bc2436c22500b23ccc47785e505323bbc84a86b710d92e8e03285551ce218fc7af8b9b199a1c54240872d12da08b45d14f5f9bda08941458ad11e662c9a7a4c6b7039238f46a94f3b8bca09e40054f3399123cac12e44fb8e2a13ec8334f2b84aa086c0cd81ab0cf222aa6f6c4751bd93b6619b828b044a06dc12a4eb598221dea749c1231f321152745c481024a0a6c27a8bdb064215fc115800897cf179414c8be69cef0a6c27a4e7386ca0d9c41948c3865a04944614e7182ae19a2668cafd19a1274e64c83930ce61fac83c89d29cdf00244be4da99c1620246d44e6798221dfa721c091058138b640f900e9bef334c1498df71571387e7758753146617f43ed8c891c271b24143836510260e82706c9950526382e18d8df7863204746fb4e098ebe3e2a702c69b00ca37b2701c1d3140924862f189209bf310c42f64df7844a016a6f6c69b083214ac2234dd5805e00b430d4dc995d6333206bc52d01ad369620c84469af718fc1de8d89000534fe121819e9a772d145154cef968a28b2670c14f19ab04c40bf4c23834e149a5f9c4d1094511be50b86b91431055e2378b4502ad19ce05e87ea82af28d423781570f562d443ef8672932f0b3c5b389968c4f01cc2b78dfa82af11bc58386a702ae189c5f985d70c1a06f40da8aeb12b23cac20c8c1097e72fcc780846e97e711bc3538157168a198c516875b1e65189e23786a702ae198c583863f0c4e1a9c2eb860d192e1ddc600824f15d5189e80886268fbf1a9c29687de96cf02fc1614aaf88f62aba4f9c1370a211e4e4ec82d513e5141e61189da88df141c583863f0cc61e4c2eb869708de27445248b670c1a066c0de81b512b21064210805b19c222f4244811b01721c6c05080d115422a5c503872903a60b640708807007226ca5b3caa30cc62a8434b8b070c7e27444f68a1f064a175c30682df03362d3a434cda305891fb623d80c516cd109e3f68869084d11be2838eea884f1024205842708dd2f3623d852921b92c1e2ff80028f27141c7a3462795262a644e689e91406286c168856303a60d745834603999a143438c86018cee0c7a2fdc3310b8f091c18c450782ae125e34b8eba85ff0e741d0817705fd115657e8c9883c70c4c2fd870f00a615b40f1832f179a2ae46b490ae83c71c3c02986630c7e15b482e857d03c505560aa8a4683c7078c4ff43138e1e198c22a835b06d2329c15a87ab207a0c4c51844558bb61764387863f00a616042c1857d08aa1f1470d87a31e422adc069800919ee1adc6d2849688ab176438b8455024a3e6418d835900ae050c238c4251ac511562ed85d900da029212cd05d03c71cb45178a2d0c061d5464e4155946e148451e404b84b2055c032860d009606d40aa836f06d20dc40f18309a02e17d20f1c8b101490556032860d009606d40de829304b2055c0aa8995065e0c2437e844703c60c841188f070e361e3c28541e3932a104419781b5024a048c18781e28613055c18483210462189c78384330a1d0c260928123061e22c40f1c66303c60294369806d04ee1054380860082ab0a4c2fc8319024a047411888b100b63c1c036871b082a0eec39283fa80970194306819b04b2198c0ab863f123205540df800f053211c418487ab0f8a0fb408e8d8f06421e443cb837114661c6c64c82fb090203b42e3804b0eaa1152184c1bf1232141c1b783690612329c1488d3b0da211443844507830e0a64190811d02460fb427e800b0b021ff227ec6d3050e09da238c29900ca11c418c831f0dfa1e4408e871b00b6141c22341558cc624640ab8249049e06cc10d81e31162329c0aa8bf309fa056c3c987c504ee0292653c36f06d22b0e1b880a4916322c47c244fd9232086c31f815506322fcc0ad8713086a15f470d87a31fd2034c561897d001a33dc35b82d9092f1ccc5c088aa8627) (q (ReplayFast.packedGroup 6 0x173c2e4817509a229a4617889917ee35ec3398ef9175111a65238529152a322419782fd08ea27ac53485cf185e05f456c89b1116a2ff2153ce0517523224669813506ae207c7d14179800623f43d68dc10f56055c5238669051e2a5431f8f87136205e42aa85690ad615bc53485fd07ce09f41ce83651dd509f61678733140a22b461c8e9682f3000c47e8dc102ae035c3348ebb0f5a1eac1478f870a5211ec1c98ba9205605e462d825f9e6a1faa0bcc28f0bea11a428f40d780060a9c12f82a7168a05e42b482a70aaa035c001827d0f5625e2153c1790aaa000c31f8dc10ad224d400181791b8215ac2b78e051c3d05e600182a702f2097a27dc6af068e1e020bcc2a701ae000c3d584fb0eee1bdc0bc8b7c89f71eac3578776854f3bac00187ad14b22a5447e8dc101ae1eac2fa8e71051e291c27d851f0d2a11d41f285cf090243940ba85b1087210444668eb90bfa0a6411382750bee0c642808323065e0e4401e89b113d608340578bfd05c2066c15388ae8d2b016c08e81791bf61144286451f8bea38141c98ccd00b632244668719023a08b418f44fb800623f43d68e71051e035c2fa83311d7611a602a881f1f16303a218c00d1f1108f640f86c91d3d04be64483650741035e00180d70a5a097a06bceeb0a26055c00187b10f5a1eac06b8aeb0a5a30c453d8a7d149e28f44f089fb19ba351445740d782ae19a428987ab1b8223f454a8a8d148e2964297852b17360a3c64483c51f0e00f44d880c713d63f4c17281b7008e0d9416181e7001e0322063cbfd015e3114457404785ca06dc106400380063c040ab80d70006011c234863f018e2dec71540c78e5a1554456812f116e222461c88af17ee1d9c3ad8c15130e295474d8679197a15a411e80c6808f035c0ab846901ae011c7b740c794fe3b4434a8d451142148c4024047800618fc0ab80d709f617d4023847b193214241bb8c4b023a3d5c37a84a30fd6059c063872d09aa30b2023c63f025e312c396875b115e2fdc60a8767130e29fc52a8679197a08f421885230a3e011a27dc5130a661cb421884698eb62a22218c8af171e04bc3ad8af114a904be3ad8a4281af298c3c3800302ae035c0978d3a87032bac27b84f909f504be677863f111e1a64032812f16f61dfc3bb87eb0dfa04fc6d2805b067a36ba097c66b0ece18fc1c0875f11c2258c5058a0d0e5a0f1433c88af025e37445fb843119790e0631f888f0d3201944c2872d115e22d445688b717ee2e3c56c8b85187222247578381215612042bf8fb10f1611a43648c711a8e240a3c5c057083236646b1890288d331546d48f550842240c80b822b190a086a1c0c9851c1218fc60a86990cd61d9c7528bf307021e2c1ad846910121bb44bc48098d3231546d4880900ae10646fa8d6687031adc1c0805700b210646b38b331beb358c2f188aa87031a6462a8da91eaa107c23b838114412fce5788cbd167e148c5f94c558e2e1a0c185877e930b1a643e78e05190a1e02447c6990a262bac29984f709f21cb44578b8f1bea13ee19e822520ce1c5c18f40d78f0e000c73881571a7633bc31f8a3909f619ac3b380d70e5a22bc45688b717ee30e44448c151d5e1d7c704888f141628341e28cbd0cf23b4462a488f94721a643bb877f0dda26141c9888f0bea2f9c2408fd7002913ee39688af171e144c27d8df58ebe30665058af114191e1e3c38a639e02000a3c3c157000639c469d85550f0e28e634c806508f614cc64c85090efe0e4c3bb87eb08321bb42f99079067a3d723c3c63f0d32019460c878701ae298a3c3c63f0e5a22d456c8861115e2e3c5fb866b0ece305406b8a391d8e1e1c7048c2f14960f1433c8cbd1d4a31560978bf2947328e42ae8a3c89f72bac34c84fb111d30662aa8699090230642998c990a12128c3f5841909aa399c79a4c198aaa1cb44578b8f17ee12043358767182a223c3af8a0b141a258c1e2867915e232f4097843188622fce11e80469343020403e85a4911f1a647af8dc9067a0a2c1128f8b1e56086c48140039d763f2c0ab888f00063baa1c2c52908f6128c3f580c5103e016c4e9828b1f890bf629490e51eae2fca001c63f18aa268417e863f0ea62a5439688af116a22b45fb8ad9187235ec1cd907300063a2c4668be702421b940918fb08007000c3a982fd0c7e1cb44568c391ce2268454a88af17ee35ec45a8ad9073641cc45b888906b61e2c35b8385183223342fa9003202e0d945194c198bca08b4599829917da1a0c20f80550d1633442f7857f0336024c78243859506144c57e859f0d3a0a2c1128eef08ce23343848df5070a086a1cdc47b0842366408e85350a1d0c3e23d828f061e3fe427682f119120e6c08187ea861f1a6c20c8971088e1a1418786fd2145000e4d082fd02ae11ec294800317e618fc3a98c1897e714a423d8bf29d8f020403d897307ce102a001c0031eae3b1c40f4ffd9912382a7fcc47b094526864d08fca9fcb38147e9c28f05ca1f6c669839c9c0b11d470249a18cd6055c31f87531202263c5468a4714b226841e286790e5a08f44578b8f15e204bc218804685fb0bf47e5c753153d3b6637b869d02f2207a70ac69d1db1316e2948ded0fd63d74062881f2199230e461851085fb0bf475d4337866e06dc14982ba9343316c70a44eb9eae1faa0bccb9b0b92) (ReplayFast.packedGroup 6 0x67e06180bd007a23bc10682ad1cbd063638787130d020b04210906e808f000c362863f008e1bd437c881f0d3a1a6c103872d115a30e42468915068606341728c29073a04e41b582c3035a067c3d082b50aaa1fc6004800d0fe1067e38982bc831b24b4362891506aa24d44be8829038206340cf8689083e002c27ec36b09f925f61a18915130a1e8c15a899706b60dac004897d01a63cc47f449858e221c4c7ff81331de21e742854935868604f41d283a1059e0d6c81d8759142e26e479889ee925b0da470649218e2602fc7dc487b86e2081c3d082b50aaa41ac00487f199ee3f5c069476f8ede1d6486842078afa3732023c04700061b14103848d0f8a24547d88669051e1c243f8805708ee3e0455d47f18d8a1f1448a87f1111e0d0443d81811851223e0cb888f00b524561b685830f4d238624389208fe30da439f8df70e1e1c4420c87f0891b011c00183550c7e288c39688af171e242c470848d2185242e248849302aa0f146da8a8c91c328845788a2a9143160c703487b8d8a3bbc0db828b114226bc341868121260914210887b1e91228617585e31a6a02d47c8487b8912390c00485830a1521b6388879d10a6142a1cdc0650d8a065c02d870f083236947aa86fd0f45081e023800306aa1b14103873b0f8a0e6c4368143027a30a443d86830d0213dc3d3890d06da3ec2436c73b032e223c2a9439b86d21e9c27c8ab886ab1edc1cd4207840e288a105c3711de600340048902840f011c39d80030d8a18fc334872d115e2e3c1aa84ef041633f4436814311421a0c4708295040d23860a1822f00da0a5c10348a182861c5c103486d8e7633f431f872d115e2e3c28986c5032e154c38787150e2e179420c89110d0a014c6c5822f09f201b407588e10141082e149820b0286081a105c73b0d8a065c2a9870f0e2a179420c8685045621b41b8820b056a0292436c1970bc61794387807700a615542c18fdb001243ea1aac73b05d6228467e83550282050c09e82c3035a0824088810909ca038401943558e7633f417586c5032e154c1aa87170bca106415d8fb90d0a21b40b548a1852622840a081431f71228614982eb0e76144c36281970aa61c3c38a85e5083210f434288a10786238605184909143081410487090416014c6c585831f5e1394813488f8e1e106448a487b8e2e17940e0904690db02d403648138b060292105c79718f21442023c0030d8a15b43e18e050f4e1e8438787131db226bc771868310260da4669816b0cd20aec105804690271f0c362856d0f421c4c3878fdd0f4e249477186830842214c28588131445214e83c831506e5204e2898b9b048a090c15d82c1059e028c6524809844a1e1c56888bc8f1741f43f545ef8d4614e4577877a803b17bc00e85ec8f0f089410d469584d6063c0f345f3824a01ba25bc11d1c0222fa1cdc90b06990bf648e8cd08357264457e4157827204ec15e400380062d143c540038356055c0018a8f154218fc55182fd1b821cb44578bf71af61e2c7308aa1151e2a5c5518a491b822a1439688af171e214c52d88ad187215541cd8caf14d50e6e5518aa11b821cb445a8ad90af615fc68283651ba60e6c3648e8b17ce22f219bc7091e461a1217ec003154639847388003035615ac2b78d05050a2a842b485550c7e1e2c3ed836505fa1ccc16783a3073a05f419789b305c227b217ec36514922a5c53583e7120a264c45a88ad15b230e44318dbb07be12dc35b81c904ee08ac5038a9d0d762b5a153c2d9140d06ae3c58b450355097e3e88781074a05dc5be41ab80062a8c73080030f16055c5508a970c7e1e1c3d58dc103561a5423d8c990a1219a452482fd1eae0a3c535833713da097c64482a708ea10e40be8eb913661adc5c08bfc84bf0cdc7c3825e866f048c19782e5073a1fac19b83650be61044682469580062a8c0ab878b03561a5473a8a8f154218fc52d8809149232f458288b51f9e1cca404c00314b6055c3c581ab0d2a1e1c6e087ab151e18fc1978e71051e2022063c3c5018d06ae00181570f161e1c6e0852b173606ac2948a5b051a32243d58a8f0c7e39c4404cf8714920f145aa478780062a8c3c587871ba61a562fa86950726322445e88058d3621b23c3c00315461e2c0ab880514b62bf42988dd303570cc434e82251ebe086c43d8787117a06ac830831e900b144c0018157151e18fc550872d115e3514524478b800628d23c3c4ff024a420c45e46958bea0e4c45e822d0532313c18f8159023a207c7d846739f62341445e822b043511a614c831e8007000c78084688c2714b43bb85b18dee2e8c5be451f82c23bb2280ce730635131e136831a88d3000c7e542a7866232245cd887482f3104422386e508c9035e10e8318808f0a3c7028fe51f4a3dd4049817b008e016a001c0030f56035c0bc827d8a662e644bc877716fa2e7c09a8d430fd505e606b80030f5a1eac0ab8dc111fa2a543348179054e3aec2b7856b0bfa15a45348555148e0a3c31f8e050d923224669881313d609f423489b084fb0f9c5fe827d115a0e8c562835b0c262812234c28f0d92204c29484df05e2174c49683a30dee36da153c179000623f43d68dc10f56035c0ab8a8d148e14a454a863f054e3efc234850113d60bf45348c2f15b222d45fe89b109be131a280ca47152a14a431f8cd308ea))) (q (ReplayFast.packedGroup 6 0x23da492c755151924866638a9a921b1d5452c8a47078a3772485c7551465230629687ec87871d8c51742098006082431f872d115a30e400e80470786155474d876320e90e1657586af0709228635b86d301a6002c004800d19ee30bc45543c3800608240c6827d0c7e1cb44578b8f003a1fb428983c2911f01cc03a86d106e61e9a43dc01100260ee46f1482988ae003467447ed8fda1c441bb47ed8f421b9456e476f8e8a10921e1c3c30ec62a2452a8af114850f0e60c8a14808f1204023439b803a3d1a1c0c47b0a522ea42848f5709563d740ac814f21961e9a023c57d0e4a081c15a80530da626dc2be815d02b2011c288420980061edc0c6c01d1fed011e3928ab4803b000c3628047031a1bd437c86f70d32207c34d8209070200741b4873f19121c4c70543818ada14bc17fc17b0b9d007600189150256081c345863f070215542c083c307360dac3d1879d0e221cb445788ad116e2fdc4608c3911123abc17f83230ede252c5468a5913d629a450284b301b6007217fc39d07420bfc09881ff0a1e19dc13b479d88f6000c1038ef1094e13b433481770f230bc41d146018eb224a21e1c13d02860f0c1d04381922a3f743d087a706d60e0455d839a870304dc288841f0bfa0c3e0058d8c8413063434e881f0dee1bd40018209061e15b46b6430f8006063437a8209103e047420186c50d3a1a64023830f07021604409440380421c4c70d43819fba1e8466685110e263934300430f831a207c104811d00061b1434e847b0a6a334455d850f0b062dac21080a506130dbc5f3806c8413063434c9042831b000c3628065041206343e282070612100c3ce83690ada0e04187430980061b140c687c5122a082403286fd061212dc2b680030f8a1b1433484ff051e1c2225bc47b0a163d74255430980061f1437e86c50a5214d427f8e2c831b082423d80030d8a0c2425b818d0f22064c55d879d0b062dac7da479d99a21e8411290068f231b142948afd0a6213fc1458708896f000c18484b70b0615b42c086fd0d8a19a423b87090e730a1405244b7841228e4821430980061edc51990410006082436283090b02160c3cb838116d6064c7da438195fa13e4112835486131b14668900b044a1a1457d841f15850636104847b0006063457e8ccd16d6064c55d85831f69082600186c50cd20c2410487c5051e1c2437e84ff070212da27fc4ff0b0211da37ec05700b2223a27fc6c50f421e9c3878925135e3c5a25bc6c50f8a24542b68be50f4e0f0e1b5839b925209563ac85fc841319a400186c5041209541c082ad056a2b741c2caeb0a6e0a2c78c42ad855a0f0a1c0c52d12f1095618490428413000c31f87b70f861cb44568c391442082412a85550afa28941a8ccaf1459064e2f184210325095636280530e1e1c443898725135e1a04512841908420d442859079217609521a8c421083213fc2a98141027a087c06880a102c609567d888ee843f370c51642098c7e011c00187c30e5a22bc5ff8b8f06121edc1a886fd00ca1b143c88797070a36941c982091f621794777907902a6065c0a28e3d0146242c52c89db141a40fc151420980061e5c31f80470cd20c243db87c30dfe1e441c283930dfa01946d2835b0e5a22bc51088ad158a2ffc5fb83511142087c47780751e0e09b41fb850b1c7a385c08d873900b6060c06a8255144a13940cd820902160e04868839b151a2cfc52c439b9692275a1c0c99f15f20e021c2c35b0e5a22b456286c50a261cec1c2837911de24444868489083213fc341805b0e2e050405080d11c7a0b1c1c0c9c513f90c2633480030d8a0c243e2828f06d21cfc38487a70e1e16042b68f170d010c2600186c506121edc1cd87a707022b721cdc7b70d8a18fc1b783711f621cb44568c3910f61c44156879d1b910c2602380030d8a18fc184872d115a30e41cd8be70f461e9c38785810b0609e4110439b8d8a0dbc1b88fb1096e21ec38787110f3a26bc0cb8f6119990c2636287c3096e0c245f387ed073604741aa822b105216042c18b6b001a23ba414c0530e2233323f6c6c517ce3934612822b0fda16042c182208fdb1b145f38f5f00a623bc3888e7686131f0c1b783710f221e5c7d88f5f0fda0c2447747ed9c9a23bc244829b0e361e2e38a81251966086a25bc6c5044a1a0c342841f030212361b78ac28807000c36283690e7e063438787130d02065c20c83331c150f0e5758adc870b17943418681032a2af21aac6830e2e0c82156c0550d8a1c3c4c4824515c508860068c6e843f0e4c02988ef1c0e39220c6c0030d8a3bbc1128ad10d061a1420f818106b60dbc1b8800904410606387840300a5011e00186c5008e11ec0c086f5103e1a7434d82070a6a03140cf84b7094e06747ab83d50cd21a2428785090026243409a856d0f46248427641818006011c362863f00ca19a4396819f031a1f1448a818115fa0e6c447418185ca067c02c8e15036e0d041c28c290586030c0c0419f80aa1fb20c6c06508f6000c0c68059083214c41cd878a831b11ec362805b1c2a0e140c6846b0afa274a0c6c28b036e38543628eef115a2b1423d8355031a09145688adf0d0a23bc38b84f709fe02f40508afb078603441ad8cbb033e0b1c502419f915a2b143ac82c713dd06360db8eef04aa087c0f3818d033e0b0414b8f371d01) (q (ReplayFast.packedGroup 6 0x1e84387899110a61e9c3368ed900ca1dbc33448538f561e9c82e821f122a012c0058009001a23243d988328cdb43b4001801d0f56011c1c286c51fba1e84387899107f6198c3d3885320ba19b410f8915009623843d98f8890a7000c00e87ab008e0e143628fdd0f421c3c4c883fb0cc61c4c3d3863f1c0a3b641ed86831dc623840b58aef06e61e54429886d08c2144c1228eef00d602840518a231aea0b3c15d8e3c95df1b1448a88298c02012a1c2c003003a1eac7a388c1070a19a45838b5118021a9c3588add111e14e457584770496093c384860d0da61c3c38a85d910522c7249ac47b0a660dda358c6b10a6e1dda1c2cf47000624d47a38b45145a000c00e87ab1e8e011c5a28a25000600743d58f47118218fc3f6888f15d60e1461886b71c7a1ccc45a8ad9185e288252fca690f66297a573ca050f6627ea53eca7d0f662a5255ac7f10f4d27a616889e8854b1424152851094c7036416b82c893e70dac1b68832935b1acc0d9860c932f1174212491d80e63c6a20dc0730022106c0938510919704d402d48c38a5a1ee47ee837691371eec5fd442d885a37e23f8c52912191bb63e38ff08d771b6c71d44619736234c284440388c2226a114c229217601b2189c41f1239078e172903883031064573404b86d60db42fe401d80060074025818106222a7c0f18403156d078e001801d03020c4402581e30d762ad418885d70d8a1a5c18946bb803a012c001818103c60c4454f86d1056a3f7438789911195078e00183110dea1bb40f18a630bae0c4e8058f5f0d0620cc1168a5483c71bd4001831111860c4a0c0c04b003a000c0c085810ada2adc36981e30d4e1edc56e8ae315d614dc1258f188303012c00e80030302408c5184181809600745838003153e06043f88a31043e20cc35d89148fe31b443d38997119509663db827c843f1b4c1b587a683c7012c87641818006012c3e28a308097007433180030c7e087c18889ad0aaa16042c1857d0ada1cb44568c39030227cc0f1804b0d522f3c372811d0fe20dbc57f8c8904b11fc600587f083031a5c0c08f3b0fe12af66cf87eb018213b20f1c00306221c3c0f18e1b1b0127ce00183110dea1e5c0f1804a86231a9c18849ad803a087c00186630c7e27cc4d68a63156b2ad402586e5194e1e9a55aca6300061c3c2ec85db03c6386c52a8d8094c7000c37a87c5009617642ed81e314aa0dbc05249ad8c7e000c00e8663043e27cc36883130f4e23de1b48ff6862726b400186f50f86012c38a85d90bb60c4c47b806e93e7175c362869720163d7c34186fd045a27cc52a8cf70012034c7f4872d115642dc4404a5586e201ac51cc4891ced27ce240872515aa26da4d6c003147226b4188c7b7062126b60018a3913e6012c0f189ad194d28e63558bcf023a11524d6c00313e617642ed8313135a01ba4f9c5d70d8a1a5c341822519a11bf62eb89ae843f0074001863f043e16042c1857d0ada1bf435387b715ba2b8c5758537049611dc3968709116a2b6445046fd8006087c2be85550c7e41da27fc5d70d8a1a5c37e84ff0d0608a48678f730e6e08ba4e9c3a3073e0a341ab47df975a275a10fc01d160e000c10f86a70fbe1edc492902315ba2b8c4478aeb0a6e14e4125824f08ee1834384870f0e2a17643698053105320a42128fc8843f000c4e9821f0f4e1b147a344578a16173c0a7c14f0262115a10fc21f1e8d27860de8afd08d5087e00e8b070006274c029870f0dea183437687c50e4a1c4c388863f0d061a0464b816b04860624210819700da429c05c80a10e5a03444568c391442087c51249d3803a2c1c00189971e8d271621b8510932f1b1434b876e921b32643f581591eb91dbe2eb8ee30d0605ac306401d8006243404e801c87cb2bac3578ffa8207040c08383a2803b000c48683e5003a2adc54f8403919606060c086f5103e0474201418184561b4c1b7827903021a121f2c01d153e243400183e50f8a0da43b74991883e165c4f98aba85fb107c17e48c3935e1c5420f8f5f118524364868b4507c90ab634c82ac929b09b458184f712f124d64928a1b0ec62a62492c7b70d8a1a6415687a0921b0074876476f8f4e1aee36288ca864b0c946894597903e26ba1f2c01d14610e6e0ac84b6831b15542cf41558e4a362a00ec01d031a05545448b451249055635d8003031a1f14023801d02aa15b45a2839b06d20f943e287a70d6e18fc5488a650e5a22d456c8c2f14850f962b687c50c7e243428983e50dde11d42398fdd122a1e9c284836b0edd05560c68b45031a000c49a86bb0c7e1f1439688ad187222d456c8047003a165c33488c506d21f1431f825d121a25340aa8caf1c7e30ba2cbc63f0e5a22b461c88b510c2165a49ac18d168a0e6a35dc935000606343e2827d008e18fc39688b5115a218456c8c39130a26441b4875512022a545238a69185e0f9c35b86bb0c361e9c2aa8a0517860f7c56b4991803a000c0c687c504fa3d1a49ac003031a1f1413e801d0c7e011c532872d116a2b645488a43185e1adc7a383690f4e155449a498593063b1c4b548c58eaa29a2104c00b001a220a0c6c209031a000c04ecc7b15d61abc04e459795122a4453f8a551486299474d83e7078a23142cb81e492d313e44b4497d8d762b5c30d4935915a30e474d492d8022109247bc5f50e76) (ReplayFast.packedGroup 6 0x1c42c18a551c53108413f43098dba08ac18485e308421a22105c36f041538263958cd51c12387e3e483e587ca310a704ca331c1238563a98a349c1f107c363867b166601ba33dc5e30cf538263958cd515871c743fc87bd056a204c5614e07883e3ccc2cb4db5884208b40354ac38f7a1fe45618eaa995b138c81349f38f8a32b415a8ab713e636d2656c7c50f4a0ad44f94add8f6e30c45758cad15b937e62eb8f4292b319844ac476f8ede1e8a6fac75914b1366634587049b1b1f1427f4cd584aa286c6cc8255146125364a68b0c84ab363412a856d1bea287c5048b4519a937d66c682550ada37e46fa4e0185f21d426fcc7cb0a5a1ddc6fbc6991edd37d66c682550ada3772567c2f3159e23626d3c2851b4d378e17a874a9b131f5c179828f1c4a16440b08e28942f05ac34148458e16211438242559b1a095450b8d890ebe2a5a6c4c5810b06034c6dd8a2c84ab363412a8d888c3f0dac30f4255968a095450e8e610b02160c6dd892884ab2d146ee8b450b02160c6dd82549bbb1d647844dbb8e3a0dac6db4da9801200346d44db78f7a36d636987a29b5f0024006800b115536a600589029b1328246c4875f146936268208d89180228ca6c4cd8d0aaa4104511871d0b02160c3de8d89014a1b4c586894d0785362653485fd151a291c36983c50c8632bc3d1887704ce09b47a38bf71b120cda600c6611801369e33387049b4b00f410b4d8d95e6286c6c68d998eb22d1454f4d8d95e628c26b6c47b1ad91dae321876a8b631bd42d846218e4e18823bac7751ca926361a1898c9b17190c61746378e4a18da6c1c6d5040e177462e83a90e4a1e842c3809b04da1a2477184390126235431e4c8f8f9e30c459d8cb092931f4c4a48c8f169535b676a84a2959f1f6c56744ff8dfa13fa4f0c47b13c1213e092884e99b301546b6412d8c8a04b2043c7b3010d043e0878bf28b63006c2d84c9b86ca326a2fcc2930bf1188635f86208eeb1dd466c47ef8cee1fba565c0591595263602a898c88030a4c20049918b022642447c7b7111d32e61b28cb8832301640c84d81894242726bdc1611c0d35e6390901490a315f442848578fb6215a11ec05504790c2636e83088ddb15e43764d078d5e341a6a2c4d120950de61bc83929a7705848354c518e463142699c6410e6525c623d8970918f1c8c4634bed8bca2fb227dc7d109f5087e3e2821e935b176c4d648c38ada230a689c45f1e89107603a841c99fb1c8c7f744e98baa13a266ac7831dd51af61d68f1e8037094c00d43e38162148c24841d78c823a9411f844f199e0f8c35e81d70c2d1bf634b86fc95e72bcc0038cd50f9225e4677c52d19dd30063e48c010d4e1ac43bb85d915d6093c1258c7d1b4e1c32677c5370a722bac5be8779049633a63868e2308ed33565798b4514122d141e146b18d621a9c6024ca19512290c65089ca998f383c5254a0f8e42373475582b50da6283a659c5f70429325e21c8606988306d462048cf8e3a233a30cc0af05a61862616c4e3185931e60dd82ed188231be10b8213050a079a62dc4e305de1d4262ac5cf19aa1432622c5d70d2e181c30490051e7d30b617b8750984f1c44387850b0a222e6c8028c258d56181a4acc5d70d2e181c3049005037a06d44ac4c19a13205ac3434c17923a1ea2607c5d90c0d2fce3ec84e31d7d2fa6386870b0d3a1b8a5f2c1d31f512e7e0e48bf7173e084a567c28f042a085c0c38acf038a0e941288e30975b0a3c10a8217030e079c13982710e1617141d14b9f83362cfa579d059187a3d1a507c71d090226dc0ac815d040214424cec24f00b5230604881330191208e3f688230aa51fb622287ec9047050c09e83a48fdb10f438646139e9e184c50a479593a232845244741952a1d4c54b46a38c96271a237cf8d15050e06507875914d10a966f09072800f0e0457d800708f62fa42998741094e3264251813300ca1a8c84e400787022bec00387b511820e043338b9f15f60e040038af30f6a3aac13a871d055e24945a2803f0fda14dc29c83730f2a054c0ac82a5019a11bc3a3902c88df35e43a642a5802212244cb8510800f0e04330838115f60a943e58006854b0e04333838108de1c845cf8afb054a2d1426d87f19456288c5148a211376275c2ce899e88df2bec2378cee8c273d3c4118a0d1372282c509859d133911be57d83810f9211bc003c613000d11be1c08afb168a1f2431f8a2b07b21fc47a78513141e282c509897907ce15742378de6974727b45248d3313a11fc61ec8f4f141e283450587f114252e7e1c08afb170b1f246188aeb1961266e16882dd13352e0639084810a1614240e7901496d709c40f34201839e08025aac47b0a5213742514615984e18525a8c3c514912c1602b8059083214ac23090d684130024104484d913e0b5c06c884c95f70e047a38c3d21123d1c1c08c3d1dd5001606182ef09c20012577cd831131043e3ea8667007e0bd40be84e3021e1744813815d21c10d761e2835c90db05f4271810f204e05741cf4841878a0af415d80a30336305a152c481054a13221aec03906ba0b5c42047f18aba356a1c2c01101cd0a9626281cf05490e060018385124a0e02336c249049e0e821c0c385003a1eac00186c50f421e9c7ee870f1322214c3368381160e1fc2336c003003a0e1436287ab1fba)))) (q (q (ReplayFast.packedGroup 6 0x37ea436c2850cc22f3c02d8da7037217dc10843d38faa38fc34b90051ebe321c1e984750b92138c62a435d8cc2009462587d500e601c40918c270e9221b41ae86e30a5e16e45e7870290db38fc1df84bd200a321c743444b889634122b3c3af07a5112e0068009001633dc6d780d31cde22ec1f3864b1bb5109e5348a95131e252c5238a9b1f7e17f44e789b107ce095c32580391a3e18546f3889d0896159c5b184268fe32fcc17a817d09c6409c332803e8f970bd40be8cac8f2b04e41d2467b8fb20bd443646138c3226ca2e5c43900b516760de88388b1b2e6c6664135824604d47f144bd877e048c51c812100d50efe03880731c510d760918fe30a16189c8028715192d04d62e584330c4d037e3e5852d1a2e320c033833f190a10fc59585cf0b923f8c271817e804b037c012857d0f7a283a05cc7d705e62364147866709b6211401e8cb2804b02e40128f6e817304d406f802515e615fc2bd872109020efc3eb85ef1dba184c174858d16ba343c31f84bb06ba02e438b829700da1084470909908861d0a05cc67b017224c21aec35d1b5102e6364828700da02e440f8e8f066e09b41d1435d925236bc7f48d051cde3f6c069835d04110efe012813501be1c842f789590cc23112067c29b024a002405084c7027e033a100c8fb1286261c3ff412d91e624ec4bf87fe804b1fc40128eba806700dc01984ce804b1fc43ca813501be120425e87d7040200942ce812c847b1c841df84db047904b63908e4f1dba240c44088ab1106222c46b88a5047a074c16b83c50072394c0cd812c8b3b15fc2bd8e8b06ca002211ec903110222ac44188c9114a1674454420181be1c84240823d1c9e080211ec4810479080606f820108321a6c6bc8f5f006d12f625e80de8403037c240820117011fc65a281348f2b037c5ad81348bdf0bcc603429d80e601c4091806b04fe08c421b8352847b3a2c092836706ca2f6c4db42018aa604742888201084200ca09ac135170a17bc840413581be17bc579857b0e42420460087c9047a04d429c8cef16fa199c3bc8a2b0fe20c8c26d874d059e288c4eb8ca10eb61e5209ac4810ef61ddc59b8b7d026a143c212801100260ee414e8d6e847b037c2f78af30afe15ec3e4897915d613dc11e80a498e30a4c154811d098d00ee2ed803a898f131c18f40258bc610846a386c9004917be51a85ef1c551e2e386870304d20a422f7c0df0bde120439082931c3e12f4727867b0f1615ec2bf8a33144628b45148a21145623bc0528deb18e208ac345821b1d2e1a122f7ca350bde38aa721c53916f917be2f780df097a390c768c3030ea639ce52c8a8d148e0f146f845ef8f9217ba721ce43146935e62408d790a211e2e149867b0902163438d878b1c1e01b403589b69c87199c7218b269c9f0a6479e4c6f838a31ba721c7c91c8538ee05780f89b13120426284c9039e362225ec7210902175c71f8697200a09e425e85110a1e351c6434e39979e181a63cc66518f11f9e28887e70a15382601c8de9815e2efa6ccc53915d62f640dc86089b1305242884841890213140e785089047094c1ac474188860f6a2f7c5ef1905037e3958cd501be3b5406f8a6b1c122d143a98a6884171c443a540df9c121cac66a80df04160a4c729832f0e820da46b287759a7e0c623a0ce09168a1d047048b451c72082c70482e90e563354149832f01be2d144208775054a208a45ece4f1a7d21065468a47054b190c420420b9c122d143eb80df0e563354152871d06d2082c6dd82b50f4a305406985fd0aaa082421885210ce7356c6d742a59c122d1475d8e09168a1d047048b451c721cac66a867101be38245a2872b19aa0c0c15285210ce61dd445e855d13a232e63228ba2917b14846ad88238ea629223bac753151d19ce5a287d7051e199c1798d890e96208c1c9870f0e22381c666850b0d3a0cc409187530ce50a963eb8a8d1bc2291c15283c50c8621dc6f88de917ee0a3c33386b71b3217b23b9c3690f821dd403340df9c121cac66a87731c76394c19782e9036a06f4330804d0fae233c3878cb901be17e473981250d52324c3038703079a01bc37140df837a06d437e8e3f0d2e3b447768753117a037c3394eed919a037c2fe4ed9883e3e042874e3b9c121dcc3958cd50cc21f5c76c871d06d2082c6dd8e3b119e0ad43d28c1505ea15547f485fd08623f6c2908fbc9db338243b98ed91d753bae17a84e69db319842eb86fd0d2e31143eb8661051e3b2c3864ed58e3a1fe43de82b5182a33da768c3cd208a38326b2c71d0f7a2aca484d0f71465201614985e5045a3afc6b286c70016048c18f880513291e2e09287150f163a5c28840eb9ab6292206fc12509120a4c03980df01d60ae410d81f1121103ae0928489014203ac42740df816a037c0504ebf8d9208ac6b24e9f9c2a28ca74bc4191329242609284890526333451c8511060e10644844e778bb223ba73ac055037a2ce2739c99500b604742fc4e719ac622f2552c66505da2a92733c60d00ca182272fc0a50b061e92724cf990461390e6778c429c771c7471d4e3f8cc237e271dc7f90f7a0ad47908c158b062f061b887a484171c743fc87bd056a082c6d485831d552e5e5e08b97182938b6017802b005a3ea2641c77719061de252ac37114a90c26184829b024a008252ac1230242) (q (ReplayFast.packedGroup 6 0x2e6c0bf40c981ae02140128c4b0faa04d406481d9052606c437782a506f628e40bf852b0a5e26543ba8838854b1b9403286ef00e606641fd86e302a6201470288e11a8226540358787173506c6012808501ae076409a80c9036211d423986f7014a2654149812307da0c7c2978b9b1a7e089464582a883630a4c62587d50ac206c41bd8a39054a05fc384852b0a5e2e6c19cc251107106c614987d500e60ce40a98d410ba214ac2978b9b09c61d1c6458839036236c219cc12305260a946d58f9906421c2419c8b9b0d4a3f8a2b0c8051c0a06444ca8e0d0e123d7c1bd82910f0e01aa1f6c1230bea3f8c313850b1b6a1c5434141d9804a312c04280d71da228d20bfc17f09c6172207ac3f901e9064666c881e826b15ac2b780a48193035c042802518961f5409a80c906f601cc09181910dc60efc40283d71af601ac6f68b9b132a1e1a0c8c29319fe11d44ca831f102a091c5cd86030d69032601287d5026a316c14980d7010a312c51c82a503b2066405284731c461b1c0bf8fab173603240c841d9852638bc38289951c1a1ad47d58251055104d606b802518961f541f68e0105f21d2c3888713026a0dec03981230a1614445cd85b919fe2fa4371867d04960c7a09ac713054a04d40cc80a508e6388c0ec817e88c329645468a4713d6273c48389b088973f6c73782091b5e36a44838f2087db035c0128c4b010a0c0c3ea84e30ea21d24739875306010a96148824104960c620eccb9b0036171a0ccc073097a1b8a09accff1c5e11cc0e581230149035e01287d50cce30b401e81350ad615bc052828501ae0bb43a882150b5e09cc38540d7804a312c3ea8667185a04d42aa856b0ade0294142803d010a035c1ad80231abe09b46d3870b1c5e08442d782510e92016c389811d063e0c8c225856081af0a142b7856b0cce312c3ea80d70e9216bc385870d0bee0664108829903a309440e240d7850a199c38981991b4e38bc06b87131f3a0c841158faa826b00943ea8667185a00f4625813500e20a140e882ed042a085c6af81d9036e28e403681fd973617aa0e8c135050a01c401287d50cce30b401e8085189607441ad80231abe369c717821104a22e6c02d86b5023a07f20e8c135004a1f543338c2d007a312c0e88749054a04741f6881f1d750fb601287d51b4e0d763648eba854b0a941ae8b9b00362c921aec8fb17aa142a152c2850cce1f546d3870d04de06642dc8b290639074614286670e2606646d38e2f0396035e08e805b1046035a0e5c71118c2142a0ccc07100ea09bc2fb83210632084408e83ec826b00943ea8667185a312c042813505262acc17687110ea206641bd8a39135606dc0d68b9b0bd6220c48188ab11160744152419980e6048c2858b9b0b720a2c5f44135804a1f543338c2d007a312c09a837b014a11cc0bf852f17360a2c711824704a2208c10881cb063104d633380250faa01cc091835d02a60664371813508c2173c381870b049a2e6a230c4750b72189a09ac1230cce312c3ea81350e9214bc5cd871305161c141238823063d0666012835d06b6048c3ea8667185a312c0cc869d173607f63098602833300941ae835b024601cc3ea8667185a02140cc87110e261184145822517d20c7c233832303f90c0618089ec83fb27c45118a250b3a18644cf4199877e00943ea8667185a021462587490e9621b4145820303fa2e6c23085f51fc635ec38a87191b6a0662436c025077e0f5c6f6835b02461f54382870d0b72142c6bd90bd0e320c7c309c3230896296c5358a070c2627b2225c9f10ea6112a2cec99913b227944f180d907ce0f143218974889729a452c89eb0c3226c21aec12300e61f543338c2d189628e425e80e90dc6058c0b78f9d0e9216f42e28dc70c4e10e43814085804a1f54330835d0ad615bc2ce844b014a0214436802304ce09b460987050d5622fa436c86d023a23045e7819100b611d462c8c1290db0a4c6d58321132a098c60940858ade19843ea82f91c021d2c2d78085004616a6133870a88971674012835d0ade15ac2aa86610faa138c62d8749188a1c3c388844b010a008c133870b18261c142d48bcf023a143c80284250b67004c76740858e261c3c62585b3023a2ce41f680848b671c4c388870f1f3a0c8429782270a1e4014767459d804a0d742b7856b0cc21f54616803d18f202941428c1310da14bc08e859d0646131c389829b0e92032c2d981448b3b00941ae87d50cc230b401e8c790aaa1f54616859c8ac3296c5358a0713da15844d9459d944627c4512899f0ac2275a1e9c6970bae09e21aec661004a312c3ea835d07a601d4239837b14722204452817f0a5614bc5cd8bcf0b3a388c17c8241049630dc3a5488188e619843ea8c2d02fe14bc5cd8bcf0516388a0bfc5cf19c205fc285813b1c690f4e012835d07a6220445288c9014a23cc295852f1736322c2ce48f38faa17d40e88c71036a06f447948fb8bea089c10e88f38bd601b20e8c995067211d40e848c9914a198462587d505f20294700874b0e1e1c443898c27023a2f3c59c860707da246480283190a1216e468448a5807e198462587d509c6316c3a4870f0e221c4c613811d1aaa385c5e78b390216181c1f68919200a0c64284802306f6099c2e0870a910300941e986610faa30b401e80a5050a304c436852f023a) (ReplayFast.packedGroup 6 0x8c2f78b5d0732032a011c0fd0e3e037c32d80e90faa15ac01183db001202341318c8087b703f405c83bf8bc2177c477435d86f6086a19cc26b011902e607e835d0172037c2b7857f06710ed6038806b0536086a19cc7d70cb61c7c5de81fd9dd61d2a05cc0fd0e3e037c32d830d06ba1f5c0fe859104d2120405c42698792002a05cc35d01fa196c3eb871f01be0c340d881fd0b2212ec5b480b907e209bc5ae8269067208f20fec30d0732002c0fe43998d9e0a1c6408e2f0b6e04ba1c8cd3f063d0d7670f8e9e867323e4046430d88be118c31942698b2233ec0d8421b9c920c820fec56f19b6002401a40ff84d2099431a40e98b5e16d43a440df81fa1c7c07f80df01d21c542ef85e10bba175432d87d50e92138c0fe85ef16ba086c186806d00d6112a10dc06f0d9a05fc51c41fd8bba17842ef871503fa0c3447741fd81be01cc03a806f06f628e2074c0ff01fa1c7c0fe865b0faa1b3423981990e161c0c1268b9b0b9e172428684e301d233820fec0fd01fe07f406f8eba83fb196c38f86c31992082c2c681fd09020fd2105c2250d3a1a0a07fc0fd1c3e082c38a85e10bba03fc09285f5061a144439d80750822086a186c125061a17d2105c20b1c3e3aea12ac0571c95082e12a8e1f01fa196c105871f067209bc1b38e9e84ab387c1058ebb1c3e03f432d82551f02381a12ac0fd0e3e09bc1b382548437154c118814304350ce620f86d716650c364e28c8a853b121c244803484ab048c1df806b09120952137c1b101262c6c31a425581fa09bc38f850b0a22393421b84210aa600d40a0829b098e213a105c0fd0e3e196c70f8a39053a120412a8c5304160a646ef420b84160c3214ece1f147203f432d871f01fe0a74366863307de01bc5f38eba81ff177c2f089a701fd0a7670f8a3901fa196c38f835d0fae082c14c83c90016048c18d874b05ea0e444aa420b8fae387c51c80fd0cb61c7c1058035090e0ce439d829d001a0a1c367884486bb03f432d871f061a004c14c83c90016048c190818f07ea18e2186ce1f147203f432d871f041600d42438339061a0ec413f85110d9e047431a855304ca111421e8706806b00d401b863886731424285812303620ec401b420b947212f410586c3103e026c4a2811d1e0e2eaa186ce1f0e7603f432d871f0c7218cc01a86cf0bee121c118812304de393418e426f85262c82019c00d001600ca12ac5df0bc200ca11aca5b149227b44e889b3120e2a3a105ca39097a31d4006800b006e077e68a909e83b318d40ef818f10422c3a0d8c6390bee18ca0ccc45d08b218ca07ec02501fa15b4579871d1f9a08d43df82b5091906461778b3c82d31f543338c2c81fb0094042856915e61c842b4848109ae132440087d50e921d3442081cf0cc2199c5cd851102d2362407e85d108e61bdc38083b5061a1c6a011c0230b520dea087c247043503d620a844681af17642ed806c8193289426189f0811b0a6c60f40858e5609540128085011a0a4c729832f05d20af406b80f5007a230418f8d3f0cce032207acbf30cf6199c01f40d78faa0ba406b8367065e394c02687f1036a06f438888c1173617e428790051c7d035e1978ab9073e05f4460408d810a009462587d5011a0d9c1b280d7012a00fc07a844b019611cc75d86c70322043c0bf40d7804a1f5433087f1007a032406b84730ad605fc22e80e91c461aac5e78b9b02f6260206bc0d71b5105fe239856b0e160a341c58b9b0b9d035e7ed8cf71b5e034c7908fe91cde036405782d30072074c5df408d804a312c06b835d011904d663383ed147d023604280d7011a009403a8c4b07f605fc14387d51c5e1c2c644812f0b8a16dc2e0874911f630da046c287004a1f54330808d182609bc644812f063205ec3898bcf1c621d2206bc0251896021406b8135012a00fc07a80cb0332112c3638eba82f3298451f8a8713fa37cc4e3414599222a2209ac0250faa19845f9803d0192311437184730ad611740748c131c4632247108bce81d31f541468b9b0b9e14241cc820a81af00946258085011a035c0748eba821f11cc3ea903300ca2e6c2f585cf07f205ec0bc805a81eb043c2b787ca81d3025401f8e0519123ff433d87170e32032c70384bd0895035e012808d012a312c3ea8bf3019628e406b80e91a9a112c239870b0e060a345cd86b50bd6104407a40d7819612f4225847303221c0a065c56b0ade112a04ac7d50cce2b3c616803c811b00943ea866117e600f40648c45012a11d464480d70e0a032c1468919011a06fa06bc47519121aac5e786fb173605ec08e8ef10289032e3308c7d0ace182204ac70b0e060a343548bcf173632240bd811d028a173c2e9839f0c4e032c11c80950ad6033a064c7d505e62eb446c4085804a312c064835d004a1f5404280d703b20324625813504ce09b40d88ebb1d7e201470285e3132a086c03641b19c5e1c144ca88bf0436015419c413580ea0fec012817f004a06c44ca84750faa316c09a41b1852636ac18c811d024a34fc1544135946a01d41fd8071004a1f542ca81350e161c0c2aa82630362109c5108a2307b6319c1f6c6a3150d0f6e51583c5144a1d5434942a58e261c3c1158ba082ff3aec1158e0503621d0c1aa812502fd06c634d881f07b604746a8817f97ce2384036413580e21f5438582670502))) (q (q (ReplayFast.packedGroup 6 0x28141f38647178630bc1ef897c820b15b42be801508f611ac023801d04b2160c2c087eb094613b40608107020a28cc4f8822308ee016c0bc89c9051632cc1134179844611dc5558731116a2b644508179044f0a2c10b82510e0d088e5558731116a2b6402c8255024e31bc0bcc17903321a342b34199952229945218df31395049e14c800b044e3bcc18c40cf96ea103204dc5830b02111c00585e6808f011c04d8d830f8a15f449290430daa17742be80cf05fa2b54310409b808e1b2c0cc8206812709647fb404788f609dc02385290ada2ea455d83931a7205641fa80930651011e13b86d50bba026c391847b008e34e43d0837913220fd41948633012609c432e86f502b21a0c22a822303c1011e13b86d50bba026c39180150b02160c0658939062e0e2419c8127008d0ce636a85dd067210841fa8329012609ac62e86f50d050ce62ee83391cc609b462e437399761cc213bc6cb07f609dc04d872308f61e843e284bb0e461ea425f83730bbe09ba1b9c7230f520dcc25f827107ea153225dc72300e6130a252c7310f26193483444518bfe01921fdc27701361c8c23d86cb04b2014c32e87a10f8a0fec1b9872300e605643f385110026177c1d888e286bb1ee449a4127807e11ec00885df06ba396483e850f075612940938d5508d60bec2768131021109de12c87230b02160c07483fb088e09da1fdcff7062f1f141df427f8f560efc82e427b93e628c20ccc259021f1f147fb40b98e461b840ee86350976153204dc7230172177436a830901960bf469c83710135032e39185810b06026a05cc7230172032c0298ba511ed032e05c872308f616042c180e901962bf429984f7021e066413bc009043b39fc2fe419986de1584036410f8d96177c69d844717a2087414086f504ee019431483ba81971c8c2c1858101d215b405c865d0caa1b2c00a847b18f6032c0878ab70012026c10484311cde17f445d83fb0f661a342cd846b1151043e63d801508f6386c03687c50dea0a6c0928d6300ca131c212846b04a9032e63d856d0172197432a86cb0e46005469d844717a21eac3e286ff0dea019423d846b0bbe1c6c0658505076218f41358567063a165419189b50fbd032e2ef83bb0a1e18a418b827681731c8c23d80cb021e3d5c05c85810b0609a47e186cb03622c3c72c8cc100da04944b8410f8baa0f3c01d827b0e3502e6067902b1eae02e413f40cb8e4611ec06580cf0d961ea41b88b0f0172043c28485f50331043e587847b15fa239c03781250a22114422c854d03c20a2c3838253021d02e639185df01710666391819884f70a6c01a41998332178445840df82e237ba065c723002a16042c1856d01be09ec36584ff161e1eac3e287b70f2e032c2ce45a988ee1c1a2cec47b08d61fac25184ed016e01b42ef83890ace2424515459595322a2c3468a9e8acf28c451589d70b3626ea238c64d0c9e26f2065cafd0a6213e410e828108ee032c18e427b8ada160c2c08723002a1754612860b008e06c44f081bf088e09ec1b0c1dd1a51011e2c0858306c1005602380150e3a159c3de865b0d9635741f687a10f46160c1b9827108e209ba2b3c0470e3a1ef415a865b0d96305427f4561853625a227fce19161d130e3d481590fce14441d88e58897f1b7c60b44bb8bbe0fd2246c71d0f7a3ac2238c54d0bbe344a225c6cb1581011e3de8046888f16042c1800c866f11ec2c086db083e0bf428885e30be50c9646d81a715dd06ae05b84a88117138423d901f01860bbc0d584e105de2abc032874e808f022c00a871d056a1b1461e85830ada011c33387391089011e00a8ac3011630f42b6858309fe1c7436287a3008e0ad400a847b064a09b413383370d3a2bf420d84a309c2104220dcf57033a1a22045c71d056a00545618047083613846ae827d011600544098afa808f011c76b441b802a2b0c04580150e3a11ec192841b1aca397c1b9879f02b2144443d87e68837005420843258e3a2b043d1858306e5022e04580150e3a09f470d86d31b6e099c42286610cce28cc20d84e1189235b429884771a121a2c5168a09137627c4515832513ad106e00a808b0e3a1b4c1038db704ce106c4224427908a11ec384806508ee12ac219907c8837199c208ca21144a28b44cf89bb07b627c21fdc19d00c9022e23d852916aa15b404543f988f643043f543ed8b0230221dfc36b11d100561df80790f821c7415a8dbb0bde002c737800d001236bc7ed803719f200540ec80d311ae0f6e1f383da83b3196c0ec43db91b6074c42643bf8f82160c1b68eaa876b0a5c59043998db23fd21b0c3f503610d760cc83b103610ce636c8688856f14442848137083508f607e871f004608f43de8c14847b008c07e871f0cb61ef43fc82b503b31b2c58740e98026002c1fa86e106c1037e2f0829900163bcc37081d8819f0dbc46340b98dbe0fbc319402381fa037c05c85df0bc21774011812302c20ed2065c01b0e0d008e07e865b01721c5406f871f0046032c3eb85ef16ba1d2c3a482f501d2139c2bd84bf019d03a62ea85e10bbe1c5411e8e648197008c70f80fd0cb602e42ee85e10bbe1c5c38a80df0e3e0efc092835d00ea1b3c73484c7019603a42a68093067103a626084bb01420adc3a740cb84aa3934238402381fa196c05c85d501be1c7c3ea874909c6) (ReplayFast.packedGroup 6 0x11c00a801d012606dc04d8017124a0db482141b78bae1a5c37e8ecb0c121a0c383816b050a246204dc09b0076024c23d819f13221c3c15a87c52081067e0498047002a007401d80170d8a053c29a8afd0a62207c777819f08ee08843e28702833f00ec3628017024e1ea43879092829f11ec1c9902b096d049e23d837904ce40ac48685350a62207c2d4409b8076005c4928047152a291c534864707ce1cb445a8ad9024e026a0a4ca170c11049e01d8017124a011c54a8a470c8e005400e861b024e01cc01d8017124a011c54a86c50292380c4e741278076005c49286c502b2049c3d3414988f6144422a8f230d3a0a2c383409b8076005c23d8925013617f44c8870f056a049e3e28a328137087c51940938076005c3628cd10126082c3878ca70f51024e36d841f16660cda00bc03b002a16042c1856d0126049c00b81790076005c00a80930d8a1eac2b685830b02011c184836b1b1a026c143861f0e1e24e4213879d103d005e049856d0b02011c00a8017156e007404d4017812600542be856d008e160c2c08555003a026c6d780d3002e33da093c7bb10b5024e01d858104b2160c0499042820f1a14082c2410e0d024e18480a4802f191c00b403b808e005423d803b01261eac49a81050e4a081c3d28275020e095482e41078a52134442041058076024c3d58047024e041423d85290a122ea410f8149000e041a0a4c21f0a520a0423d850917520da43b681230f4e42e43a286d1132e002c3f5805904622a9c79a410588f600ec09385290a122ea404987ab126a011c00a8277046e119c23a8473000e10946d6801307722ad435b86d30dd21bcc0a787450b9a045c26f805b007a1fac30381e71e6a04147d381b70421041665d8a2d03321ccc45a8ad902921d540824127802a00ec04987ab126a27fc01d80930f5624d47a387ab126a005482e821f06d21e9c3d286d10e263a4c09a40938076011c23d80930a5214240e781270e4a3512093c093033e1f1c23d803b0a5214241ae8ba9008e005400e821f024e041e17e86d1211a053c22b84b708ea1bcc08b836d00b60e841a0810685fb1f1c23d85290a122ad43d3817f1b590a0626f8f6a824f087c3e38369024a048c3d38745024d067e00a8a3108f600ec04985290a120d740238281000e0bf45e687c304ee11d42398dad084a067c55a83b900b61adc73a8373116a2b64082875502922a4217ec28108f600ec04985290a122ea43e1827708e636b455a86d3029e173426f8f52850300ec04982379752048c23d85290a121f0c13b847508e610943a2836f046d09de3e18ba90a52375c2e784df19c1095615a836d136d087614581b7042d024e0498533043a3d1a113c4a50e59088e3968a2d0c8e288210ec015012614c457e803b008e08741b4801d0f8a0a343d387a50da21c4c23b85fb0e19087604985331fed07fe3aa8a90829329945218d8b1511041654a8a69148e066461740938076011c23d85090a16073c0a48047002a0074082847b0076142c28481ff01261f146aa821d1b0236b48508c65094e0e1c147838b09da00fc084421d88f600ec285801508d60e6c083c7c504b211ec28587a70da2053c25b87eb0946045c79a810713a507fe12c810508f600ec28585090bea048c3a280930f8a0da409387a6833b176c0d98608833319043238a3e824f1b4409341058076087c023847b007614240e7850b020a05263928841099e13540a44105808e005400e825908f600ec28480751b5a01c4285846b096e1b4c03a836f023a23ec3d487130632208c1ac8255050216a201dc047002a16042c1856d04b200ec29a8afd0a6211dc08287ab20ba05e4146809b06d61cdc00d8bcf048e0e7433481ff09f904162b68581002a011c2c1801d020a011c00a801d0ada160401d853108ee2bf429a857d0b06024c3e2828d01362114386844701a633dc0048daf00161adc5e788830c8e0f9c43188ad165900ee12c803b1e8d040e5968b15161500ee12c856d0b06160400a803b020605e609a8ab6820709642b68015007641741b487ab0b0215f4023809b1c36040c38980650bf6110c58386b4826b42b4218410386d2005423d82870fd6128c08184ec807715b42c18581008e005400e803b020b20cc518809b8da61f1414388448077011c00a801d04b215b42c1858100761e3c3cc8845020a026c14384470012049e005821c820b1e643c787130e1e15b42c0847b1d961c0c3548bcf023a088c1fc409b8b0215b40238015003a00ec3c78799108a09642be85830aaa04141de8135050a034c6d786470c4500ee2be85830b02011c01d87c506d2386c3d180d319ee36bc35b83e70c8e36fa01dc47b04ee3b846a18d6301360f3c01d88ee81370ef40238015003a09642be855508f6049c149871b013633040ce86d308761c1c1428135826a1cb445a8861130a22b461c8ad9115e2fdc0bc875503323a52093c11d077a011c00a801d04b215f42b685830b0215545558731115e22d445688b717ee2b6461c8889044e3abc0bc812708ee016c1ea844705021c1c3458a2d161628aa093c3bd079609540938883117622ac3268e6c84ef011c00a801d0ada15f423d810500761fac25184ed018202dc5e78e770c0d089e36988a10412190406942238b02047409f850f098e111c2124179952a24045348a471536)) (q (ReplayFast.packedGroup 6 0x1e94389801503fe0cbc55c8319023a22f42d54227802a36b42888509023a18ea0ffc521044e22bc45a88ad116e2e3c56c8c3911122f5c31581ff027626843aa8a011512279c04c86410c2e0f0416a8eff108d09561b4800700761f143d287a70e221b44120843084930da4003803b0f8a1e943d387110da217f4120c12303961f9c20a8510846f0da452989f504ba26fc3e282d90c921e9c39886b717c108a6110803b04471c8c3658c9e84433fdc0c1cb45030507961218230830728bc04e805682770fac09d416b805e00ac25a892e8277156c25841398ec6284a07ac009001a002c49487631175001e01d80f5000e087c82140f5800e03d2098cbcf0d5204740e540f5861200ec10f8a2f0076087c48540998abe353a003c099007604c400386d30f6e03d47ee82670e0a390c1bb413180760dbc07ac6d3163d02665d2803b802a16042c1803b0132076407e40998b06160401d800b088e0024218857d19ee00542aa8ab7013203d42fe8f6d1fd2034c00a8da90016002404480a5003a1f14339820902621cb4398864905aa39bc790828f171104c645b88890b3e119c73f86c51f2d03d601d85810b062d14052409980762adc00a85810b0636a40058447001200dc0448329013217f43658daf01962c3c31f85d504120f148124099888e160c2c080090016022401b8329117602643b189288133160c2c084470016002400a8da915ba1b2c1888daf161e08241e2863f0cba140a01dc03b01321c7406e8db681d3177432f839881bb005407e85dd0dba16042be827104da0ca43f48688813300ec184857d01d2226c1c0813100760c242be801501ea3354074889b06d61b7412b855502721f14143801d1c5e1c1438580dd08ce0b3c39888ad116e30e444484b109663d6c2cf8521013104e601d80e9113611ba098c01500760c2450680e9113637d207ac31701d300ec184904300760236156808c81af0ef4470408d8dba1edc4a6403b802a00ec04680fd0f820efa046c03b06d616042be8015011a035c66a86d30f8a0a1c00e89f31c5e1c143898c890bf62b8428040d78afa00ec06b8a65168a231206bc08d002a00ec1b582570aaa2d1436987c5050e007471787050e16119c45980dd059e1cc445b80d7111229fc490859e81bb0e741d18c8919a6094c09d835681af22b445b8c39111212cc7ad84b10eaa026654a8a83140a0fac2cf85a31aae03742918524811b0c5c01dc581002a1b4c01d80fd0e3a36dc3de80658cb6099c42240578ec6282201dc57d144a00542aa857d0076015c66a8223115a30e41a88a2080af28c402b829306de005456e857d007600742c185810aaa03a40328731059e310404c808d06320c8406b806d132a13e476586a9079a03d204cc36f04d6098c1b98b87013103a6032872d01730664520864d150d01964568c3900ca3a6a02bc0571e8e015c01d801d0da616043db8845050a099c586870f0d6204c2032c75520e5015e7fb836f045231ea01dc57d0076195439185d50b02160c0d883dd07923c1c1c485551f8602e438d8c730556015c032816a817316042be85830076195439185d503623f0c1e483891d9d01964568c390962289201dc13915ba3d1c51580150afa160405c836f0e462c34459803b1532290c4908471078a079201dc57d144a00542be81390b0202e41b78723161a22cc2c180e90da601940c189f708e200ea0c1cfc3044206c2032c0150afa04e42c0836f0e462c344598e1b0b0603a4369863f0dea019401d8a81148a2a7c2ca83c50a42224c2f6403b85263c1c2aa872d115a30e425984b101a20f7401d81250142028c7088ea680773c1c01d806d0c7a0eec1358505064104e600a857d0b06160405c82370263005451183c30481015e01f857d002a13942c18581204e060c098813900ae04f4671850f125a396a120ca1b142a282c3f18678846f1c8c1b78b0d05f60264517875508c1026601f84e5204e060c09881390276338c04c831a8173197405c40998132396a114caeb09f217c2110c3af07ad07ee53d87b31519073e07b8952836f27243974047808e14420cfc7231cb105ae1b98a30829f256c7b189568293414422a412780e6107c3c64107a12e22e44cc40938372083a023c45907621f9a01dc5df0bc201b200bc70f1321005600a80470076005c4928a9f0126415204dc36b0dba1e9a023c0170076011c00a847b01361eac49a86c50f4e1e843878991020a214c0038b05156a0de42948ba920563c3c083409b802e00ec023801508f6026c2948ba915760e4c28484190d8a1f0c00e82210f421c3c082814f020f1a5c1148148820b082c668409b802e00ec02380150d8a0074049809b020e04142eb86970dfa37e473a86a10c121a0c0fd8455045205aa083c47b00e6088429a8afd0a62207c77784770e0e0904125824915a2365403541058136024c01d86c5002e053c29a8afd103e067c777847b00ea107c15b806f0d0a3a0405e816b2115026e0498047002a007401d86c5002e06dc04d815506f2041c1fb810502ba0352083c6c508f62aec20f853515fa214440f8453020d041601d80170d8a0554023872508f6049c4db409b80761b140238015003a024c0db801708f6026c03981cf0f521c3c110853515fa14c440f8477020a1a0a110c3930a12142c20c8117103e41e20e7c03b0d8a) (ReplayFast.packedGroup 6 0x1d2c12e83ab076631cc1558b2084af225c16240ff8baa196c38f8035052e2a9412b825904ba33b41fa80ff03c23eca07fc0ff190109762ea8d2701a909663e4865b0baa1c7c01a82970e361ef44b642578cb6175438f8035090a0ed212acab30dce3e52120c5730b9108fe1108c2100e608e210dc21b0471039e269808f01ce0882119c75b0eba29ca113d08f00b5088626984790e423df45f740e789a611e4073821b80e6057c6108cc481cf08e407384a7002215141ea408f88f21c842548d25011e00445f790d5099506ae270847f0355081e3478a771506145452c41fb8ef21ddc19e8b3a83af1c7c32f874a8397057c0c141978e2e1c641dd41838b16001c2c84177888a152a001c007000505660ee8283042905563e28c288273334c695805a824f031417784e115d2044206ec71f1a19005e16d8730802b296c5a88a8e800f005c003856d002a04e403a86db01ba049c3d04139800e15b400b80150272055404d82550d8a092448a83690c01055600b8015000e15b409c86c50f423f7438790430d8a001c2b6815482af1a744a8870482ab082c2c64139800e15b4492410f8e461fca06ec41f0db6001c2b68b331f0216342888f850be5005e00b8182811b14bc5cd806583722ce200bc015011a0194003856d002e027451783690ff9005e3aa80168197191c6d7409d801a002400588ba802f005400b8f47002a005c03280070ada02342fe86d10f4e02661b48a32811b001c2b68371024630540e587110a56142a00bc08d002e0194003809d17c603d2046c0070ada005c3d2852d02b23a1c595862680cb001c2b68065043e08ca032c0070ada1b4c10f88c31465015e39186e10f41005e38880070ada14b41bb40158f86001e00a80070f56015c00b80fd0e3a317436a85dd0f420374065401780ae001c3d580170dba081c032401780ae001c3d5808d02aa1b143d08fdd002e214a046c057000e1eac49285810b062fec0524065802a001c3d5805700ea01c412b83090dba0194113905d021e214c143861f1b1a0dac66a85550e1e1c4c0fd8ae714fa190411081d70f662e5c4c7894b011a27ac04c82cf05ce34cc7ea89b08133015c00387ab07460e740ab8341032d023616a8cdd115e22b45fb8b8f17fe30e411f83e31d4a04ec04c87fe80cb015c046892480af001c3d58057090215f43928dcd0f4a09d412e82b50065015e00387ab002a015c07e83ed00ca07642c1844a80cb1eac47486e100c9015e02b813902ee3d1a0bcc1710f2105de0aa800720ba1eac1b487a50f4e1c4438986d102ee048c09a883282ef096410d4155800e16042c181788273001c02b905d0f560dac3698287043e1e8c38981550272001c02b905d06d61eac36987a30e26087c2aa810f1e8e41743d5867102ee27fc33187b3136a09020bbc2871c5e1c14644812f179e131c0bb8d68848318fc5fa87328273001c02b905d06d61eac36987a30e26087c143813902ab05547a34221949e2a0c3b58a3c82ab0cbc55c8c9b074204741738e8e8273001c02b905d043e1554113810f002a088466a813902aa075a110c2270ce208840eb422794be299a110c15515262a7c545876b148905560fd8ae714fa1ecc3208e2d131e240454d89eb05aa05520ebca570f662962087c00720ba1eac391827f07da088c4f985830269015e5a2810f00ad04e609c8a7e80af015c517415599ba22bc45a88ad17ee2e3c5ff8ad918720f8c04c81d6821f001c3d583e480770da45e840078076001c00a844b01f9007682382a8800f001c00e872504f501de09187e6800f00ec00e800700ee100c6e687c5021d03562ea8eb680ef001c00e872501aa1b6c20f8bdb00ee2ccc08e8125062a01bc40f8ad081ab001c00e80d506d21b440aa40d581aa3fda087c403123a055206ac007003a1c9401d8b18800f0074392803b0902001c019810f044e08840ae8a5506f209041fb80d48483043c01d8007003a12043928033044e295400a8d390bba0d6c1bc836d02ba054c0ac84c90a22142c27784190aa6050481a824084d7076c6284241848221cc0e48c50844f00ec492810f8076007400384810e4a00cc12e8227021e1e9212ec48102ba056402380d480670024019425980261f9a113c01d0e4a00ec58e41ff883e177405983131cc607ac31a401d83fe007401d8007044e1b6c09387a10f8a0962093c41f0e1e1c441898689024e003c1174259923a01dc387871113210956025824883ff07fc1138007208609541b6882884ab007411381ff208600ec124c7c5215109065558731115a2b1416289f0831f063c0f0423783a607da113c01d0076089c120870f0e221e6c11b841f20a61a22120c01d007608dc36d841f16663e044c885110e2e04947074237994e089e00e82270e1e1c4438982370db61aec55d801b0302382a11bc22703fe00ec00e8015000e1b1425e85fd0e261c443878ba1044a333418782298302154a113c03b003a088636287a883ff00ec492801d802a00ec110801d03fe088c66a41ff803a0884003803b06d227cc3e287110f4e1b441208832803b00740c1c1831e8d04c60c381e6803b0884003803b06d200743e287a50f4e1c44368824119ed007600a803b03060884114823706d228e4003824904aa00743e287a50f4e1c3c38886d1044e07fc098860683ff0da43e287a70d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x3dd41d08fcf06b621a21d6c5dd11aa0a741c9439b99120d9c1d0439391a623521c8c7ab0bba2a84361865d0d32055c80d85a7167625e21c0c1a705a2361c5c688dc86f30bd426d87508263199c270803d026208521bbc65b0e3e378a1b9c3730f5a296c28c8a7886e7295c28c8a7486bf1b3c366800886b31d7c4ea43518bba1b343e28723021e1cfc22d873d199602ca1a0c5dd1efd0ce603a873d1fbe0c3219bc64d0e59091e015802d041b0b2448d420985e22f2a0b3c665119d04d638e86ed0f7e187c00485770c59034e2eb869f01931ddc3038441180902963bd8543181502763428adf0e120ee42398422811324743d184630f4900763e4801c80470a4c19d831f0bf2015402c82470a96059a00ec33b0ef6022400e80070a66008a044c33b0ef21dec22280890526003c04e8c0b00b610040488aca813b01540a08dfe803b0cec3bc877b088a02241498b41048e2d9402d801d028206246ff408985260cec3bc877b16c22f643598137208e06d42fc400b85d20bb44dd82cf00160cec12a87c916dd00de65583b30c71002e064887f0ee2267c4f88a2501b2282475e8af9059228d41ad81d30e3a1ed43d186cb145900260528d05000e007c005800d001200dc09a80d301120ca43b0809c83bf193c61140a59ad60034005800906b202943ad80f5013904d605280318062002c006800903be2334104887d01eb0cd419e4031801a002400581d9106600c4737864903be23347748f2105be1ccc45a8ad901ea341409a809c841303d43af8d0483bf03d46b841358ac6235a07ac0311cde07644198649026a1ccc07a88ae826b00c473781d9210e20ca07ac007003e0dcc5ff8bf7001a002c00480f51106076441980311cde04d479082df034e2cbc150868b06461de43dd80a4826b003400580091dd20292084c69f0bae3d0207ac0f50bfa001c28e40f5800e007c052800d001600243538ae3066a1d9443e40cb8cb2175431c4031814a002c006800900622334004800b001a032c1bc4031806235c2065c0310eba3412018c03103b220cc07a81350196034a07acfe900620764419800d0016002407a87330e5a0b5408440f5806203d40698135851e1f1432e86cb108903d607a8dae82133c84774813481eb22b461c88af17fe2e3c003801f006210c4005800d001200dc35f88ff19ee1c9407a8fdb1772240c28a848f078a0824147866306ed03d64568c39000e007c018843111fe33dc39288af171e0764006800b001203bc07a890309de14547618e7b0922123c790871901460f141a0909a81eb001c00f800d001600243ab8336806300c40848d048063002c006800901ea33dc0ef8acd09a2240c6d781d9106600c40698647051e0ce439688af17fe0ddc001902083bf03d467b8569204100ce5fe80af189900c63ed828f01ea33dc005800d001200dc01886bf011219741af872706a2077c10882e50e2a17540e2803304a216bc3864109800e007c006800b00121d5c3b088cd183a027207ac0f51a0a1afc0448fe90f8e0764419800d00160024018828f070219743318daf01a6220c1f383911e420b9410681091fb60b6c6758ca91a650426172817d1f0e0ae4084439187021974069800d001600240ec88331b5e0f9c31f828f01ea3414003801f1fd21f1c16a8733115a30e43b2875719d621f44668fdb066a3e1a1c0c28f01ea34140448fe903b220cc005800d001200dc018821505ca0bc47908fdb01b236bc1c080d30d9615321c0cdc319522ff21bccb4510b103d6005800d00121d7442c80f51ad5052e32e814a81eb1f4c60e8e4501e90dde006800b001200c4044821504220b3c17282f103363c846c38fda86bb2d7c30e41d9814a0d74003801f03b20ddc67b41d99b5e0d7438e83791fd207640698089001a002c004803106c639bc3eb83db1bc63f6a1bcc089001a002c004803106c639bc7f4835d03b2034c0e98007003e18fc6d7837919ee0f9c30d8fa9113a03644078fdb11fe1f2c218437986ba001c00f8377855e0dce3ab85fc86c7199c5bc435d9a0a42141ae802320410d765bd8d6a86b31d7c43e43578a7a129a1a8c42f0e4e18e21a0c1bb04110cf63e88e4086731ec4218800b001a00243d688cd014a2d146258ea2866f2dec466432585da037218bc4a908823792188c5ef146504c60988216861f050c2a84309887611042e742fd94b6148455142fb8e4e13040af81b082231c846c9408b89a60bbc09380c30116043408887cd10850ade3d98bc90e590ad600d81430bc611041d6836300b50ab63eb84e105ea3b7449e875111b229ac5248a970c7e19844e883e7064a2a3a155c1931ce10aa64bb800713250a2e503800713f10a162288b54811711e439084e1024e022c013901f0882153a141c7530cb61c7c5ae8a35000e1d5c51341cd839a221a13fc23d12c9037638f865b16ba123406e427b8d863aea13bc715090e122401a81db1955037606e8e9e84bb177c1d58dbc84b33a8c51a425585261f24621833b0ef22df48238137072103fe38f825501aa1b2c32d80ff036a3b9c3538b5d1d3d095612a85d50cb603fc0da8295154a1c7c1e4801316ba224476b8ced07ea1b3467f425581fe06d477386970d4e1ef475d40ff81fe09541d582590f921ef471f8eba84ab175432d871f01aa095412e425981fe175432d871f1a6e) (q (ReplayFast.packedGroup 6 0x51638e814505ea0e3e7428c611edd051638e83010eb60512005c3c100160af2101c2030e3a1f243bb8779071e01643f685410a6e151421e8415003a0e4c00e87c90eee14dc75144158f921c7438f85130192105472a828f084b3a8c4e88a8f14b632e454b441582861e2c0eb834e871f080c38e87c90eee1de40a1805b18223214125870d071e14b42dc87511d460c021c7c7c919d1080e3e487770ef2050c3a4820300b6092c38685b919d1080e3e4874b028601643f685410a8a10f41c7878b03ae2acc1a740c98f921984353841501921c3c3a587770ef2050c125838f00b6110421e8c7d04061e2a064c6a70cc21f2406444158d4e19843e4870d082a1a9c33087c90e1a1c3c3a487770b72106e3f68ce8882b324c602426584e6099438244038e3a1f0434844018f4a0fee1b6800887f305f43ed83a487470a1c1b583a2872f1c1c1cb870287ef0f3c3064289888a006c14443f596760d1c43343eb82fa1f44173834518520e944c6828d16fa2cec1f543ef8a7a348a1f6c6090c1e1764643877e85d70bac5b343eb868a0f963e9878082ef1dec0bb877887bf05840c143d78cca34da1e6c34516fa1abc37c87951cad0a5614a829700d50ed62bb83b48797118c0c143c98e1e1c4c55243c38fb22eea1e0c2ef09990ee62eb86971d810426595844102110ed62bc800885370a6c03543b38026178465543af9f6618e46558fc30b650eb636386c900110e664698f3887273aa450f41fd8cae07f45b443918e3e3ac21c4c293063d0dce36b8e3286731214241806a857332143e485451885043627082ef01860432159ca5b014f138405341d7847a15243e48373047a144c2a4801d05660ae419c81d7144a275c4f88fbd133d075e1b9823d0a26152415982b90672199c17b81d7144a28845138a2d1ab61d8451580d3145d0dce1598a2286730abc513875d14690bfe1d48eab11d20bee2c380088573155411e854905721c743d087a504ea0dc458c800885730acc51a823d0566289c2ac8a28856708f42a482f3066a39543e684450a9604f45d7429d93b232bc4ee4289863617ec09b805a84db13740f184a71e2a02ee05d806a845f121c5d54227845a11a210ec7db05fd084e1b6836b006107fe3e1871110f107ae2ef83f120da15c46c882fb20d9078e29d8cf48383182430381bd07a2016a0d8c0c50a7e129a0d6c2510381063618681b082b3177421c88d503fd05261b38008822f016c2a582891f0d01be244848700d501b64d98a0714d60b6c7ec4035806a01bc2218445022e0b9403681db035a04e632e8b82822f02f423f84aa80db01b401a82e500d611f40c680c3057200f432e883c80db00d417282bd057602f40d6806b0cba045a035c06b00d9045e1728035057606b415e80bd1f5a01bc22184450872177c23e83bb094600f41f78d1902b2002417280dd1eea13b2037c2e51d32334c113403585ca1c5c3898295052e197401a811716f601bc1e784431f5604e406182b303d501be32e871905ca0a3c03784450956030c1598da480df2dec32e811717263eac172813900b6030c01e821c80db01bc0368008822f045c15982950e26031406180bd0bba0b9401a81eb0292078a0ffc66f0c6507ae22181e380b600f462b41498e2617741cc871908723f841dd862f007a084a08bc5dd0cba05240c6871307322ab408b418d85ca0af40f1801b088612aa0a4c7110e3211fc23e909b035a00d208bc1e30d863f82038c1490d322a8c73081490d2e2a3c08b807103d62a8451a818d066e29220c6c65d0d860a3c38584670d322a8c40f8a85116e22243ab8a79023a20ec551875714f22ccc0c6851305fa11ec287418d95461d5c53c896d031a14420a4c1170cba1b0c80d8a34822f3d3403881eb15461f74117868b0d2e207c34e81170e221c9c5478aa114920cdc32688af17ee2e3c3ab8a7904da2bf42f683bd1579045e55180710fba08bc34b869d103e1974147816f0d8607ac2ee8aa107120d0431981db0eae29e414e81170672381c0ff4117951e292419b88af0eae29e45c78009022e34642bf90030292144c5788a5a822f0fd41d8811715fa09b600a8dca845f01c414786c30cba1c1c2ee883b0d0105be36185dd0d361c1c219868080e305bc0384117822e143a0b7c7db146901c6038828f1469052e34d84750e0501c632e86c30e0a38bc38586990d3a11cc551822f001201c40a581db0d321a7436185dd0d1205bc664871111a625920b7c6310759052e32e86c30bba052c31a871107261a22038c65d0d861c2c2398705103e1a64551822f00121a7471785dd04da01c40a586350e4e33b2038c16f03b601c2136c6c30cba1c1440f870b08e61a64551822f001205bc34e8e2f002601c60388a34845f17740ee838902961c9c1fa83b1016608ac73041eb8bba1eac1c88dc111fa1b0c32e828f203638bc3858697103e1a74239817b03d6052c31a872707ea004c1d880b300e200241368209185600f4468821080e301c41cd822e83d70e4447e8dc10d86292455087ab0cba406c34b8a8f0c9a207c0bd828f0e1611cc34e8e2f154617740e481dd00120e6c0f583af0686006c09f8fcf07661c4420d86890956234c52d801506e62c4a1d9c6c30cba406c40f81db0d3a0a3c717817b0e1611cc0ee8009073607ac2ee8633075a02ca1d7ca07051e) (ReplayFast.packedGroup 6 0x155c44288fe86eb002c182435789c21d3a052c305014a078e0f18144860b287482c80071afd02960528a1f013b1ee404e40a58f9e1a644728ea2813b001c34c86c512f2150c59d8541013a0292181c42d11e10bbe17783ec85fb304c3538b4b1dce0bbe3c081b916750bae59c834305d5078e0038f6e81830d5c29e80c11e962f640f1819d016d0aae00382aa857f001c40442b78a420ada12ec01304b90ae60038fa084db02f413640538026014a13bc48104ed009e23d802683d7120c0f54085800e0212066c6d51ae502f623e80cc80d702f40354119823201aa08fc11f00d502de05b806a816b02d40354125824a01aa066c47f00d50246048806a802300440664129802204a2007c00f02510abe53b8a830aae29a214dc71d0f82187c14b86370b0e076214bc7c10e3a187c3d087a50db60db40ec426d8a7e09b2126c7bf0e3a3aac3d186dd076906ae17e8a8482a32e6c1cc411b823601aa09ecec90e61049e0908d03166504366e7873081db0a6414d408b866a019c3bc8445073e0e7409e824d00b5009e0608535094d001606182ef09c200fc0938da1021a0544013808b01da001414b83d11f5a267415f408b88f2022c0884027821a0bbc2708da102a206ac01380ec853b0b443228ed284fb0da41cf426f8e3e1da2070c0e119e5022e17784db203e022c2e18da084b3058413741d18cce0bcc46c87d7051e04c403a8844838b07440e2805919d1095e07e82558e3e17ba11ac0071469080e1f88e5883af075c003800b1d75075e0058088839b07342d140899cf2022454d40fb8ae63732079c7d71db9039e0058964819316143688dcc81131d8453b40538bb634ba00ec3e716a632ba005c08900a6039c512808904fa289c04480530016199c064803f003a039c002829d0aaa1f242b28557146a28a4560853d1a01014e044805314450226079801d00a609f400586671d3a2dec51b8a4d137e27d452583e711b6227440788ff0112293a079c0530016196c5298b7b0701039e00e847901f500763e480e7196a039c00e805304fa075a073c05304fa002c32d86670c7e032407980e7040628dc52689bf14a627d44d189db06ea0c1416e8039100e331c157875d0469039e029827d01ce075e52687651419039e005865b0192039c3338b7b082103ce029800b0cb6199c06489c7147e2a1c52889fd1352039c1ed8a608113312c213405384aa0224005865b00a6122c13e866701921f240eb82f501e639543bb85130849075e064800b0cce0954044848b046a09f43ae81d684ab002c029866701921f241e641918b7a0fd2079c6ad0df22d2c04f83a48113014c3b9827d0e3a1f246dd808900121b443d1848b17c6015458c845b07fd022602987730e3a09f43e4825680a709f43e480f30e3a0abc02980890572323c12c405380a603cc157871d0916002c33380c90f92312c12a84e705f21d32029c0f3055e1c740058667019206446258255053a15540298b1906e20e3a0c8c0f303220ae613e829d0aaa30f40a2419181e60abc38e827d0f9206440448259871e095e181839281e72884079801d04fa0962079c00b0cb628b400586670c7e03243b38a2b1246259c4dd89f113ae0f140e982d10572095c07943cd85d20d141e6877880ab016402a854b09f503ee27080c90f921c84088874d053a15545f78aa901f6129c25485451ed1109e60e814487ff051434c891086071b140a2429d81920a74515409d848a092c04e429d8016196c516800b0cce0a741578a210ece0c0c4eb892312ce26ec4f881d305a2095c50480f304063f02181c9d7001618fc3338a210573212c56c8bdd10922fdc4dd89f103a6236c0d382d103ea0ffc78e429d94422894005865b145a27c4005866704fa0a7410182b907ce236c4e1876513710ae644e880f195d0a76005865b0cce18fc14e8a4b146e26fc52989f52156074c1f38b52853b28840648a2b0f920ae4621851300160c0c32d86670c7e1d9c1e2848f10d621bc61c886102d6127c4c28381195e0a7407989c087033bec00542b984fa002c32d80c90f92288c5108a2b145a28946ad851312f2051213ec00b0cb61f2413e80fc83af075c4fc42038f920ae45cc41d794de28ec4e189df134a0e0452640a1814201aa005c2030f92002c6218df70f92002c62182030d32001c0a2400b84061abc34c80c90f922e545b2800b0dd6109c38e82af0f461e841c9874b070e099c0c1829103ae0222213c2030d321abc5758415846629e41e0c7611539002e10186990d5e2bac5b280c9172a002c0eb814487271e8c0b087a0871f00240c186d3158108c61b683a080171f24005838f0462080c35780c90d322e5400d8b7d108a1b4c0048aeb0f920e4c755837102890e4e0b08195028908c67128b18832b04dc7db831b032a08c21c7c2030d320324005838f0d5e2d945758513046627445478a5b18ee2e8a1c7c7c90e92080c3578b6501921a645ca801d188e3dbc15784e6828b32dc50c876514e5002e1018b7d02821abc57580c90d322e5400d87130e3a1c84750800b0f920e4c38582030d5e2d940648699172a1c745be813d026e006c356838f0e3e1c7438981450dc6131c7b7439384061abc5b28aeb0e42032434c8b950e3a3a843898b7d028204f409b801b0d5a1f2423b800b028a0e3e0eb8f6e828b1c740a283a5071d))) (q (q (ReplayFast.packedGroup 6 0x1bb400440fb8f8603ec26886e9048102f665180bc81f71f0c07d42318f861b4c1da827b0da2002430482310c190a9e3d187a106d60ed2150c2d5140109ee38787a484631f0c0ba8309000e1bc437782310b9e174424d830e84af198c80d423594ea1ecc53641f585aa27e20dec6671f3e1d420d0c30d04b106162ee846e8277197480d412f87ce1ae430a410b96ea2612071c8b5011b21847bd408785aa257a036c72d115e2e3c7898dd107c63eea032c8d9146900fe00282ed06010096092831e8003001c01f802500020e3c5514025800e000c15380048003001c00085d71ba500063b38007007e2a5c0128065154200044f68e7517362bf45428a5b021630cc30389d1077a19240434001800e00fc0328aa10ece2a5c012823500021eac6e08a490c8e1ccc4568ac517361aac146870d0b8214bc003803f152e281c012808d16722744336835b15d90196003800500ca03f2000c235000e000452d82c307b10006003823501c62a145038767007e2a5c01285e90a2624144a784f10552122c3ac8f111dfe287c45788b5115a22dc5c782ad18722224085842f07a61bf4004814706ce12f42aa84f7084a167c2d0806d0d0e29ac6e5842901de086409d8caf1f8e0004412884703420612071c007173614ac3ed828d0d561c143868e230b8207d4221812f001100fe0038a35000e00fc1c78255000e2a840718a850baa009455186551cea2bf478888af171e042c30383bd1b95042e003849681c717545cd852f037a11f201fcb450caa038c003825513da2d1401f89b3004a144c0858a5b015e095a12ac2550009095e5508dc11949042e32a85d515fa14d459c81b90541038e0038b9b0fb60a34355827b0e0900fe0038257000a17541bb82a1173614a429787db02fa309414686ab167219b438680e302ba16e401f8c870022042a150c007168a00141bb85d5004a0f64161873b0542125c77342a1800e00145508aa3150a3c444578bff07b227b40cd81bf05420a6419182f905390b0e57e8535184a1aac1988b39079e06741218125056703b418f42578baa196412b806595fa14d4032429d800e3aea12bc257000e19642ea8d9900e23aea012c007004a27b414e8a071f9e0b4c55089b3146a1994159848b04ad0a9e3328002853b00144e882df154100961678007004a0a740dd800513a20a9c550429d9a6a0b0c00d8e66804b0b3c003829d1542001433283c90e96120c2dd849d01ba009214ec141000e1cac23c81b5037a06ec02d89d1088a1104171837713660a74303447982820b3c23c82bb0e2e11f65e78e6688f31cac003801b1cce1754001860f0882334c51a438f800e3c0a1bbc65500050c5e091867485f31bf41e9800906ce07c425e42e98cba000a158c365213210647fe42ad971e0f8a0eac5d703aa399a0b1c1f102c50a7e79c81830a110a762ec80b4847f02dc25441f58eb2287a0eac1af0372016c08d8454811f03b438d400593a229240478005136607d44f68a35047e31dc0ea82e901b908fe4d98a4901fe127a0fac1d703ea175c4e8800513660a7c0478a490d2e0ee448c86830d86127a0faca4913a231dc00289b3011e2a3c0ea89d1034e00144d982dd149200e4047871f0cb60d040e481f5105a2b1423e41d589122a5a002c9d1140e08fc00289ed05a228d427082f5055a1f5c0ea427f8556419c57e423f946a1f5c1bb80f380162a8c07e8960811f28d4079800b011e08e613f9058811f11e42698239053a08fc2548d9f011e0e3c3308e38853b08e426982b101fe35f417c423f84720f441e784d30e4236cc7a88748847311e42698721053a08fc66284cb02be08e418b423f853a08fc51a84a189a635f422c808e847f134c2208de5047e35f451a429d853a051623c84d30e423314265815f02890a761ee89d118ee2a3c503847909a612844f684a305f235f454b8e6b053a2262251c4d31eb23da404744a188b228d224fca970c9612265358a0701b20f9c5f2445d8d061a1c22e8422890b1f6459a448385da394223fc5d51f290d5e17a835688fb29ac5318a0688ef0ba4467447189a6135c3b38753035511be361868287ef17a43958e910c8201c454b434b8696131c285850f08b600221a5c12316110a565b2834b05290e3e2ed838e852b151c5b28bd9037a11bc160871707ee0a52237cb65037a151c5ec84a10c1a26b41c743d597b21e021c2c7251b9a1e8c1b782fa849b0ed45e08008828b08e41c283d5095104d61268375000e05143b28135144d093612687bf0e3a0dbc1b883b5162e0022235c99b1e4a2662234cec5075d093612681d688cf26940578a4c88c31f5426e875088b31c842698d0e85f7161417d42818a760a0222bc473084d076638e8dbb01923fcc0ec44538eb20dd2228c7c3088f386c1da87a0888705d43ed86f308ea0e6a0c6c579031910e61af8727040604942f08c5304d110c673c842f800e374a216c5710aea0022213c7c5183510962bf857b001110463828e230dc50a1e7a7837481c71f6c1af88df01c506361b68ce481c70d7c00482870e09038639384111b22131407180e103191046393871515620ce21ffc7d707210f361da87a680771f1401d423182ea08c2104c17d0fb608220fec71f0fae07f21ccc4dd178d0e4e3eb8eac838318240e081bd036a09b2027c4dd009d0e3e2ec806a8703) (ReplayFast.packedGroup 6 0x7e407f882e811b196c021804500ba017c0308041009e04b403b819b0166080406e882f17ee094404640dd859e010c022805d00be0184020804f025a053c0f6826301ba256a0a7c2cf009e01dc0cd81e900fe01ec0f981c9029e17842ef81c3126202d40f7414f8e3e010c022805d00be0184020804f025a01dc0cd80b3040201ec040863907ba053c13941ef92a60b5c4af414f90be03fe5fb808d8a4e09fa027c14f1316002c07f898f12b60954027814f1316095403b819b011a03fc4ad800b131e08f413681ee84ab0b3c13787d712cd07be04680ff12b6002c4c7823d0cae1c7c4b585d503d201fc03d807d03de07241d7826904aa134c26d888712de254c40d8f6684db002c4c7883511120954134cd7d12cd023607f895b0016263c11e871f0baa01fc03d807d01021e0c09a86cb091a0aa44bd8dd9059e145c0e4808d0b4908f61368966829f06f44b5865300ee066c5ab81f8811b20c40f7407780860184022805f008201740598201029e256c13c898b0532263c0ef808d12fd011e03b804704d204920efc2df034e193c0ef8c0d03f1023613c898b0caa31cc11d82791316053c4ad82df0532263c04688b5168e264c11e8966811b0ef40464299829e256c13c898b052b0b7c0218061008a017c020805d1aee04b40d3864f052307e4141cbdd116a06aa13fc00b131d09e605981d6809f013c4b3426d84da0b3c1ff426d809e25ec3d78993047b00ec136404f8cb601ec03e8bf3009e254c4b780af01f220645c7875900a2258c11e8976829f053c13c898a84f7002c4c542798e3e196c5ae8966829f010c022805d00be018402080b3029e05660ab898e829f0564051807b00fa09e40a787ab12ce0d1415d82e712a603e440c8bf1171e22dc0d5897f0baa09ec4b787330c7e347213dc0c5052a0f520d5c64f0e65053e13c81590146010c030804500be010402e807b00fa06ac0968495116e2fc407c8953029e0aec173896684f30b3c0a782ba83571754051807b00fa1cc445a88b710c22fc407c8953017e2f643068609077a18fc7bd415992ce056477a898e82b3010c030804500be010402e80b302af1d54100414f868a259a059c07f00f606ac0ab898f0166053c0ac82831316257c16c872f116a2f7443086c303ee07242a683dd00f60204139c40b12d509564bd89931d5e26842ae847112e5056611d8159131508ee329896a831f036407b418584aa1cba0acc157131e0a0c059414f931e259c3d5814f13161ecc3d6823a829f1c7c5dd40b3830a02cc772897e816702cc4ad8157131e07a42f4818f0e3e1c8c4c589930c9e0b7c0ac8b73029d063e0d585dd03d20d0447c818e82b30b7c3d68f8281671b0c0ab898f0bba02cc0ac875912c62b7c1998966816706ac0ab898f0e26332405983b101da09b63ac896282b306ac3618157131e17743ac8963063e02cc341881f02b20474391896482b3207c08e815884c7069c03f807b03e60946328896a838f1d4c4c941858bba07a448c8185038e0944237418583d224640d58df90c0a061212acb7303f1055e0d581e91e52177436186990d061a04382870302ae098c219829116960cf20d5c1ab0cb6262c0dec2d912bd06ae0d5865b131506ae0d5863f00fe01ec6dc88b517ba21840fb81c9037908ee4c9827b12f506f631f85dd00f60204361863d1e4e25aa0d5c6550c7e177438887130e3e1894393898b12be25cc4b582d90086011402e805f00c2010409681e900f6020439988b5116e2f744308bf1029e07e4206819b077a0f144b781ab058212ac00d90470d021a0c21b824500b506ae03e80a30186342c4a9413180f602045ac840a81e72dd42054095a12215bc285406d85ce0fe2032c367104100fe20f806504f20022000c7671cc2374c4b28001012a06ac01f80ed02620cb4079806d173506ae3b38e611ba6000440f809592ca14bc08e8333044e25b4169406d86620afa01fc5e30842064c8338b9a800300fc52d87671bba25946e98e61000a2a8454281ab00da000454783f7012904c620c80651912016c15883171c8e0afa000c0010dfa0f4c0c980f31a0a03b420c83671ff9025600a8dd080db00145508905129e264c3458697103e2a3c09583f70fc2374415b83c704760cac0d1806c807f1d9c4b28dd31cc211ec01f881f0a6a047419982d2807f00fc2f185e5024a0194079897115fa322415f40658bc6179409287170cfe1064644831e807f00fc15880650832107c644831700110196196827e807f03b414c842104fd001603287d5007e002c55181bd000a199452d8a4900ca04c461684d71366281c535809519e209bc1e48a9701fa27b41f38a79015e33ac4058050812b3e7c002403f800a00fc03287d51566025451a403f800a199c547871f152e06f43908a6b140e00fc52d8065000a05a4524864307ce26cc01e80d919d63ea45cf887683a3181c30483d1035e06e4136805a837b019426e80050faa06f2098c749007e1d42079c32d055501960028065146a095407984e1007a001451a82f3051e0d8c0e88273026103ce0798a34838b0bcc3eb828f0cce0d8c5598217030e0712169c50f0696108407640f384aa03ca161cbcf0d56339a097c64b025d0ab62398e230e16389400d89808483175c733409b8ae61f1c04d824084f71f1c39186d5054d09063e387250c6e)) (q (ReplayFast.packedGroup 6 0xdc31f80f30e6900de38a803680ff01dc38a810b009a255c1ee8d1080ef25ac257804712f6042c034804d12ae01ec030805f00ba01140208081008601fc096864d00ee1cc445a88b710c22fc47bd89850816038c1de83dd12a6137c32e83b30c72177c11f407f92d612bc0858069009a255c03d806100be017402280410102010c398807f116a218404b840b0c8e260c060c5d506823144100875b1325025e026895707ba0f9c065898280a7137c0604047831e25cc4b5810b00d201344ab807b01021cc406e88b5116e15544308bf100a225fc02983dd081618fc323898307e617541f8834118a2264c3af855912c625dc13b804680a725ac06e855500d21cc445a8861116e2fc4028897f010201f444485a50a2625cc085872b009a255c030805f00ba011402080430196146c3238f7b077a06f44b785150a4225dc4c780030902142c2678053012e1a9c60741bd92e601a403d807d155231fc26a84ab19be254a028c97312d6042c034807b00fa0204326806d081625bc1ee8aa918fe135402884ce831f021c06e417f8f86114470d86d10499042e085896302fe02fa098c963017f25ac05f89730e4a04c205fc05d00be010c0308041008a02fc28d418b92de01b44b5417f821605fc4b1418581c6254a0bfc72302631d7c4c9410b807e25ac4b3836913260d941b380090e5601344ab810b0e521d744bb8b4502fe263c098897a82ff19741af87db02fd042e08589670e261c3c034804d12ae01ec030805f00ba0114020808100861c9c28d86470e6a22d445b828f10c22224205875b07ba261c1d6820b030a15c42398eb908ca1a6c40f867719123e6c10e418582161c444bd8eaf02621d742aa898f1b9225da0acc3350e26019c144877882631ecc06e808712e61c940e3408b92d601344ab806100be0174022804100861eac3d6899317a20824392851b12a625cc32380e3103a261201fc95f00d2018402f805d008a0104021803f102e2fc461c88b70116254c098899305521c9439189730a363714699897b12fe259c0aac949029f1d5c4c7413180d21cc4085c7b10f5a25ec059cc4b131d00fe034804d12ae018402f805d008a0104021803f116e022c4a980e312e61c9c28d8d3312fe259c6cb895b17fa25aa045c8b700c2017c02e80450082010c059808b13261c94391810a811701344ab896705e21eac3d6808b131d04be08c805a807f018402f805d008a01040218b63007e264c39287230a3625ac32389848217146c4b980bf12d5038e4af806900f601f40c7403f91121c4c388807d0102259c071897b0f62168c4d085550ab2144c4bb850b023a142401f85fb0b9500fe38885090a16048c030805f00ba01140208043168a00fc0ac40e392ce038c07fc753131d038e38987d3066a07ec144877a81bb01a479640cf8f661ec44c7899301871a9c5b640bf80d2191c1f38130816701a439840878aae1574154406d80d201ec04083c50c9a033c399406992ce01a4043895a80d301b44bd804d12ae01a43c182a912be0b6c4a9896b01ba263c06180b30c9a02fc1a18d4b12fd03763e28345013e0552061c7b30a2e013c396406980d2254c16d895e80d3264c036897b0f6201a43af8962816701344ab863f0c9a191c4bf8983179e11fa034c04d12ae25ac030805f00ba011402080431b2e2edc096806912dd01b6167804d12ae257c16a82db12b6254c4b3817d051e08240368cd3068a263c0e3808d88ea1f6c1d1836d076a00242e78445084d01fe02689570c7e1964085872c80ef25bc4b580698c9a1cb41e280e2809f22dc44489a0809b01344c5805d00be010c0308041008a013c28d864900fe01ec4af82d903a62d5c0fb405181a2073a026c27f12ce1f5c02e805f008601840208045009e146c03e804d12b625ac32580771ef626141de8edd0942254c4b780fd015e25dc634806900a101de02e805f008601840208045009e146c026895b12d6192c432883712be017402f804300c20104022804f0a3601fc03d82d1046d013602e805f008601840208045009e146c4b3895f12d6074c03b805d00be010c0308041008a013c28d864b00fe01ec040804d0e3a1c844c989731d8e04bc4328987106e0ee40cd81f280ef017402f804300c20104022804f0a3604b4322895f03a6259c4b5805908b203f43ab897680b325cc76383e7187e2172027c967011a256c027804300c2011402f804100ba02cc10081e904f2262c02c812d03be263c14a818b0385016613c898b0476195413c898b00ee013c38981e900b21a9c4c780c30eb206144b1819b01da097463940598caa023413c898b00ee013c389871703d23b9c0cd818b037e061402c87ab018630144c740c38f561ecc3d6897b13261b2c153408d809e02cc14981e280ef06f44c589670fae06f44c582cf0721013e021804500ba017c0308041009e04b4046898b0c9e01dc4ad82df05063d8a03bc0dd131e010c022805d00be0184020804f025a02344c5864f00ee066c07f829112ce2d141a287ab059e0b8c6318953018602fc1f5817681ff010c022805d00be0184020812d0c9e06f40c240dd8086011402e805f00c20104027812d011a262c3278077033602cc1008527112a20dc0de81f8811b02cc021804500ba017c0308041009e04b403b819b011a09440218061008a017c020805d0402) (ReplayFast.packedGroup 6 0x4b401a864d12d500d64b3803f0086011402e805f00c2010401b812d006a25ec028818a806b01244c9803f008e1eac01a805904e20db41da800904461b4409887a080b300fc3d58049132625ac021804500ba017c0308041006a07245e88c0300b2146a024c03f008e258c01a81c912be01a46d18048808f010c022805d00be01840208037025a011c4c987ad131e25ac5bd806d12dd011e01a803b0d2a0da400387ab008e25ec3d98051131e31ec19a8779088a3edc2a5404786d205fc625808b131d00fe021804500ba017c0308041008e08043ad804703c6259c4c98043008a017402f8061008200dc0968035039201a43e2803b06d2146c6a986b7007e1e8a023c0690086011402e805f00c2010401b812d0e5e22b456280350392257c023851b1aa61adc4b3807712c60124162899306b61f1405f87a280ef01a401a81c90e5e22b4562895f1b3a259c021804500ba017c0308041006e04b403480350392011c28d8d530d6e2f9c0f382a50e7e264c07a80fe808f01a439788b717e222b4562804712ce00d40e4895f00d201dc4b18049058a264c1ad87c517a101de02689570cba0a3c0b78cc90d86177401a81db03ba082c644805b00ee25ec0c78973040633ec076811906ce05b4072816280ef1f6c0bd870b073601da023c6c3009a255c32e80350392257c03487230e4e264c4b98049031e259c4b1897b051e1f6c0a58c891f0e061201bc967008e25bc01b804d12ae198c01a828f0fb6304c027807b132601fc22b901b04ca17dc365836d03ce061c118407f806e01ec4c9804712de02f401a81c912be01a435582c30a76254c07d897301c60364563407b806e011c4b7804d12ae198c3ed828f182603fc027c6a716960fba023c037009a255c331848b008e1eac4b3828f1826013c3d6898f0d4e2d2c177404f809a255c0238967051e1eac01b8663006a264c027898303ba1b2c0c680770e15013e4b38037132625ac4a4898f00d2018402f805d008a010402186470e6622d44308ec70136055a023c0690e6200dc02689570cc600d40e4895f00d201ec03e88ad116e2b145f88967051e1f6c60980470092258c6cb8c8912b63e1c71d8952808f00dc4b38155055100de4b3897b006e011c3e287d11326263c027896f12d600dc0c78973009a255c33180350392257c034806100be0174022807d00820204021873101ba22d445688b70aaa156456c8ac5111225dc2d285130092258c64c812308720b1428d87890c8e185a023c06100be017402280410086011c4c7807f0d2e055a027c0690a42013c788407f92f601344ab828f00fe198c674407f806e063c4b9804d12ae198c01a81c912be01a43548e2f04ca1c3421d860f035e1cc406e833903ce22b42aa862f0e4e2b146fe4047809a255c33186a71fce35645a58778806f01344ab86630f561ec43d989671326263c067828f0d4e1fb45a58ae2806b01344ab896b006a1eac01b804712de01b44bf807f12f61ecc4b3898f019e0a3c353841a80ff011c4b7807f0552264c01a896b00da25fc01b87ab021601a40bf896312ce01344ab828f12922e244c7895b10e2254c0be82f104123e1c1d182ad07f501fe01a896b008e25bc036897f0f621eb44bd89671292263a023c035008e263c3d687570551014e23a8cd680a31ecc4b38b7b131d00de01b872b000625dc0a7896b0086011402e805f00c2010402689570cc604b4036896f008f2dec4b34037809a19744ab4035809a255c028865d006e01fc63f8973008e25ec01a895309b2014408581eb012625fc2ea8053131e1d6404789628127024c45a886100a200dc4b9804712f600d44a984d9009a255c07083dd03d601fc63f896b021601ec040864d080e0ef40598635012e2e2c4c740b38bc208fa04bc96b0c9a22bc5fb804d12ae259c01a895305e20144030805f00ba011402080430d860804293819b0271024e4b5806900c2017c02e80450082010c049812d0c9a1cba049c051006e25cc023897b006a254c26c804d12ae03841f9807f12ce0bc408585d504120a3c3ed825901260a0203fc05112d6042c026895700c2017c02e80450082010c4b7806d12fe1964060403580a225ac0858069009a255c03d807d010200d44b780970e6100d64b5896700a200dc4b9804712f6042c034807b00fa31fc2688035116e2fc407b80d100fd00d6034804d12ae330c39a895b0c7e193401a847f12fd025e03688b5116e25fc4308bf1019603e41ee80af080a34b44ad407f9766132403f899280ef11cc004405192d6017402f804300c20104022851b0c8e014404b835b00ee259a04bc95f0216011c4bd8097132600dc4b9857312d6191c040807b00d21cd445a886108160f744568ac5058e259c0688077099e07fc1094097808e25ec3a9875f0166029203fc5690eba25da03bc0690e6a22d44308f7b077a25ac040807b08160f7445b8bf1006e25cc023897b0216257c026895700fa082414787db12a600f407c8211042a028c0cd82e512b61fdc057832312de0e842688aa90b5a12b2028c05d00be010c0308041008a146c4b5864700d21cd445a8861116e2fc401b8973008e25ec395804d12ae000c4bb8663025a01442b9875d132500de4b5806900c2017c02e80450082010c25780370a36191c5bb8ec6806f01dc4b584af021601a403d808100fe)))) (q (q (ReplayFast.packedGroup 6 0x9457e819307060a7c20c805b00b203140da80490236072c22a40598e421c7c042805f0e221a5c387802515fa0e0c14f84190326090402c805b0e3a06fc1438cd1023a0f7c090402580be1a5c120871d0e26090c0d9824f15a20094143405f8e3a1c3c0eb80610d3a017c833828680bf075c02f83ad00161c7400287130cfa01b40328b2680db1c74143406183ae017c1d6800b0e421c7c042871d0e262bf486984190cfa13ac02d8d8f20b1017e0eb871d050e1c8438f80850e261c443878105041624e46b3811d0a1e0d2c09f84ea80bb1d4c00240598e261c440ea81b9035e072c282805b0176028202bc7210e3e1c44387845d0d06014c1d68095033a0542028c71f075a138c3ea8721001604d40b980510b9a2594029c529010901462b78964809b0cec7cd8176808f011c182402d8f8a0324016403f8f8a0e72007c7c5000e0b9c1978293176a0da401f8b0102e204a400780b5057900fe197827c807b35d452c402d843e0022014c029129600b44a780070eae24ca016c02900b100ae6748781051a2d92014c92316f6248c014805d128e00b4487802b00ee1cc2014c92b00ba251c016890f009a244c01f894f007a24fc3d587ad0f62252c49b892712360b6c017893b0c9a2d64014402f851e197417e402d809a244c01f894f00ba251c01e893f005e00b43d587ad0f62252c49b8923051e3e1c5a586ad00a500be491802b925622d443088ad124e00a449d8ac5005500a602e8947005200bc030402b923600ac123402d809a244c02e8947124e1cc4396864d1276248c01e893f0baa197402e894712360b5448b81bb05d500ae0268913007e253c02e8947005a00ac16682d5123e365c48b404d809a01744a38653124d013602e8947009a017402b8946807f01744a3802d005600fc489891b05b2249c7e88d60807f249c01f806d125e00f449f872300ba251c365864d127617541b080d504d60bec67d8b1115aa01444a5403f80ba251c01f891712360b5402bc05f0e6500fe495806d125e015c01e893f0e4601744a38029005e249c03d848f10de2184204863f0c9a24ec2ea81bb0d9600fc06a4057800e24cc01e893f0a26145428c8937129615cc3dc8cbf0eee015c1d48eb5001210fc0a985ce80db001c499892b00ba251c257816b10ee2e3c48d806d05aa0b6449189171226249c03d848f0a2614641fe894a80f700f449f83bd078a2e4c49d406d895e01744a3816b101e22dc43f8771007a24fc016802b0e620b2c3d5806986b62f42030c64d1e19017601e893f0016252c02e894f124600ec028c759123d00f6036806900a224bc01e806100da18fc76b892b0e4200b4014802b0e961d2449382cf09b6192c487891307ae246c6f4891680db3754036893b113e1dc444e8b63007a0184028892f005200bc03e8927178a3c34495406d913e1dc4016802b041a0184028892f007a1c841678b70807b251c01e894f12460144497806100da250c0038761126501b639286c500d901de16d891a80db18dc10987a2807b246c01e890f05b601dc016802f0c36227c3b8807a807b246c308802d005e01b449b87b100fe0b5416c89171246244c01e89271276066430d8b7f066d01fe016891b00562154164406d923601dc030802d005601b442582cd123e01ec16782d505b2245c4918913065e317a03dc02b005a0b22036c02d005e020a030c9230fa2252c3e28753129d00f60dd82e5051e198c6208217041e01846a58b6b007a0404408406185ca198c0dd828f042e31041a18b390bb234d405a803c80bf22b4562824680a301b44a7807b0f7a017c499802b005e01ec03084b910fe1dc4036894f0e3a01443a5807d859e091a03dc9471c5a01de323892680db017c3ae893280d324ec321892680c315942ab8005026a24da02fc05f12962d14491405f80be251c003894f0f5a249c016802f0c8e2afc396405f800e253c02ec00b00b31d4c4a540518c7e38b2026c2d912350126037811b0141011e6bf876514ed01161168225023e045420b805a80871a643e8877900160cd450d8b450eca01060058a74806f00dc17b848c807f182c1d58890806f3fac0038a271fd627c4020865f0bba1b5438f80e91fd618d401b81c90c660f7409a8a29144a00fc19289d680833fac4cf403f8aae389a01bc2fb089500d601a8037131e1d4c154403580b201244b9804700fa020401a897b010e07344af403580b203bc01b898f00ba017c02180610082011401f851b009225cc01a898b009a255c09a89930aca014426e896f12d600f428c83e71ab630ec4bf80af18f2256a028c03500a2262a02cc035131601344ab895300b205a44bd4059809225cc01a898b007e254c02c80fd12ee25bc01b898f0a32017402f804300c20104022851b008e01f41c0896a80b300d44c584e100a301344ab88d912cd01264b38035131601344ab804909ae2362024c04d12ae00d44c587210cce1f5c1bc8b35007a0712023c035131609fc01a898b009a255c4b382f30cce011c4bd87af119e264a023c035131601344ab896711b20a3c33382f30f56017402f804300c20104022803f0a3604d4616846109ae264c4a9896b007a25bc07e8973042e25dc3c283e70a3215944bf8c3b037602bc4ad403f809a255c01a898b0e3e17bc4b3403784f600d6030805f00ba01140208043006e) (q (ReplayFast.packedGroup 6 0xa3c01b82750162029c1bf808d06f9017604b89df008229d4289853d00ba293406389a4816300dc13a8175075a00243688414810f025c04340a9806e1b0c3658414814f1f6c43a804e80bf01e44a48a7680731f6c3d38e13079900de04d8037129229ba01bc03700be1f6c0548039014e16dc37d83a0807302a43ed8037008229d404b89df00721e043458b7d02f60e7c1d082cf051e270c0d5864f034e3482054c7db008229d404b89df06462d2c23a86ad072e1c2431f828f13860b7c76d405f8fb6017c5a5854108ea1ab42e783950e11017e3ed805f014e2df437d8e20814f11d43ed8857009e1c04415405f8fb600e43c0821d16f901161158225008a0024209841d025d00de0208a75012e277c0fa803680bb1f4c29e8543167615041a38116806f02a44b280a9014e00dc75c8699082900de1ad89f9006e11d45a5403796f6293404b89df0fa6010453a8a3b00ba215c3c0863f0a261ccc45788ad171e2b140588a7115da270c01b805e816319545788a6e815f0d940a440a9814e0da41b6836b076a284400480a90f8e11cc22b870b007216c45fc40a98eb229da053c0a704ce11cc38086fb0012215c1b38ae514ed029e0538267076a058421685932062312c4b240a787160e1c1c685d10b9e064404dc07914ed025e03c8c8f14ed025647581aa807f010453a803f13860b644fc403f944e021c1678767051e35fc4b2832f06d200fa043c9df008207d453a407980f235fa042c7571409005e54f8a05002e26c2041c435111d01361b8836f00121b4434c80811632116c026868481031a643878683009b0c1c3bc402386760a4c0bb804d208e04dc0c4802280f31d9c4b28e790f861b1403c405f934a0b842338a4d147611d45a5805d009e144c040805f115d020617087db0e662ff43268a71005e29ba02fca3b149a2e3c5ff8ef71b0e29bc0cd866307d9017634586a714de1934814873280970bc471b40399a0e2cea01bc28f1f0d009602e80070eae010200ec025003a08e2012c04b148e00dc02f8025010a28cc04184a0806f28140128a9500be26c4534803707b6273a012c04b151a00dc4e780250ca2291a012ca050cb600945198b5d13d6012c54681a700be26c416b865b004a1f5c76b8a4714d200e406c880703920d040eb405f804a0e4c519404b9466012c012805f152a19842f787d70151017e0258a69148e009432b85d5140a026c4e7805f07320f0c5f98a5913d60ebc23580971361017e04d89cf140a175432b801d00be02540258a69004a2a0c5ae81fd014e0ebc23589b10392020202fc05f152a17540438025015e19841ab89b1009629a400e8de10bde2d741ff8a05075e0b3c06c81c91cb9017e04380250cc20d5c02585ef00bd02be01282850731021e0258a69148e009452c80fd0cae175404384850fb20f0c5f989cf0e9627ac1d789b1059e281404bc1c901b23822043c0fd03fa012e00e866114661f5c76b8238806f0094188401d826a291c04b8a69000e0abc3de8025003a012c0438d65151a00dc54a9073193a190c3a5887f1bce0bdc3b886b71b36325201bc04b006e075a025c01d0f7a28cc057844b17a2123402583871c4902be04b87bd004a2a54054c74b05ea017e02f8a04803b04d4523809714d2001c157863f0cce196c4e78a951c06007204bc0bd1465021e0438a32805302a4058802881270db40bc408f85be069c5ce8f8280f325940448447011e0a941e64041944e002c53b8095004a0104539873f08a5010604b89df0126270c03c89a505ba010453781a7001629dc04a80af1846223444a8b43174e2d241ba803b080629c435b8d8513f101e60208a6f1476025403c8a4d078a04d400582070126270c04b89df034e02bc56d4097801629dc04a87bd026a010453780bb14e2289c51d8097134a01e40888a4d040e29746ad84310aaa0a5a04bca3b017629c404989c3012e025451380bd8f7a076205dc0950cb611dc51340b3949a2cfc51d40af8126270c0208a6f0ca228ea042d001010a379204dc0250bdd024e01285ef144d010602087d7144d010651389f90082025411186570baa00940d0865708ee2da42ea8025166a0efc17f809308d2078412d8ecd0932377a020c0411476025409a8025166a270c53881d30c96026c34b82970536155452e83db07ce269403c8a4d040e346c1ae83bd0d6e100c3b7409b811201063958040812b1cac04a409794ba0f6c4fc409580822592049c0250baa195c1d7863905f62d32047c76712ca35fc3ab8369144d022e0cb80ec809f2d2c1f2402b8d4e1f4427486551696013c015408785e6059a042c21b0441020e2208f690289020606c87f51b8901fe2eb8c190c1901f62f2868680f72a6415089e680ef08941a9406d80de04942874065936a27344f48a0280c7027c61440618f760da40ac405194e232bc51d40298052014202fc05f139d009638e802501cd017e5348a4707b626c201ac03507d1016601a8ede805300a45694057805200d40314053806a1f92028c035199d009e01a8ad6804b075c01287210e3e021426e8b5500a61c3c0138697050a3d2c1e883b903a2070448c8056804f1c8438f808509ba2d5402c802700a234f202cc7210e3e02145aa80530e2213743878f931eae06c48698049875a2f7a012c1d700be1c8438f80850e261c4438786970482) (ReplayFast.packedGroup 6 0xdc7cc40558a260172028c06f000e4164028800b00a6144c52c800720b22a8c54f85e3084208bc03080af00aa01a466d84251d12019c534406984564264222835280ab001c82c805300c202bc117805900aa0c84115842480cf002c54f829301da27ac502822f05aa155409e810d07ba035a02ac00b00a601bc534800720b22a7c05085e3084208bc2aa8061015e0c6c55c82b507760f7402a813c80c3001c015405d800e41640a080170bc608bc0088ab9015e01e42b5822880b3002c003905911fa37045cd802b015e3e6200bc00b14b22a7c0518491171e22bc6528055016a005a02ac00b153e27ac16a8a0480a701bc00390590a1e106421080ed06963224519405181da0282015c00b12ca01bc82c8aa31d1a2a7c480807300ea112436386fd083e014c76c8051151a1444534851318d6273c2aa856b05722a0c39688af115a22dc5fb8b8f18722224259859f01a201542cb89af127204ac3458a590fc232f418181a5005501560058a9f0e2e178c05080a30922023c52c806b13d501465518e8d20b2259403a805300de107c288856b0dfa2a3402a85dd152a3274028405580162a8c746896505d22a7c82c807500a601bc20f85110ad62a0c22f8073057229a437e8a8d1db226bc49c868b14b2016402a80d11e1621dc5fb8cbd148d01660058a9f0e26022c66483bd02062a5202ac96515463a3476c8597028226bc037841f0a221bf405087411cf9014e037842517b6381c2f1812480a3002c54f8aa31d1229a46f084b119522cb2026c6d3001100fe02a803e8083001c00740258312079200ec4230d7a10dc255400b8016009400e403788f602bc76c841f0a622bf42888c89044a01e418f8717062500160028aa08057014c23640238bca02b200fc7a316562bd200cc6c50f6e1a64571804d0f46321419f870f16562f7a007ca27001e29dc00c8a710046007c53c4023801e257200fc75900762842007c01914e200dc536804114ea003c3d587b100fe29e401f802917a20db40c1835103c5003e00c8a71003e008c52e805514f200dc007805902c21d7c508802b00a1016600c8a71003e008c52e80550e4e00dc2c783f308c60352007c01914e2007c0118a5d00aa010453a800f13be00dc53787d100b2163c02e89c305be3e0c32781a7115e2fdc5bd80b280bb0a3c32e8e2480b31f4400c8a71003e008c52e805514f20164147851f066a023202cc01914e2007c0118a5d00aa010453a800f13be270c7a7859b14221a2c70e405599fa0bea011c01f003229c401b84af0b121eec034804114ea003c4ef8037003229c400f84af0b1227e416a8731115a2b1416281c900460da41b6818308be0ca40f14023806e0064538801f095e01742c4401f803e297400c8a71007e29e4011804114ea003c4ef89f905aa1d7c3988a11115a2b143e8805506b60d9c09e82c506be0f7411981c901022cc202ac01914e200fc53c80370ebe0154508401f803229c401f8a7913f21d7c508801f0eb629ca02acb7b00a1008e00c8a71006e29b40208a750aaa00fc53c87b1003229c42aa803f0046105201fc7bb19fa1c8c60484008047155400c8a71006e008c75087bb021d008e2aa801914e21c9c01f802313f100fe3dd87f28047155453c8ea3003f0cd400c8a71008229d400789df05aa008c01f83f307e2007a01fcc4f06720b5439385dd099e034439888ad158a0b240e486c30c79007e62780ed06360c6408f822b003d008e39385dd06b602bc36b83f306e618cc0e4863f159100660118a77003200fc1b48a790eb603d4539403f804629dc01f8019006e014602a87d1066a05dc033833d013e200c0ca40298fa20cd41b48061163a1e8c1e5851f0dd6387200cc02314ee026c0208a7500a229bc00789df012a01445378a3b078a00dc536804114ea190400789df11da22bc5fb8b3f035200a400c87fb00b23742014c8ad187222bc5c7803714da01fc52e848f0b3232ba00cc641115e2fdc59f81a7078a00a48528018805319044578bf7167e068c0d48cbd116a21845c783c5081a102421583e10052124a04accdd13f101fe01b8a6d008229d43d8802d14f101460118a77012a1eec0618cb714e61a7c5b08b4b1656110403f403f80462dec53b402395ca1d9c4b28041006e08d453a803f005a1cc44568c3914ba0da4308875514e609242aa8050801f02ec0548a77014e010453a803f0e6222b461c89f9004629cc058802d06d22974124800f0aaa355c4d240bb8152011a058c9650153008c04b8a72814f008c5398037008208d404b8a768047008c3358088805b1c943e2802d05f61b4c7f6402d8f8a1c947f8802c804700dc335802303c5018e3e8834500c5008e3e8806716f6008a04dcb7b1499025e1a2833c812b3a8c53c408d8ebe284202ec7bb17a100de513803700ba026c043c6e90dd61f6c3568b7d1696150c0bd83a10b9e01e613a805f82c2118c004405d9476025c4ef804114ea017c537864d00f229dc043805d1386069c046853d012a2932046c09713be017c537805d1386069c020807914ee021c53a864d0fb61e041918b4e80bb017c03c8a77010e29bc0548a71008229d432687db006e1adc04b89df00ba1e04191808d041226945fe88af116a2ffc56c82a3185e028c233832714b9023602f807914ee1f6c53780a914e201743c08335009e))) (q (q (ReplayFast.packedGroup 6 0x1963e880618ef21ddc0228b4a80330064030875b00090186020805f8ec2006202ec04100061d844f34029805a00a202cc4f10a95003e287800e80af142c0074055824a003a029c539001d014608e800e8093048c00740478a66003a022c537001d00f62b4800e807714b400740398842003a01bc419001d00d6037800e80631204007402b8fa60fd2014cc4b0051006e001801a80231e4c0084007a0d2001a006c5070019009e7e780048047142400740218a22003a005c00b00f5007e0058e3c803b002c032401b801601c200cc00b1531005e0058a028027002c54f401180162912006c00b14ad001e0058a8a8007000436280190f6e1a644bc8ae3000e0d1c0018b4a800f1edc4bc800d0d320064362800702860d3c1258245010626242f18c8d1605003634c87b700321b146188779069a3044001c01f086e2442000c001053a0222000c00112ca1b140058001001e1d5c54f89650022004c54680170bc61a041d880030c7e19040cf8a948007002c0008965008e006c00880170bc61a0c11582fb076a1a0422d818306e2003c3ab8a9f082e0074001872d001a41746448afe800700044b280470036004400b85e30d0608ac17d83b50d02116c0c1800f0eae089420b805b00061c4c0114003800225940238011002e178c341822b0d020ec400787570006008454a86331fbe0ca2011c1f1066628ca010c00b003600440008965008e005c2f1868304560bec1da8555001e1d5c54f8a69115a30e4259867111ea2b1445a8ad9115e1a0422d8183028e0edc10c83a700262a34480844f140a036c01386170e360a4c4f582d5186a00d40d1880c802f002c00e801b0aaa0004007875700262a340088003153e011c4b280ed00420ed417d8023019a1a0454a870f0e2a190400b8b2d115a30e4502800b001e1d5c5348a9f008e03b42598d5701a226c405080a3016e02d410389eb05aa00f2011c00112ca011c00d801d01da003c3ab802105f60ed42aa8013151a116c0c183710046003600d800112ca1e3c0078757001a011a011c00b001e1d5c54f804712ca2bdc5028a950c8200ac3968cdd00464172015c00f0eae2fd200ec00b00361554000800f0eae004c546801100062a7c0238965022600c438a85e30bba024454a864100560e142c282fb0ae61eac1158685081e0074103872d104e13ca015c001008e000c00880310e1e00aa018c683008a1a02015c01b02b600040238965005605fc0c1402b80160004023800f0eae006c2aa8013151a004454f896508b603343428a95062a1e8c3d58bf51659008e5da89ea8037000400d8965001e1d5c1248a3280370004023800f0eae02644b240138002003c3ab8a330002011c00885d70d0608ac4b2801b05f6004a00dc00112ca011c1b482488027002c000800f0eae29a454f804712ca00442eb868300061a040228bb513d608ac50282d506d20ed422d867103061af400d8731115a30e46e289b100260c2c30686071232081406f40138bae07c4191801280371eac12b894080271df45c840118d2e0004007875700061d9402389650026005c5198723152a1c4c388870f103e0da4199824900220a9418d81f1035a00c408c81331cfa0b041de8df0802f002c228873f20b9004e000800f0eae011c4b28013007628ca009c00b0002003c3ab8a05151a2a7c4ae866b152a005c00981e905b2074c0db8b231aa622b422682610d822b1445382c9029a015a009c001001e1d5c40f80470026259200bc00b0002003c3ab8a9f152a281440f804712ca4134009c9cf146600463e2836906660a3c01c90a315fd003639f8a32800700040078757008e259404c8be68003001c82c80010246000c0768125045a179400686891742008c3f7841f015e0dea006c00720b200ac0004003800e4164000812300060eb47c24003890e10842f1800720b20004091811d00b6000c28483ad0301000e00390590002047427c881f0325000600390590002000c11784210019000e00580070002004c3a984870842143c5cd8dc100910006005800720b203b400b800106360c7c113822500de0d2c5cd8dc100220144001401180de05840ae851109ea0282000c00720b2005c00887530002001c70a40018016001c644800108323704599852b00d900465198017000e416464484191666004200bc00720b203b400b841f0cfa0c8405780071d3d005e0039059002e1444286806f045a01f400d8226802f002c003905901da00dc231812700de01b42898b9b15fa370403c8321045610940e580a1002e01463a98049800228d201bc2251f320c7c13a82530d0e1c5402f8510801b3e1423185e3044a419c129831d1dfa09d4006402b82460eb2001c00b000e416400980ed006e2fb440f8125002200ac004822b18ea0d5400182670e0a1c1c2df87dc806f41640a18137098e089c01580088027001c82c85e3084200dc0098011146500de08e8123009100460039059002200dc0378ed90a1e02bc20c842101da3ff201bc00720b200dc028802b015d0146005800720b203b402c80d100de2a7c55c83211ffa27ac11584370a2215542128a69140a0b547b84037800e41642f18421045e01840af80af00d20032008c00720b2014c02e803700a2050402a80110526016201bcafd006e14c403b405d80a601bc003905901da0164050805515fa) (ReplayFast.packedGroup 5 0x3e0028009008200846258f64800b00240058005001e29ac001c0290006078a007c009004a003c0058013002f00a40f14013801200941e0800f801600145bd80030036296c5478a85152e145400b80ea80131d74012400580160a3c0168009000a1a9c3318fe7001e004600587d10d4e33a421e8f78801f002c3e8866301a61a9c12b802f00650026031800a800b002c5bd801f005a002c0078011002600240028a5b002a02e4002800b000e1ccc4578b8f091e144c07881e28027003c009801f005a002c02180b9003a00245428a8f1492296c4518b8f004d0076005801100c9003e00f802d001200c4002400980121d7400c883f003e02e40038733115e2fdc00587d100c21a2c3ad800e8013002c3e886990011004e005801d16f6004a00ec00b02fa004417884d9005635240274013803e00b40098031003900b6016800a803b0074002403380160a3c3e8808708223f9c13a8475169620ac027403193da292452d8015136600cc54b4021983a002a00fc00b004200fc00f802580161f4403086af16fa019c636402180161f44361869902750076020809d00bd003e5448cbd1485002e0058003145e01a4005400d99620cec1498bb116fa411c09b8024801728d43ae8eb31d061a640078e830d32002c6428227006a00340108beb045600747714021990a0c7411280310efd003634c800b190a0034010822500720aca007c045006e003c1968034801b003402b803180a6016a006c0450019004e3ae87cf007600c401e8012804f001c698400f806e003c005c00b00920eb2011c7650149007e3ae83c0802f155c2ac8a6a80271ddc3bd82530046015c59588ca801701440138bed00a9001e0038041002d001e003801f0eae004c02187610015005e00f8007002e010c00040278072178c3404017802e009a00ec7170bc6015418f40178eb6002a003c01d000e0b5400f82cf00020a3c02e89ed17a60d62008c28f16fa1f441a4804a800f007c00e8017020e001c14786630022281c02087c50126011c3538084808f1f14147901b1c460132008c001000e007c79786a700131d74030400780d6005c083801d003e0b3c1478007140e000c3e280930016012c1ce836b00121b4400887551409004602083f904be2df45bd8f77087a0162003c017020e0b3c035801f003a0a3c003825f0001003601b8022800f001c00b8011020e0b3c035801f003a0a3c1fc89fb0f620cdc45b8889115e2e3c289806d02ca16842ac8513002200040238af1001901b6167806b003e007414783a50fa20002035c01f00020cd44f787650ebe0a2a034c7610081019e029804500b500961c484c70049)) (q (ReplayFast.packedGroup 2 0x25c3e8800c8007000c00580430032000e001800f00161f44353800903c5000e0058b7b004a002c0018f8f000e00143ae8a8f13a2296c0d58515115e0054055400f80161f440028b6112f204245a540099c3a002a002c00b000a252400580050d4e198c7f3828f0021001600580050012003c01080170781) (ReplayFast.packedGroup 1 0x10016000c60e80250eba000c0058761153a00a401140038016000c04b81e30016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h61 h91 h100 h120 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3375,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z987,(R Z4072 u91 91),Z987,Z987⟩,Z1806,Z2580⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3733,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u120 Z1193 120),Z4144,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u121 Z2102 121),(R Z2747 u125 125)⟩,⟨⟨Z564,Z3935,Z564,Z564⟩,(R Z1426 u91 91),Z2313,(R u120 Z2904 120)⟩,⟨⟨Z787,Z4002,Z787,Z787⟩,Z1615,Z2422,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3439,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1035,(R (R Z4090 u32 32) u100 100),Z1035,Z1035⟩,Z1895,Z2623⟩,⟨⟨Z417,Z3816,Z417,Z417⟩,⟨(R (R Z1291 u25 25) u58 58),Z4166,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z2161,Z2785⟩,⟨⟨Z619,Z3952,Z619,Z619⟩,(R Z1480 u125 125),Z2341,(R u121 Z3028 121)⟩,⟨⟨Z850,(R Z4020 u100 100),Z850,Z850⟩,Z1637,(R Z2458 u44 44),(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3568,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1086 70),(R Z4107 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u70 Z1949 70),Z2649⟩,⟨⟨Z460,Z3874,Z460,Z460⟩,(R Z1320 u122 122),Z2214,(R Z2830 u56 56)⟩,⟨⟨(R u70 Z677 70),Z3968,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1518,Z2369,Z3095⟩,⟨⟨Z894,Z4038,Z894,Z894⟩,Z1701,Z2476,Z3297⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3656,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1130 7),Z4125,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u71 Z2003 71),(R u120 Z2684 120)⟩,⟨⟨Z504,Z3911,Z504,Z504⟩,Z1391,Z2265,Z2850⟩,⟨⟨(R u71 Z732 71),(R Z3986 u91 91),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1553,Z2390,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R Z945 u91 91),Z4055,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1749,(R u121 Z2529 121),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z993,(R Z4077 u32 32),Z993,Z993⟩,(R Z1823 u44 44),(R Z2589 u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3762,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1200,Z4148,Z1200,Z1200⟩,(R u121 Z2109 121),(R Z2752 u125 125)⟩,⟨⟨Z574,Z3940,Z574,Z574⟩,Z1457,(R Z2323 u125 125),(R u120 Z2909 120)⟩,⟨⟨(R u65 Z824 65),Z4006,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1620,Z2429,Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3483,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1043,(R Z4094 u32 32),Z1043,Z1043⟩,(R u6 Z1920 6),Z2630⟩,⟨⟨Z431,Z3830,Z431,Z431⟩,Z1296,(R Z2167 u122 122),(R u120 Z2791 120)⟩,⟨⟨(R Z628 u69 69),(R Z3956 u100 100),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1500,Z2356,(R Z3050 u91 91)⟩,⟨⟨Z863,Z4025,Z863,Z863⟩,(R u1 Z1644 1),Z2463,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3574,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1095 70),(R Z4112 u100 100),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1958,Z2656⟩,⟨⟨Z469,Z3881,Z469,Z469⟩,(R (R Z1346 u25 25) u59 59),Z2219,(R u120 Z2836 120)⟩,⟨⟨(R u7 Z694 7),Z3974,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1523,Z2376,(R Z3099 u122 122)⟩,⟨⟨Z898,Z4042,Z898,Z898⟩,Z1716,Z2482,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3696,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1146 71),Z4130,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z2016,(R Z2697 u100 100)⟩,⟨⟨(R Z524 u91 91),Z3918,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1414,Z2272,(R u120 Z2888 120)⟩,⟨⟨Z752,(R Z3990 u32 32),Z752,Z752⟩,Z1564,Z2409,(R u61 Z3166 61)⟩,⟨⟨Z951,Z4060,Z951,Z951⟩,Z1760,Z2541,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1000,Z4081,Z1000,Z1000⟩,Z1880,Z2594⟩,⟨⟨(R u65 Z399 65),Z3780,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1210,Z4153,Z1210,Z1210⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2770⟩,⟨⟨Z579,Z3944,Z579,Z579⟩,Z1465,(R Z2328 u125 125),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z832 65),Z4012,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1625,Z2433,Z3244⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3510,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1053 u69 69),(R Z4099 u32 32),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u6 Z1925 6),Z2640⟩,⟨⟨Z440,Z3860,Z440,Z440⟩,Z1301,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2796⟩,⟨⟨(R u70 Z661 70),Z3960,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1509,Z2360,(R (R (R Z3075 u44 44) u58 58) u59 59)⟩,⟨⟨Z876,Z4030,Z876,Z876⟩,(R u65 Z1679 65),Z2467,Z3270⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3598,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1102 70),Z4116,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u71 Z1988 71),Z2663⟩,⟨⟨Z474,Z3898,Z474,Z474⟩,Z1377,Z2250,(R u120 Z2840 120)⟩,⟨⟨(R u71 Z717 71),Z3978,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1529,Z2380,(R Z3104 u122 122)⟩,⟨⟨Z905,Z4047,Z905,Z905⟩,Z1736,Z2486,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3713,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1153 71),Z4134,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u120 Z2040 120),Z2730⟩,⟨⟨Z528,Z3924,Z528,Z528⟩,Z1418,Z2276,(R u120 Z2892 120)⟩,⟨⟨Z771,Z3994,Z771,Z771⟩,Z1576,Z2413,Z3198⟩,⟨⟨Z973,(R (R Z4064 u32 32) u91 91),Z973,Z973⟩,Z1786,(R (R Z2565 u49 49) u58 58),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3433,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1004,Z4085,Z1004,Z1004⟩,Z1886,(R Z2617 u49 49)⟩,⟨⟨(R u65 Z408 65),Z3786,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u121 Z1260 121),Z4159,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z2145,(R u120 Z2781 120)⟩,⟨⟨Z612,Z3948,Z612,Z612⟩,(R Z1476 u125 125),Z2335,(R u121 Z2944 121)⟩,⟨⟨Z840,Z4016,Z840,Z840⟩,Z1630,Z2438,Z3254⟩⟩,⟨⟨⟨Z161,Z3517,Z161,Z161⟩,⟨(R u6 Z1071 6),(R Z4103 u100 100),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u70 Z1941 70),Z2644⟩,⟨⟨Z453,Z3864,Z453,Z453⟩,Z1312,(R (R Z2196 u41 41) u59 59),Z2817⟩,⟨⟨(R u70 Z670 70),Z3964,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1513,Z2365,Z3084⟩,⟨⟨Z884,Z4034,Z884,Z884⟩,(R u65 Z1685 65),Z2472,Z3293⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3620,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1118 7),Z4121,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u71 Z1997 71),Z2677⟩,⟨⟨Z484,Z3904,Z484,Z484⟩,Z1384,Z2256,Z2845⟩,⟨⟨(R u71 Z726 71),Z3982,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1533,Z2385,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z925,(R Z4051 u100 100),Z925,Z925⟩,Z1744,(R u121 Z2522 121),Z3309⟩⟩,⟨⟨⟨Z315,Z3719,Z315,Z315⟩,⟨Z1163,Z4139,Z1163,Z1163⟩,(R u121 Z2093 121),Z2738⟩,⟨⟨(R Z553 u44 44),Z3928,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1422 u91 91),Z2306,(R u120 Z2898 120)⟩,⟨⟨Z778,Z3998,Z778,Z778⟩,Z1584,Z2418,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z977,(R Z4068 u91 91),Z977,Z977⟩,(R Z1796 u100 100),Z2570,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3376,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z988,(R Z4074 u91 91),Z988,Z988⟩,(R Z1820 u44 44),Z2583⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3756,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1194,Z4145,Z1194,Z1194⟩,(R u121 Z2104 121),(R Z2748 u125 125)⟩,⟨⟨Z566,Z3936,Z566,Z566⟩,Z1428,Z2315,(R u120 Z2906 120)⟩,⟨⟨Z789,Z4003,Z789,Z789⟩,Z1616,Z2424,Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3470,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1037,(R Z4091 u32 32),Z1037,Z1037⟩,(R Z1900 u69 69),Z2624⟩,⟨⟨Z421,Z3817,Z421,Z421⟩,⟨(R (R Z1292 u25 25) u58 58),Z4167,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R Z2164 u122 122),Z2787⟩,⟨⟨Z622,(R Z3953 u32 32),Z622,Z622⟩,Z1481,Z2342,(R u121 Z3036 121)⟩,⟨⟨Z854,Z4021,Z854,Z854⟩,Z1638,(R Z2460 u44 44),(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3569,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1089 70),(R Z4108 u100 100),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u70 Z1950 70),Z2650⟩,⟨⟨Z463,Z3875,Z463,Z463⟩,(R Z1321 u122 122),Z2215,(R u120 Z2833 120)⟩,⟨⟨(R u70 Z679 70),Z3969,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1519,Z2371,Z3096⟩,⟨⟨Z895,Z4039,Z895,Z895⟩,Z1705,Z2477,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3658,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1139 71),Z4126,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u71 Z2004 71),(R u120 Z2686 120)⟩,⟨⟨Z507,Z3912,Z507,Z507⟩,Z1395,Z2268,Z2858⟩,⟨⟨Z735,Z3987,Z735,Z735⟩,(R Z1558 u32 32),Z2392,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R Z948 u91 91),Z4056,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1751,(R u121 Z2531 121),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3384,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z997,(R Z4078 u100 100),Z997,Z997⟩,(R Z1824 u44 44),(R Z2591 u122 122)⟩,⟨⟨Z368,Z3763,Z368,Z368⟩,⟨(R u120 Z1202 120),Z4150,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z2117,Z2753⟩,⟨⟨Z575,Z3941,Z575,Z575⟩,Z1459,(R Z2325 u125 125),(R u120 Z2910 120)⟩,⟨⟨(R u65 Z826 65),Z4009,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1621,Z2430,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3486,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1045,(R Z4095 u32 32),Z1045,Z1045⟩,(R u6 Z1921 6),Z2632⟩,⟨⟨Z433,Z3854,Z433,Z433⟩,Z1297,(R Z2168 u122 122),(R u120 Z2792 120)⟩,⟨⟨Z633,Z3957,Z633,Z633⟩,(R Z1502 u32 32),Z2357,Z3052⟩,⟨⟨Z872,Z4026,Z872,Z872⟩,(R u65 Z1670 65),Z2464,Z3264⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3577,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1097 70),Z4113,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u7 Z1967 7),Z2657⟩,⟨⟨Z471,Z3883,Z471,Z471⟩,(R Z1347 u59 59),Z2220,(R u120 Z2837 120)⟩,⟨⟨(R u7 Z695 7),Z3975,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1525,Z2377,(R Z3100 u122 122)⟩,⟨⟨Z900,Z4043,Z900,Z900⟩,Z1724,Z2483,Z3302⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3707,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1148 71),Z4131,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z2022,Z2700⟩,⟨⟨(R Z525 u91 91),Z3920,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1415,(R Z2273 u100 100),(R u120 Z2889 120)⟩,⟨⟨(R Z760 u32 32),(R Z3991 u100 100),(R Z760 u32 32),(R Z760 u32 32)⟩,Z1569,Z2410,Z3172⟩,⟨⟨Z954,Z4061,Z954,Z954⟩,Z1763,Z2560,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3412,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1001,Z4082,Z1001,Z1001⟩,Z1881,Z2613⟩,⟨⟨(R u65 Z402 65),Z3782,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u121 Z1249 121),Z4155,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2771⟩,⟨⟨Z580,Z3945,Z580,Z580⟩,Z1466,Z2329,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z834 65),Z4013,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1626,Z2434,Z3245⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3512,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1054 u69 69),(R Z4100 u32 32),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u70 Z1935 70),Z2641⟩,⟨⟨Z443,Z3861,Z443,Z443⟩,Z1303,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2797⟩,⟨⟨(R u70 Z664 70),Z3961,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1510,Z2361,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z878,Z4031,Z878,Z878⟩,(R u65 Z1681 65),Z2468,Z3276⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3602,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1103 70),Z4117,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u71 Z1991 71),Z2667⟩,⟨⟨Z477,Z3900,Z477,Z477⟩,Z1378,Z2252,(R u120 Z2841 120)⟩,⟨⟨(R u71 Z720 71),Z3979,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1530,Z2381,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z907,(R Z4048 u91 91),Z907,Z907⟩,(R Z1741 u100 100),Z2487,Z3306⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3715,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1155 71),Z4135,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u120 Z2045 120),Z2732⟩,⟨⟨(R Z550 u44 44),Z3925,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1419,(R Z2298 u41 41),(R u120 Z2895 120)⟩,⟨⟨Z772,Z3995,Z772,Z772⟩,(R Z1581 u91 91),Z2414,Z3200⟩,⟨⟨Z974,(R (R Z4065 u91 91) u100 100),Z974,Z974⟩,Z1789,(R (R Z2566 u49 49) u58 58),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3434,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1028 u5 5),Z4087,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1889,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u65 Z409 65),Z3789,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u121 Z1261 121),Z4160,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z2154,(R u120 Z2782 120)⟩,⟨⟨Z613,(R Z3949 u91 91),Z613,Z613⟩,(R Z1477 u125 125),Z2336,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z845,(R Z4017 u91 91),Z845,Z845⟩,Z1634,Z2444,Z3255⟩⟩,⟨⟨⟨Z162,Z3550,Z162,Z162⟩,⟨(R u6 Z1074 6),(R Z4104 u100 100),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u70 Z1944 70),Z2645⟩,⟨⟨Z454,Z3866,Z454,Z454⟩,(R Z1317 u122 122),Z2201,Z2818⟩,⟨⟨(R u70 Z673 70),Z3965,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1514,Z2366,Z3086⟩,⟨⟨Z886,(R Z4035 u32 32),Z886,Z886⟩,Z1687,Z2473,Z3294⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3641,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1120 7),Z4122,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u71 Z1999 71),(R u120 Z2678 120)⟩,⟨⟨Z490,Z3906,Z490,Z490⟩,Z1385,Z2259,Z2846⟩,⟨⟨(R u71 Z727 71),Z3983,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1534,Z2387,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z928,Z4052,Z928,Z928⟩,(R Z1745 u100 100),(R u121 Z2523 121),(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3721,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z1187 u32 32) u56 56),Z4140,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u121 Z2096 121),Z2739⟩,⟨⟨Z556,Z3929,Z556,Z556⟩,(R Z1423 u91 91),Z2307,(R u120 Z2901 120)⟩,⟨⟨Z781,Z3999,Z781,Z781⟩,(R Z1585 u91 91),Z2419,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z981,(R Z4069 u91 91),Z981,Z981⟩,(R Z1797 u100 100),Z2571,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z990,(R Z4075 u91 91),Z990,Z990⟩,(R Z1821 u44 44),Z2586⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3758,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u120 Z1196 120),Z4146,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u121 Z2106 121),(R Z2750 u125 125)⟩,⟨⟨Z568,Z3937,Z568,Z568⟩,Z1455,Z2317,(R u120 Z2907 120)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4004,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1617,Z2425,Z3219⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3472,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1039,(R Z4092 u32 32),Z1039,Z1039⟩,(R Z1901 u69 69),Z2625⟩,⟨⟨Z424,Z3823,Z424,Z424⟩,(R (R Z1293 u25 25) u58 58),Z2165,Z2788⟩,⟨⟨Z625,(R Z3954 u32 32),Z625,Z625⟩,Z1488,Z2346,(R u121 Z3037 121)⟩,⟨⟨Z858,Z4023,Z858,Z858⟩,Z1639,(R Z2461 u44 44),(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3570,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1091 70),(R Z4110 u100 100),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u70 Z1951 70),Z2651⟩,⟨⟨Z466,Z3876,Z466,Z466⟩,(R (R Z1344 u25 25) u59 59),Z2217,(R u120 Z2834 120)⟩,⟨⟨Z682,Z3970,Z682,Z682⟩,Z1520,Z2372,Z3097⟩,⟨⟨Z896,Z4040,Z896,Z896⟩,Z1707,Z2479,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3660,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1142 71),Z4127,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z2005,Z2688⟩,⟨⟨Z513,(R Z3914 u32 32),Z513,Z513⟩,Z1412,(R Z2270 u100 100),(R u120 Z2886 120)⟩,⟨⟨Z739,Z3988,Z739,Z739⟩,Z1562,Z2394,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R Z949 u91 91),Z4057,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1752,(R u121 Z2532 121),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3386,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z998,Z4079,Z998,Z998⟩,(R Z1825 u44 44),(R Z2592 u122 122)⟩,⟨⟨(R u1 Z370 1),Z3775,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u120 Z1204 120),Z4151,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z2135,Z2758⟩,⟨⟨Z577,Z3942,Z577,Z577⟩,Z1460,(R Z2326 u125 125),(R u120 Z2911 120)⟩,⟨⟨(R u65 Z828 65),Z4010,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1622,Z2431,Z3242⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3508,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1048,(R Z4096 u32 32),Z1048,Z1048⟩,(R u6 Z1923 6),Z2633⟩,⟨⟨Z434,Z3858,Z434,Z434⟩,Z1298,(R Z2169 u122 122),(R u120 Z2793 120)⟩,⟨⟨(R u6 Z650 6),Z3958,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1505 u32 32),Z2358,(R (R (R Z3073 u44 44) u58 58) u59 59)⟩,⟨⟨Z873,Z4027,Z873,Z873⟩,(R u65 Z1673 65),Z2465,Z3265⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3578,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1099 70),Z4114,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u7 Z1977 7),Z2661⟩,⟨⟨Z472,Z3896,Z472,Z472⟩,(R (R Z1348 u25 25) u59 59),Z2221,(R u120 Z2838 120)⟩,⟨⟨(R u7 Z703 7),Z3976,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1526,Z2378,(R Z3101 u122 122)⟩,⟨⟨Z902,Z4045,Z902,Z902⟩,Z1725,Z2484,Z3303⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3708,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1150 71),Z4132,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z2034 u56 56),Z2727⟩,⟨⟨(R Z526 u91 91),Z3921,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1416,(R Z2274 u100 100),(R u120 Z2890 120)⟩,⟨⟨Z768,(R Z3992 u100 100),Z768,Z768⟩,Z1570,Z2411,Z3178⟩,⟨⟨Z960,Z4062,Z960,Z960⟩,Z1783,(R (R Z2562 u49 49) u58 58),Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3413,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1002,Z4083,Z1002,Z1002⟩,Z1883,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u65 Z403 65),Z3783,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u121 Z1251 121),Z4156,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R (R Z2143 u44 44) u58 58),(R Z2777 u56 56)⟩,⟨⟨Z609,Z3946,Z609,Z609⟩,Z1468,Z2330,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z835 65),Z4014,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1627,Z2435,Z3246⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3514,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1055 u69 69),(R Z4101 u32 32),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u70 Z1938 70),Z2642⟩,⟨⟨Z450,Z3862,Z450,Z450⟩,Z1306,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2804⟩,⟨⟨(R u70 Z667 70),Z3962,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1511,Z2362,(R (R Z3078 u44 44) u58 58)⟩,⟨⟨Z880,Z4032,Z880,Z880⟩,(R u65 Z1682 65),Z2469,Z3291⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3610,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1105,Z4118,Z1105,Z1105⟩,(R u71 Z1993 71),(R u120 Z2674 120)⟩,⟨⟨Z480,Z3901,Z480,Z480⟩,Z1379,Z2253,Z2843⟩,⟨⟨(R u71 Z721 71),Z3980,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1531,Z2382,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z913,Z4049,Z913,Z913⟩,(R Z1742 u100 100),(R u121 Z2516 121),(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3716,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1156 71),Z4137,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u120 Z2051 120),Z2733⟩,⟨⟨(R Z551 u44 44),Z3926,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1420,Z2303,(R u120 Z2896 120)⟩,⟨⟨Z775,Z3996,Z775,Z775⟩,(R Z1582 u91 91),Z2415,Z3204⟩,⟨⟨Z975,(R Z4066 u91 91),Z975,Z975⟩,(R Z1794 u100 100),(R Z2567 u58 58),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3436,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1032,Z4088,Z1032,Z1032⟩,Z1890,(R Z2619 u59 59)⟩,⟨⟨(R u65 Z411 65),Z3791,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1263 u91 91),Z4161,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z2156,(R u120 Z2783 120)⟩,⟨⟨Z616,(R Z3950 u91 91),Z616,Z616⟩,(R Z1478 u125 125),Z2339,(R u121 Z3026 121)⟩,⟨⟨Z847,Z4018,Z847,Z847⟩,Z1635,Z2450,Z3256⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3563,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u6 Z1076 6),(R Z4105 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u70 Z1946 70),Z2646⟩,⟨⟨Z457,Z3868,Z457,Z457⟩,(R Z1318 u122 122),Z2202,Z2819⟩,⟨⟨(R u70 Z674 70),Z3966,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1516,Z2367,Z3087⟩,⟨⟨Z889,(R Z4036 u100 100),Z889,Z889⟩,Z1693,Z2474,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3652,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1127 7),Z4123,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u71 Z2000 71),(R u120 Z2680 120)⟩,⟨⟨Z493,Z3908,Z493,Z493⟩,Z1389,Z2261,Z2847⟩,⟨⟨(R u71 Z729 71),Z3984,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1547,Z2388,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z931,Z4053,Z931,Z931⟩,Z1746,(R u121 Z2525 121),Z3313⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3722,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1190,Z4141,Z1190,Z1190⟩,(R u121 Z2098 121),Z2742⟩,⟨⟨Z559,Z3930,Z559,Z559⟩,(R Z1424 u91 91),Z2309,(R u120 Z2902 120)⟩,⟨⟨Z784,Z4000,Z784,Z784⟩,(R Z1586 u91 91),Z2420,(R Z3208 u125 125)⟩,⟨⟨Z982,(R Z4070 u91 91),Z982,Z982⟩,Z1798,Z2573,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z992,(R Z4076 u91 91),Z992,Z992⟩,Z1822,(R Z2588 u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3760,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u120 Z1198 120),Z4147,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u121 Z2107 121),(R Z2751 u125 125)⟩,⟨⟨Z569,Z3938,Z569,Z569⟩,Z1456,Z2320,(R u120 Z2908 120)⟩,⟨⟨(R u65 Z821 65),Z4005,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1618,Z2427,(R u61 Z3225 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3479,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1041,(R Z4093 u32 32),Z1041,Z1041⟩,(R u6 Z1918 6),Z2629⟩,⟨⟨Z425,Z3824,Z425,Z425⟩,(R Z1295 u58 58),(R Z2166 u122 122),(R u120 Z2790 120)⟩,⟨⟨(R Z627 u69 69),(R Z3955 u100 100),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1499,Z2348,(R u121 Z3039 121)⟩,⟨⟨Z860,Z4024,Z860,Z860⟩,Z1640,Z2462,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3572,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1093 70),(R Z4111 u100 100),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1952,Z2655⟩,⟨⟨Z468,Z3880,Z468,Z468⟩,(R (R Z1345 u25 25) u59 59),Z2218,(R u120 Z2835 120)⟩,⟨⟨Z686,Z3973,Z686,Z686⟩,Z1522,Z2374,Z3098⟩,⟨⟨Z897,Z4041,Z897,Z897⟩,Z1710,Z2480,Z3300⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3690,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1144 71),Z4129,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z2011,(R u120 Z2691 120)⟩,⟨⟨(R Z521 u91 91),(R Z3916 u100 100),(R Z521 u91 91),(R Z521 u91 91)⟩,Z1413,(R Z2271 u100 100),(R u120 Z2887 120)⟩,⟨⟨Z746,(R Z3989 u32 32),Z746,Z746⟩,Z1563,Z2401,Z3158⟩,⟨⟨(R Z950 u91 91),Z4058,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1754,Z2537,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3388,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,Z4080,Z999,Z999⟩,Z1852,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z396 65),Z3776,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u120 Z1207 120),Z4152,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2759⟩,⟨⟨Z578,Z3943,Z578,Z578⟩,Z1462,(R Z2327 u125 125),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z830 65),Z4011,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1624,Z2432,Z3243⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3509,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1051 u69 69),(R Z4097 u32 32),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u6 Z1924 6),Z2639⟩,⟨⟨Z437,Z3859,Z437,Z437⟩,Z1300,Z2170,(R u120 Z2794 120)⟩,⟨⟨(R u6 Z651 6),Z3959,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1508,Z2359,(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z875,Z4029,Z875,Z875⟩,(R u65 Z1676 65),Z2466,Z3267⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3579,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1100 70),Z4115,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u7 Z1978 7),Z2662⟩,⟨⟨Z473,Z3897,Z473,Z473⟩,Z1375,Z2222,(R u120 Z2839 120)⟩,⟨⟨(R u71 Z714 71),Z3977,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1528,Z2379,(R Z3102 u122 122)⟩,⟨⟨Z903,Z4046,Z903,Z903⟩,Z1727,Z2485,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3712,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1152 71),Z4133,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z2035 u56 56),Z2729⟩,⟨⟨Z527,Z3922,Z527,Z527⟩,Z1417,(R Z2275 u100 100),(R u120 Z2891 120)⟩,⟨⟨Z769,Z3993,Z769,Z769⟩,Z1575,Z2412,(R Z3184 u58 58)⟩,⟨⟨Z972,(R Z4063 u91 91),Z972,Z972⟩,Z1784,(R (R Z2563 u49 49) u58 58),Z3331⟩⟩⟩,⟨⟨⟨⟨Z35,Z3432,Z35,Z35⟩,⟨Z1003,Z4084,Z1003,Z1003⟩,Z1884,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u65 Z405 65),Z3784,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u121 Z1252 121),Z4157,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z2144,(R u120 Z2780 120)⟩,⟨⟨Z610,Z3947,Z610,Z610⟩,Z1471,Z2332,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z837 65),Z4015,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1628,Z2437,Z3247⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3515,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1056 u69 69),(R Z4102 u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u70 Z1940 70),Z2643⟩,⟨⟨Z451,Z3863,Z451,Z451⟩,Z1307,(R (R Z2195 u44 44) u59 59),Z2806⟩,⟨⟨(R u70 Z668 70),Z3963,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1512,Z2363,Z3083⟩,⟨⟨Z882,(R Z4033 u91 91),Z882,Z882⟩,(R u65 Z1684 65),Z2470,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3613,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1110,Z4120,Z1110,Z1110⟩,(R u71 Z1994 71),Z2675⟩,⟨⟨Z481,Z3902,Z481,Z481⟩,Z1383,Z2255,Z2844⟩,⟨⟨(R u71 Z723 71),Z3981,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1532,Z2383,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z916,(R Z4050 u32 32),Z916,Z916⟩,(R Z1743 u100 100),(R u121 Z2519 121),(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3718,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1158,Z4138,Z1158,Z1158⟩,(R Z2059 u100 100),Z2736⟩,⟨⟨(R Z552 u44 44),Z3927,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1421,Z2304,(R u120 Z2897 120)⟩,⟨⟨Z777,Z3997,Z777,Z777⟩,(R Z1583 u91 91),Z2416,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z976,(R Z4067 u91 91),Z976,Z976⟩,(R Z1795 u100 100),Z2568,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3437,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1034,Z4089,Z1034,Z1034⟩,Z1892,Z2621⟩,⟨⟨(R u65 Z412 65),Z3792,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1269,Z4165,Z1269,Z1269⟩,Z2158,Z2784⟩,⟨⟨Z618,Z3951,Z618,Z618⟩,(R Z1479 u125 125),Z2340,(R u121 Z3027 121)⟩,⟨⟨Z849,(R Z4019 u32 32),Z849,Z849⟩,Z1636,(R Z2456 u44 44),Z3257⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3564,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u6 Z1077 6),(R Z4106 u100 100),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u70 Z1947 70),Z2647⟩,⟨⟨Z459,Z3873,Z459,Z459⟩,(R Z1319 u122 122),Z2203,Z2824⟩,⟨⟨(R u70 Z676 70),Z3967,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1517,Z2368,Z3088⟩,⟨⟨Z892,Z4037,Z892,Z892⟩,Z1696,Z2475,Z3296⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3653,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1129 7),Z4124,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u71 Z2002 71),Z2682⟩,⟨⟨Z501,(R Z3910 u91 91),Z501,Z501⟩,Z1390,Z2262,Z2849⟩,⟨⟨(R u71 Z730 71),(R Z3985 u91 91),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1552,Z2389,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z937,Z4054,Z937,Z937⟩,Z1748,(R u121 Z2528 121),Z3317⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3724,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1191,Z4142,Z1191,Z1191⟩,(R u121 Z2100 121),Z2745⟩,⟨⟨Z563,Z3934,Z563,Z563⟩,(R Z1425 u91 91),Z2311,(R u120 Z2903 120)⟩,⟨⟨Z786,Z4001,Z786,Z786⟩,Z1614,Z2421,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z986,(R Z4071 u91 91),Z986,Z986⟩,Z1803,Z2579,Z3373⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
