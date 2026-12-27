import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2445303 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15033171985) (lf 286725) (lf 286725)) (lf 129205167038635) (lf 14027448523) (lf 1153054011731837104)) (node (node (lf 1433759) (lf 138550948364346) (lf 1433759) (lf 1433759)) (lf 11363446580124630417428) (lf 122060556427466) (lf 3195157)) (node (node (lf 7969714099905612644488) (lf 16107110512) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139101174472891) (lf 1585320401457250336) (lf 3424597)) (node (lf 53330676293661) (lf 55531042054213) (lf 61030076801099) (lf 1089553))) (node (node (node (lf 1089541) (lf 10201137176) (lf 1089541) (lf 1089541)) (lf 12684992683) (lf 1008921229322190992) (lf 141304224522429)) (node (node (lf 3422724115) (lf 15301640264) (lf 3422724115) (lf 3422724115)) (lf 66524279119897) (lf 53332555767837) (lf 3211553)) (node (lf 120409073901723) (lf 9298010295745849426076) (lf 7181475939) (lf 3342687)) (node (lf 2885984291) (lf 4899528773) (lf 68726792478765) (lf 15033171973))) (node (node (node (lf 1630343) (lf 11274993704) (lf 1630343) (lf 1630343)) (lf 11879702699) (lf 1531270608053633044) (lf 141304157569248)) (node (node (lf 46732801155093) (lf 15033172054) (lf 46732801155093) (lf 46732801155093)) (lf 34638710399019) (lf 139103322218709) (lf 3309873)) (node (lf 12684861595) (lf 12819325087) (lf 15839568036) (lf 3195245)) (node (lf 99517145063587) (lf 981897982156300482) (lf 139104396091621) (lf 12080021511))) (node (node (node (lf 1679533) (lf 125356405981236) (lf 1679533) (lf 1679533)) (lf 132504104607917) (lf 15034163412) (lf 3383707)) (node (node (lf 10256524826167014998022) (lf 128657893703776) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 35738222026781) (lf 6376087631) (lf 3350935)) (node (lf 6375858207) (lf 9445602264933595480224) (lf 7584129065) (lf 3424633)) (node (lf 3288670247) (lf 14027432133) (lf 7449960495) (lf 10201735192)))) (node (node (node (node (lf 286739) (lf 835601) (lf 286739) (lf 286739)) (lf 837765199746654370) (lf 16040714443) (lf 1153054011597390000)) (node (node (lf 1187857) (lf 119859653066816) (lf 1187857) (lf 1187857)) (lf 103366442524836) (lf 1810525) (lf 3211543)) (node (lf 1269787) (lf 139100906021037) (lf 141302345490649) (lf 3408215)) (node (lf 87046201075363972919820304) (lf 125908377182403) (lf 13355938164155175485482) (lf 12080021509))) (node (node (node (lf 565253) (lf 123155503644696) (lf 565253) (lf 565253)) (lf 15906349229) (lf 5704933395) (lf 139104060407996)) (node (node (lf 5570224147) (lf 983112) (lf 5570224147) (lf 5570224147)) (lf 66524279021593) (lf 68725718556701) (lf 3227941)) (node (lf 981886983952629915) (lf 4362592315) (lf 6913024067) (lf 3490145)) (node (lf 6644097059) (lf 58829979623499) (lf 68726792429613) (lf 835589))) (node (node (node (lf 756683911430455428) (lf 11275124776) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040583343) (lf 121510330671253) (lf 3187075)) (node (node (lf 117108257235091) (lf 16107044950) (lf 117108257235091) (lf 117108257235091)) (lf 11584834534455803985946) (lf 139103053717709) (lf 3506485)) (node (lf 14832378013) (lf 35738356228129) (lf 7449927751) (lf 3309935)) (node (lf 99517413531813) (lf 5167996997) (lf 139104396091565) (lf 14227767303))) (node (node (node (lf 647185) (lf 12080578612) (lf 647185) (lf 647185)) (lf 3557187619) (lf 52233044189259) (lf 3195149)) (node (node (lf 10671562903) (lf 15301656676) (lf 10671562903) (lf 10671562903)) (lf 68723570860085) (lf 105784551419033653416149022) (lf 3547567)) (node (lf 10671579287) (lf 5033730115) (lf 8121098313) (lf 3539321)) (node (lf 792726454291169416) (lf 15906611405) (lf 132507192090831) (lf 12080783412)))) (node (node (node (node (lf 1335429) (lf 983057) (lf 1335429) (lf 1335429)) (lf 3288703019) (lf 53331750412361) (lf 203416228479026)) (node (node (lf 663569) (lf 128655746220096) (lf 663569) (lf 663569)) (lf 1515671) (lf 53332555816989) (lf 3424537)) (node (lf 10404224882845128286226) (lf 139101174472885) (lf 141302345441489) (lf 3391835)) (node (lf 106113677893785) (lf 43435608825923) (lf 129758144315562) (lf 589829))) (node (node (node (lf 1613957) (lf 131951596797976) (lf 1613957) (lf 1613957)) (lf 4228259887) (lf 6107586627) (lf 901182)) (node (node (lf 10403111059) (lf 123159530176596) (lf 10403111059) (lf 10403111059)) (lf 12416622745) (lf 139103322218715) (lf 3309863)) (node (lf 6241361947) (lf 4228341791) (lf 106993846205060452603936802) (lf 3391845)) (node (lf 11476983971) (lf 12175328513094859710530) (lf 139104396091627) (lf 16107217008))) (node (node (node (lf 368645) (lf 138549740404776) (lf 368645) (lf 368645)) (lf 91880723694654925561987088) (lf 120960574849172) (lf 3260675)) (node (node (lf 117108525703317) (lf 125358956118106) (lf 117108525703317) (lf 117108525703317)) (lf 104466222637226) (lf 53332690034775) (lf 3277113)) (node (lf 1302559) (lf 11806208975238779568160) (lf 8121016421) (lf 3359091)) (node (lf 6641602578041397330052) (lf 7315529805) (lf 1957999) (lf 15301640199))) (node (node (node (lf 385055) (lf 116560715481146) (lf 385055) (lf 385055)) (lf 1482805) (lf 52232909905947) (lf 3326221)) (node (node (lf 18143619768341) (lf 138553766936676) (lf 18143619768341) (lf 18143619768341)) (lf 68723839311925) (lf 123160269373598) (lf 3424585)) (node (lf 14966579351) (lf 6644392003) (lf 13282196226605658701896) (lf 3391869)) (node (lf 1400875) (lf 5436465223) (lf 7584211025) (lf 589841)))) (node (node (node (node (lf 1597575) (lf 92369177608216) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 62128917192777) (lf 208915598770236)) (node (node (lf 1712273) (lf 14227767368) (lf 1712273) (lf 1712273)) (lf 35737953542169) (lf 68725718605901) (lf 3244315)) (node (lf 120407194837147) (lf 139100905971869) (lf 9445746397716005126304) (lf 3178845)) (node (lf 8265006124671624773776) (lf 56630687883331) (lf 68726792478821) (lf 704517))) (node (node (node (lf 581639) (lf 102265856147496) (lf 581639) (lf 581639)) (lf 7449468971) (lf 51132995624981) (lf 141304224686305)) (node (node (lf 46730922074131) (lf 131955623329876) (lf 46730922074131) (lf 46730922074131)) (lf 106115288703145) (lf 121510733455517) (lf 3244331)) (node (lf 4093878293) (lf 106115691405471) (lf 59930162520101) (lf 3309929)) (node (lf 29140078370853) (lf 129207314784459) (lf 130307900350669) (lf 16912523388))) (node (node (node (lf 9887797121271134814212) (lf 116560312827956) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 132503030849705) (lf 1540278906820018198) (lf 3449251)) (node (node (lf 7822122132367603810436) (lf 14630715482) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 104466155389082) (lf 6510338127) (lf 3506491)) (node (lf 2080595991) (lf 106115557105825) (lf 8121016393) (lf 3506547)) (node (lf 11342766243) (lf 14027432139) (lf 7584210991) (lf 983047))) (node (node (node (lf 1695889) (lf 12483084346) (lf 1695889) (lf 1695889)) (lf 33538930286613) (lf 12765561280206010400794) (lf 3260687)) (node (node (lf 10330428900450345582600) (lf 16912449638) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 68723570810909) (lf 53332690051105) (lf 3342673)) (node (lf 35736342749209) (lf 46734143692867) (lf 61030211084331) (lf 3506557)) (node (lf 10994520702001000833058) (lf 7449731147) (lf 132507191877809) (lf 704529))))) (node (node (node (node (node (lf 155655) (lf 15033573472) (lf 155655) (lf 155655)) (lf 129204361715875) (lf 14966989007) (lf 1085498367919390896)) (node (node (lf 1695903) (lf 12885491776) (lf 1695903) (lf 1695903)) (lf 11363464594523139899412) (lf 122060556427418) (lf 3227925)) (node (node (lf 7969822190145161576596) (lf 16912449656) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916399665325) (lf 1585320401323032608) (lf 3490133)) (node (lf 53330676293657) (lf 55531042086981) (lf 61030076801067) (lf 10201636888))) (node (node (node (lf 73733) (lf 116558433779736) (lf 73733) (lf 73733)) (lf 15906218155) (lf 5839167571) (lf 140754468831452)) (node (node (lf 5570207763) (lf 835656) (lf 5570207763) (lf 5570207763)) (lf 35737953443865) (lf 68725987057741) (lf 3277089)) (node (lf 120409073868947) (lf 9298023808193998979228) (lf 6778806339) (lf 3375457)) (node (lf 6644080675) (lf 5436416071) (lf 68727060930661) (lf 15033475168))) (node (node (node (lf 40134926082057) (lf 119858042454056) (lf 40134926082057) (lf 40134926082057)) (lf 12819226795) (lf 12544200348022960848916) (lf 141304157438144)) (node (node (lf 46732801187861) (lf 15301640278) (lf 46732801187861) (lf 46732801187861)) (lf 34638710399003) (lf 123709890928797) (lf 3375413)) (node (lf 14832345243) (lf 864796144299262110) (lf 15369535652) (lf 3309933)) (node (lf 125905424130211) (lf 1053955576194228418) (lf 132507057823949) (lf 12885426183))) (node (node (node (lf 918828892453732484) (lf 12080431156) (lf 918828892453732484) (lf 918828892453732484)) (lf 132504104607913) (lf 14564360344) (lf 3178761)) (node (node (lf 10256777031044682629126) (lf 131956428636256) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 68723839311931) (lf 6376087583) (lf 3408193)) (node (lf 86441664369572614550798358) (lf 9445602264933327044768) (lf 8121000009) (lf 3449251)) (node (lf 3288670245) (lf 15906513101) (lf 7449927759) (lf 11274616849)))) (node (node (node (node (lf 548883) (lf 1187942) (lf 548883) (lf 548883)) (lf 1053937981860438178) (lf 16040845519) (lf 811091)) (node (node (lf 139273) (lf 123158187999296) (lf 139273) (lf 139273)) (lf 103366442524820) (lf 53332555817045) (lf 3227927)) (node (lf 50031738724379) (lf 139100906021021) (lf 123710025113761) (lf 3424599)) (node (lf 106113677910169) (lf 125908377247941) (lf 130857723322570) (lf 12080685108))) (node (node (node (lf 1122437) (lf 125354526933016) (lf 1122437) (lf 1122437)) (lf 8707709976289488486564) (lf 6107619411) (lf 1153060608667254972)) (node (node (lf 5570256915) (lf 16912449608) (lf 5570256915) (lf 5570256915)) (lf 11511308769138242289688) (lf 105180088500219139439820828) (lf 3309861)) (node (lf 1286173) (lf 4362592303) (lf 6913024035) (lf 3514795)) (node (lf 6644129827) (lf 58829979639883) (lf 110016382146554406048989228) (lf 1089638))) (node (node (node (lf 237585) (lf 128654135607336) (lf 237585) (lf 237585)) (lf 1450033) (lf 120960776315076) (lf 3195139)) (node (node (lf 117108525670547) (lf 983126) (lf 117108525670547) (lf 117108525670547)) (lf 11584825526706189451290) (lf 139103053717661) (lf 3522869)) (node (lf 12684861589) (lf 35738356162593) (lf 61029808365639) (lf 3342703)) (node (lf 125905692598437) (lf 6241755211) (lf 139104127590605) (lf 704519))) (node (node (node (lf 253959) (lf 138550545711156) (lf 253959) (lf 253959)) (lf 3557187603) (lf 52233044189211) (lf 3244301)) (node (node (lf 10671546515) (lf 128658162139236) (lf 10671546515) (lf 10671546515)) (lf 68723570860077) (lf 123710025195727) (lf 3424579)) (node (lf 12819095707) (lf 6644342851) (lf 8121098281) (lf 3187075)) (node (lf 828755251310133384) (lf 8707854109071898132676) (lf 132507192090799) (lf 12483436602)))) (node (node (node (node (lf 1597573) (lf 1187960) (lf 1597573) (lf 1597573)) (lf 3020251173) (lf 62128917192783) (lf 25233924152)) (node (node (lf 1187977) (lf 131954281152576) (lf 1187977) (lf 1187977)) (lf 104465954029718) (lf 51133398294605) (lf 3490073)) (node (lf 10404368998033204142098) (lf 139101174472877) (lf 141302345441441) (lf 3440987)) (node (lf 123708011454621) (lf 47833655337027) (lf 130857655943338) (lf 1089608))) (node (node (node (lf 73735) (lf 10201530392) (lf 73735) (lf 73735)) (lf 7449485359) (lf 6107586579) (lf 770110)) (node (node (lf 84672462880915) (lf 125358553464916) (lf 84672462880915) (lf 84672462880915)) (lf 12953526441) (lf 123709890977949) (lf 3457321)) (node (lf 2214830101) (lf 11732417495893935505438) (lf 1876069) (lf 3408231)) (node (lf 1351717) (lf 120410416455883) (lf 132507057873101) (lf 983045))) (node (node (node (lf 368669) (lf 102266661453876) (lf 368669) (lf 368669)) (lf 91882494582086001678942224) (lf 990910679573102740) (lf 3293443)) (node (node (lf 117110136316053) (lf 14630568026) (lf 117110136316053) (lf 117110136316053)) (lf 104466222637210) (lf 6510338139) (lf 3359035)) (node (lf 2214846487) (lf 11806208974138999439392) (lf 6913040457) (lf 3391859)) (node (lf 8412490009117514285188) (lf 6241755205) (lf 7584211051) (lf 835591))) (node (node (node (lf 647215) (lf 12482953274) (lf 647215) (lf 647215)) (lf 33538930286643) (lf 12765570287955625001034) (lf 3162383)) (node (node (lf 10330428900450345598996) (lf 15704342630) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 68723839311917) (lf 123160269275294) (lf 3195211)) (node (lf 14966841503) (lf 97322144410151951708749891) (lf 1925227) (lf 3416479)) (node (lf 32438613270563) (lf 6376005711) (lf 13577312605488510795824) (lf 1187912)))) (node (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 101553901283135817486237712) (lf 208915598639164)) (node (node (lf 1204243) (lf 704584) (lf 1204243) (lf 1204243)) (lf 66524816023605) (lf 68725718605853) (lf 3277083)) (node (lf 102814874558611) (lf 7084401006900703232156) (lf 9445746397715736690848) (lf 3195229)) (node (lf 8265006124671490523280) (lf 56630687948871) (lf 59930565189709) (lf 1089622))) (node (node (node (lf 1122439) (lf 105564391079976) (lf 1122439) (lf 1122439)) (lf 4228243495) (lf 46734814781461) (lf 141304224686273)) (node (node (lf 46732801122323) (lf 14228062292) (lf 46732801122323) (lf 46732801122323)) (lf 106115288703129) (lf 139103053766861) (lf 3260715)) (node (lf 6241361941) (lf 12953575599) (lf 13134568224772871192612) (lf 3359083)) (node (lf 55528894308389) (lf 129206509461699) (lf 130307900350637) (lf 1187847))) (node (node (node (lf 1679505) (lf 12080300084) (lf 1679505) (lf 1679505)) (lf 132504104607919) (lf 1540282755446259734) (lf 3482023)) (node (node (lf 1237015) (lf 138553095848026) (lf 1237015) (lf 1237015)) (lf 1548349) (lf 6510338079) (lf 3522875)) (node (lf 4228112411) (lf 7121298999747529801888) (lf 8121016361) (lf 3252619)) (node (lf 11745435815) (lf 13758980293) (lf 7449960551) (lf 1106040))) (node (node (node (lf 1302663) (lf 128655343566906) (lf 1302663) (lf 1302663)) (lf 33538661720085) (lf 12765570287405265141786) (lf 3293455)) (node (node (lf 119307280490633) (lf 131957099724906) (lf 119307280490633) (lf 119307280490633)) (lf 106115557187765) (lf 1585320401457348688) (lf 3227987)) (node (lf 53328528793625) (lf 46734412128323) (lf 59930565173323) (lf 3539325)) (node (lf 10994736874783114616866) (lf 6375989319) (lf 141303419347121) (lf 1187926))))) (node (node (node (node (node (lf 286727) (lf 15301640209) (lf 286727) (lf 286727)) (lf 129205167055019) (lf 16040730831) (lf 9445818464107209818288)) (node (node (lf 1695919) (lf 116561118134336) (lf 1695919) (lf 1695919)) (lf 11363464596172608667668) (lf 120960977551514) (lf 3277077)) (node (lf 7969822190145161576584) (lf 103916399665309) (lf 123710025212121) (lf 3539285)) (node (lf 87045020344130017658339344) (lf 97926681079912863791333380) (lf 13355938164705535475786) (lf 11274616837))) (node (node (node (lf 172037) (lf 10201251864) (lf 172037) (lf 172037)) (lf 12685025453) (lf 6107603027) (lf 140754468831420)) (node (node (lf 1812127763) (lf 15704342600) (lf 1812127763) (lf 1812127763)) (lf 66524816023593) (lf 68725987057693) (lf 3178789)) (node (lf 837756402579759250) (lf 1564735) (lf 6778806307) (lf 3408225)) (node (lf 2886000675) (lf 12101424440460528091144) (lf 68727060930637) (lf 15301640197))) (node (node (node (lf 79791760533807327459983364) (lf 123156577386536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040452267) (lf 1531274456545656852) (lf 141303352131776)) (node (node (lf 83417800140907063963435012) (lf 835670) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11584834534455804051498) (lf 139103322218701) (lf 3391797)) (node (lf 10805813397) (lf 1581121) (lf 129757741613220) (lf 3342701)) (node (lf 125905692565667) (lf 1679437) (lf 132507057823917) (lf 589831))) (node (node (node (lf 253969) (lf 128654940913716) (lf 253969) (lf 253969)) (lf 8855301943827497320592) (lf 15034163352) (lf 3227913)) (node (node (lf 87421443301523) (lf 15033368672) (lf 87421443301523) (lf 87421443301523)) (lf 33539064504365) (lf 6376054863) (lf 3440961)) (node (lf 10805829787) (lf 9445602263833815416992) (lf 8120999977) (lf 3473785)) (node (lf 89462576903014139050622984) (lf 14832738501) (lf 7449927727) (lf 11275477032)))) (node (node (node (node (lf 9518817198302440767492) (lf 15704662122) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064422562) (lf 8781650092566125297862) (lf 811059)) (node (node (lf 270353) (lf 125357211287616) (lf 270353) (lf 270353)) (lf 101167217803412) (lf 53332555817037) (lf 3277079)) (node (lf 50031738740763) (lf 106115557138605) (lf 123709890961569) (lf 3490135)) (node (lf 123705863954585) (lf 954875284410613892) (lf 130857723322538) (lf 12885426181))) (node (node (node (lf 1220741) (lf 10201382936) (lf 1220741) (lf 1220741)) (lf 1433647) (lf 5839151171) (lf 7449862207)) (node (node (lf 10134659219) (lf 14227783764) (lf 10134659219) (lf 10134659219)) (lf 12953526453) (lf 123709890978005) (lf 3162407)) (node (lf 2214830107) (lf 4362592287) (lf 7181459523) (lf 3228003)) (node (lf 11208532131) (lf 58829979607107) (lf 110016824881924623227781164) (lf 15704342533))) (node (node (node (lf 368657) (lf 131952670539816) (lf 368657) (lf 368657)) (lf 35737416622121) (lf 120960776315028) (lf 3219847)) (node (node (lf 117110136283283) (lf 16912449622) (lf 117110136283283) (lf 117110136283283)) (lf 11584834533905444192282) (lf 8265136760400524181660) (lf 3211577)) (node (lf 14832345237) (lf 35738221944865) (lf 13208364209366475784230) (lf 3457393)) (node (lf 125906229469349) (lf 7315497035) (lf 139104127590573) (lf 14630469639))) (node (node (node (lf 385031) (lf 105565599039546) (lf 385031) (lf 385031)) (lf 3959840803) (lf 51133398278171) (lf 3260685)) (node (node (lf 711652314142883974) (lf 131956697071716) (lf 711652314142883974) (lf 711652314142883974)) (lf 68723570860061) (lf 123710025195679) (lf 3342661)) (node (lf 14966579355) (lf 5033746499) (lf 7583899689) (lf 3219847)) (node (lf 828759099802173576) (lf 1695823) (lf 131407344681134) (lf 12885426193)))) (node (node (node (node (lf 1204359) (lf 16912449553) (lf 1204359) (lf 1204359)) (lf 7315234859) (lf 53331750395977) (lf 2072701)) (node (node (lf 1319057) (lf 12885884992) (lf 1319057) (lf 1319057)) (lf 1515577) (lf 68725718605909) (lf 3162395)) (node (lf 87421711769747) (lf 139101174472861) (lf 9445746397716005191888) (lf 3490139)) (node (lf 123708011454617) (lf 47834058006599) (lf 1941613) (lf 14227767301))) (node (node (node (lf 188423) (lf 138548666662936) (lf 188423) (lf 188423)) (lf 3154468903) (lf 102157552558725185994768402) (lf 7382745150)) (node (node (lf 1220629) (lf 14227914836) (lf 1220629) (lf 1220629)) (lf 12953526425) (lf 121510733455565) (lf 3162411)) (node (lf 4093911069) (lf 12953575611) (lf 6778806341) (lf 3424615)) (node (lf 29139809902627) (lf 129206509478091) (lf 132507057873069) (lf 1089656))) (node (node (node (lf 630813) (lf 105565196386356) (lf 630813) (lf 630813)) (lf 91882494649641645491191824) (lf 1540282755446358086) (lf 3350935)) (node (node (lf 117110136348821) (lf 128657491050586) (lf 117110136348821) (lf 117110136348821)) (lf 855787295844155546) (lf 6510338135) (lf 3391803)) (node (lf 4228128799) (lf 106115691421857) (lf 8121098343) (lf 3424627)) (node (lf 1368103) (lf 7315497029) (lf 7584211047) (lf 1106022))) (node (node (node (lf 9961593105864873607174) (lf 123157785346106) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 31339638579221) (lf 12765570287955625000986) (lf 3211535)) (node (node (lf 10330428896601853558792) (lf 16107044966) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 68723839311901) (lf 122610177917086) (lf 3342667)) (node (lf 8191210140627843104918) (lf 13624713411) (lf 61030211084387) (lf 3441021)) (node (lf 58827831877675) (lf 7449747535) (lf 141303419363565) (lf 14227767313)))) (node (node (node (node (lf 1597603) (lf 102264782405656) (lf 1597603) (lf 1597603)) (lf 7315365933) (lf 132506252353743) (lf 1711436585126035516)) (node (node (lf 1543675923) (lf 14630469704) (lf 1543675923) (lf 1543675923)) (lf 31339638497305) (lf 53332555767885) (lf 3522847)) (node (lf 120409073885339) (lf 9298023808194401697964) (lf 9445746396616225063072) (lf 3277149)) (node (lf 1335331) (lf 98531217785703672605851654) (lf 59930565189677) (lf 14630469637))) (node (node (node (lf 1237127) (lf 11274879016) (lf 1237127) (lf 1237127)) (lf 7449468967) (lf 1531274456545771588) (lf 141304224555201)) (node (node (lf 29139004497941) (lf 138552693194836) (lf 29139004497941) (lf 29139004497941)) (lf 106115288604825) (lf 139103053766813) (lf 3309867)) (node (lf 10805813403) (lf 12953575583) (lf 130307497435301) (lf 3391851)) (node (lf 55528894341157) (lf 129207314800843) (lf 139104127639757) (lf 10200743943))) (node (node (node (lf 1417373) (lf 119858847760436) (lf 1417373) (lf 1417373)) (lf 106114751766697) (lf 12617996332616565440534) (lf 3514795)) (node (node (lf 47830433718291) (lf 125359358771296) (lf 47830433718291) (lf 47830433718291)) (lf 35738222026805) (lf 6376087639) (lf 3162431)) (node (lf 6375596059) (lf 9445602264933595545776) (lf 6912811049) (lf 3375481)) (node (lf 783718705347707014) (lf 14832738507) (lf 61030076833871) (lf 16912449543))) (node (node (node (lf 1433735) (lf 131953878499386) (lf 1433735) (lf 1433735)) (lf 11363464596172608782372) (lf 122610379350171) (lf 3326223)) (node (node (lf 119309428007061) (lf 15704457322) (lf 119309428007061) (lf 119309428007061)) (lf 106115557187757) (lf 1585320401457348640) (lf 3375445)) (node (lf 53330676293663) (lf 55531042021443) (lf 59930565173291) (lf 3383707)) (node (lf 102816082665643) (lf 7449731143) (lf 132507057660081) (lf 14630469649))))) (node (node (node (node (node (lf 548871) (lf 15302008932) (lf 548871) (lf 548871)) (lf 129205167022243) (lf 14966972619) (lf 1153054011731607728)) (node (node (lf 927837191354318982) (lf 12885606464) (lf 927837191354318982) (lf 927837191354318982)) (lf 103915996881045) (lf 122060489179290) (lf 3162391)) (node (lf 7969822190145161560200) (lf 139100906021045) (lf 141302345490653) (lf 3359063)) (node (lf 87046200935750735069642768) (lf 117111747289283) (lf 13355938164705535475754) (lf 11275378728))) (node (node (node (lf 303109) (lf 119856968712216) (lf 303109) (lf 303109)) (lf 12684992677) (lf 5704933443) (lf 140754468700348)) (node (node (lf 3422740499) (lf 16107044936) (lf 3422740499) (lf 3422740499)) (lf 66524816023577) (lf 68725718556749) (lf 3195173)) (node (lf 981871590655615122) (lf 35738356244511) (lf 7181492323) (lf 3440993)) (node (lf 3422871587) (lf 1663051) (lf 68727060930605) (lf 15301910628))) (node (node (node (lf 684626317392527492) (lf 125355600674856) (lf 684626317392527492) (lf 684626317392527492)) (lf 16040452263) (lf 119311307415701) (lf 3162371)) (node (node (lf 83418980732527781374738436) (lf 15704342614) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11584834534455804051482) (lf 139103322218653) (lf 3424565)) (node (lf 12684894365) (lf 35738356260897) (lf 129757741613220) (lf 3285391)) (node (lf 125906229436579) (lf 5436448843) (lf 139104396091597) (lf 1105992))) (node (node (node (lf 385041) (lf 131953475846196) (lf 385041) (lf 385041)) (lf 3959857203) (lf 1794139) (lf 3178765)) (node (node (lf 10268893331) (lf 138553498501216) (lf 10268893331) (lf 10268893331)) (lf 33539064504349) (lf 6376054815) (lf 3522881)) (node (lf 12819112095) (lf 4765294659) (lf 6778593321) (lf 3506553)) (node (lf 92919941079177) (lf 15906480325) (lf 110620845065368920025317422) (lf 12080021521)))) (node (node (node (node (lf 1204357) (lf 16107315312) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 1712209) (lf 679987)) (node (node (lf 401425) (lf 12885737536) (lf 401425) (lf 401425)) (lf 103366241058964) (lf 68725987057755) (lf 3408153)) (node (lf 50031738707987) (lf 106115557138589) (lf 123709890896033) (lf 3359067)) (node (lf 123708011454623) (lf 1026932878448541828) (lf 1071986469458493610) (lf 12885991488))) (node (node (node (lf 1351813) (lf 128653061865496) (lf 1351813) (lf 1351813)) (lf 3288719399) (lf 5839151123) (lf 901214)) (node (node (lf 10403094675) (lf 119860995244116) (lf 10403094675) (lf 10403094675)) (lf 12416622761) (lf 123709890977997) (lf 3227943)) (node (lf 1946378261) (lf 4228341807) (lf 7181459491) (lf 3309923)) (node (lf 11476967587) (lf 12175256455500821782594) (lf 132507057873125) (lf 15704563818))) (node (node (node (lf 630801) (lf 11275272232) (lf 630801) (lf 630801)) (lf 62126769446953) (lf 118761551593620) (lf 3227907)) (node (node (lf 99516339658901) (lf 123159932829786) (lf 99516339658901) (lf 99516339658901)) (lf 103916399583387) (lf 1826911) (lf 3227961)) (node (lf 14832607389) (lf 11806208975238779568176) (lf 7584145509) (lf 3482023)) (node (lf 125906229502117) (lf 5436448837) (lf 8855504637150434525356) (lf 15033171975))) (node (node (node (lf 647175) (lf 12482838586) (lf 647175) (lf 647175)) (lf 3959840787) (lf 52232909905995) (lf 3293453)) (node (node (lf 1253401) (lf 15301804132) (lf 1253401) (lf 1253401)) (lf 35738221977645) (lf 123160269373646) (lf 3227975)) (node (lf 12819095703) (lf 6644359235) (lf 8120770601) (lf 3375485)) (node (lf 828759099802157192) (lf 5436465227) (lf 1974385) (lf 12886089792)))) (node (node (node (node (lf 1335431) (lf 16912621692) (lf 1335431) (lf 1335431)) (lf 3288703013) (lf 62128917192781) (lf 208915598770268)) (node (node (lf 1450129) (lf 138551351017536) (lf 1450129) (lf 1450129)) (lf 35737953542185) (lf 51133398294557) (lf 3195163)) (node (lf 102815008792731) (lf 139100905971885) (lf 9445746397716005191840) (lf 3539291)) (node (lf 8264866511433774596240) (lf 56630687899719) (lf 68727060930667) (lf 14228168788))) (node (node (node (lf 319495) (lf 98967321215016) (lf 319495) (lf 319495)) (lf 4228243499) (lf 1744981) (lf 7382745150)) (node (node (lf 29138736029715) (lf 128657088397396) (lf 29138736029715) (lf 29138736029715)) (lf 12416524441) (lf 139103053766869) (lf 3195179)) (node (lf 6241394717) (lf 106115691405487) (lf 59930162520133) (lf 3457383)) (node (lf 55528894275619) (lf 129206375243971) (lf 139104127639781) (lf 16912449541))) (node (node (node (lf 630829) (lf 12080185396) (lf 630829) (lf 630829)) (lf 106114751783081) (lf 1540282755446358038) (lf 3416479)) (node (node (lf 6641530511650192507012) (lf 131956025983066) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103366643761306) (lf 53332690001951) (lf 3440955)) (node (lf 6375612447) (lf 106115691323553) (lf 7584145481) (lf 3473779)) (node (lf 10846892702916925472774) (lf 7315628109) (lf 7584211023) (lf 16107044871))) (node (node (node (lf 1302673) (lf 125356808634426) (lf 1302673) (lf 1302673)) (lf 33538661834773) (lf 12765570287955624935450) (lf 3244303)) (node (node (lf 10330428900450345598984) (lf 983142) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 68723570810925) (lf 1843297) (lf 3178833)) (node (lf 1318945) (lf 1613893) (lf 61030211084363) (lf 3473789)) (node (lf 58827831861283) (lf 6375989323) (lf 132507192107217) (lf 14228267092)))) (node (node (node (node (lf 873787397950718084) (lf 105563317338136) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611234469) (lf 132506252353741) (lf 141304224653533)) (node (node (lf 1812111379) (lf 15033172040) (lf 1812111379) (lf 1812111379)) (lf 66524279119913) (lf 68725987057749) (lf 3178785)) (node (lf 102815008776339) (lf 9298023808194401697948) (lf 6913040483) (lf 3318163)) (node (lf 2617548835) (lf 13356253318) (lf 68726792478797) (lf 14630821978))) (node (node (node (lf 1368199) (lf 116559507521576) (lf 1368199) (lf 1368199)) (lf 7449600047) (lf 1531274456545771540) (lf 141303419248833)) (node (node (lf 46731190542357) (lf 14630469718) (lf 46731190542357) (lf 46731190542357)) (lf 1531963) (lf 123709890928845) (lf 3178801)) (node (lf 10537361557) (lf 12819325103) (lf 15839568068) (lf 3457387)) (node (lf 88255274378863047984037892) (lf 129207314768067) (lf 139104127639725) (lf 11274616839))) (node (node (node (lf 1679517) (lf 123157382692916) (lf 1679517) (lf 1679517)) (lf 132503030833321) (lf 123709622493337) (lf 3547567)) (node (node (lf 47830836387863) (lf 15033221216) (lf 47830836387863) (lf 47830836387863)) (lf 35738222026797) (lf 52232909938719) (lf 3277119)) (node (lf 4228112407) (lf 9445602264933595545760) (lf 8121098341) (lf 3408249)) (node (lf 1384489) (lf 15906480331) (lf 7449960527) (lf 10200743953))) (node (node (node (lf 1695879) (lf 12483231802) (lf 1695879) (lf 1695879)) (lf 11363464596172608782356) (lf 121510733373595) (lf 3178773)) (node (node (lf 6789122479188201341064) (lf 138554169589866) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115557187741) (lf 12986944728738600452128) (lf 3391829)) (node (lf 53328528777241) (lf 46734412161093) (lf 59930564976683) (lf 1089543)) (node (lf 129204227498147) (lf 7449862223) (lf 1153054011731837136) (lf 14630920282))))))
set_option maxRecDepth 524288 in
private def p2445303 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c7c3374a3189ba28be21584548b2f165c30c4a2d891e22ba515c9550e11192e325800c94530c0431247718ee61dc430c4a2789a6252a512c8bb116a156444c491985b20b440a08918932b17144ca45cf80be01742e74a23896e189c510c483090208a40a083dd00c5287e30989fb08b504d63ba8727094a04d430d4a1d89ce18ca49cc84511c621d412789389437132c264806294331314263806282e705cc1a14a178ea6184250ac1c30a81284e112831a9423050424246738ed619ca507c37507852836016814b12f91f8630887e108a9282e016803108a12826133827c940f176c4f147018ec61c02348c7630d212816307843e8de31d8c3784a03938e185a09ac13509f9202e3b98a028fe7204c40587f294071dc430b4a01885627223a6c74f0e9927fe26989e893fb0dd429f49ab935610f24f0c4d30c5d19de33b8074930b01d433c87470d1a03824a5c5db0c5d248639385029017156440547298e561ca227ac3890a7d11f6174861a80ef11f403c807709e612b427a47eb89fa186c4aa8724868f0d1c27e4735935a1812377c6ef00e91c0e0c184fc8dff1d8c39a46618182195e4a5843e8a0b0ca4319447d899e122403c807709e613d428284b108fa198437f881710261fbc38186130ebe195c3b886330c360c9419482db05a61faa3f0c7090ee61d4a381c09501260a5415381050fc11bfe38187f70ff6204c330848912421f8437f80970126184c14a82a105521fa43f281ef101607342a888068dff025c04a875f0cae1bfc3b889ed01821fa4156836505b60c4430d8816924302540498105057a27fa381c07900ee1c0a48fc2a70306184c27e8761930a1d82381c50709e5197614086c90cba1c0c4f64707923e27b2330c0db0fee1fec21184cf0912025404989fd0fd2204c22b89210e0e02d406086610fc21d744f0810693fb27f440980db0ff6108c22b87070cc21bf421e8a010fe60e04403828d039a15bc3f24a01855e27fe3f2856f0fe527f606d87fb016a2486211892093f7268c3ae49f9870210f24fbc5d10c0527d616d827c93e7108c21e49f1896e12024f7c4d509f527b6211843e93d70ca4318480f901e27a62e9862e93cf0ca44a949e5929a0a12373c3510cbf197c37349e389aa18ba4f0c2950c25277e216864693bb127c30b49db8c7218aa4ecc427085224524ebc5990c31192e3b6864a922f245c03a43af8b12161c1e683ae93ab02f413f49638182258a4e9c29b04ce0b7413e46678cce01624e8c4cf0a31273e178829b138e186a4e6c4231397030421f46498542184a323c6490c8d27261cb8454938f1dd432cc6590ec2184a4e2c2f10c351d26060827e8c6b01d42f3867b0e3e1d2218fc3290c690c7618f805d0639255e31d89c3128e171c4ab49c38c4e1894265897c931f107c4c74947862a251a1f1c3e307c214fa4dec9bd138313142e58622937b25744de49bf8326131c28b49bd8c461894263894693770f741e049b98ada22a24d9c9af0b9617344d949b78f2615743d549b5935e17242e389b38c3a018c4d8c3150c4d26be31186250626187248ec29d008603e239dc4d311b1187625e891c88df18743b786610e761d442c2846f0c2126b62e8862e935724fc3af49a9844e018a4d3c6610e0e11524d2c32912e11c2e3b1870a923f247c22a49a38efa1c1a36fc075066619e43a386de9317262c3d949a1839a15024cfc1cd133b16bc2a0497f87e625fa4adc029004a256a390c2fb051119f6390865580ea195433e499b85d20b1a4ccc42b09a211d24cbc6ff0ee61c924cac5c300c5264e18886269323178c317498b93161ea24c7c5c30c1125f62e3897c92132424363498d8bca18c24c5c5590f2126262ea862e930f009c012802301f20a14362868e930b196439349838e06186c32e877893031364280897f87ea18ba362c7730d891cc63b9873092fb1724031497b8ece1a4e39586928a9b176c2a649798cb21d8234ac76b0d2925de3b087630dc925d631983ff0c6125ce03a81130cea1a5e3b6869692e31354319494f804e00944a7496f864a18ca4b6c5d70c5d25ae131836292d30c1c169496789ba18ca4b2c029004a258e21184408d670b8c30d465b8cb61aca4b0c6110d861df43a8495f870e112a4aec5cd00c5256e24f844492b3178c26c862e92af132431149558ee61dc2494c029004a24a24a9c4d30c65254626786328d97197c365494b92961bfa4a7c281129b1b144a5c65712931d7c30949478626018a4a2c65d0e05250e14089418e061cac364493f8ee61bfa49ec5d50c6124ee247861a92730ca41a749378eba184a357c75b0d5d24d616286d38cc21b4a499c45507fa18ba498c267125f009c0128280925b16dc31246ef8cee1d6c377492b8a4e1842494c4250881248e49186c48d771d1c35d492584ce0ba413e43dd87ba2492493c5430a820f9c2e28062924b0f7c31149238ee61d7a39bc74f0e6d2436486800c9243115c21f891f8e0e198437e491d8976018a48dc30b122524662c6859304520f7c03149178cea193602c864d0cd1191e323800c922b003402c86470ed6199a489c5bf0b7a018a488c2f10c31243e1c0889e921b01d4325876d0ce9242e33a8074921319643ba454f920e23bc47b854f1201241e48388e90aaa23b2483c5510abe23d2482c02d015e04fc092807700c5) (ReplayFast.packedGroup 6 0x1c32525c9a510a929260878914942f27a442649bf909624644d2883a937b1a0c32949b982be26d401c832f0c5e0ff433586730d0a1a8c4de847509fa042c4dc49bd84ce1244246866705ca0a0c504809d053a031a4dcc2c3030a0a7450446ef814a11ea1c2c039065e18bc1fe86ef070926d6048808d0a0124663e084cb09921f1e48989470c490fbe1f783250f8d1f7e133870c8f8f1d6c31947ab8f5604423e0c6230c4e0c54489476d865e26123b5c1850ca21a8a32ec267127e1b1438682811412148c29280c301760b943238667093a14d61c1843c87df1d6c1f788bb11ca213c47788d91206232c434887f0a0a2254133848b037620443ec88130f6a1ecc3b58295056a20cc060865c87df1f6c3ad876d068a14d414a82b50c261d7c3ae8767127e1b1437d89a30e5218cc3178331065e1f0413389310f8e2114423883f0fc61efc420884308560fba3e3c62f0d8a24fc3ef88b30fea1f2445788ad104606ec215845505021c341fe80b70a461f1a3efc7df01820a040dd88dd1186234424589ec8fbf1ef43ef88290fce209a29ac53511761ecc3da881311ca213c3ec881111de236443f8903119621a4282876b112922fe34f81848ed714141338425091606ec319862f06620cbc3b5829d0fce1c9c39287010e1619ec37d843f08aa148c2928475013e0ff448647e7884a122c27d84fd12fe19ac3518185025a04cc23a843f0e021c4a3b5c6330fce1c9c39286c70df61dac50447e78c660cbc198826709f613f44bf817712160d7c37982db128e28241e286c30dd219e423985230a420ec229ac5350fb720e42b288768f571a5c48545358eda1eac3ed884510a2211c41f88371082210c133842b09161e1c3f2862f0ba2157c42687e70e4e1c0433d853508791f9e27d84fd081e05dc2ff835f062a25f21f7c48b0ebe1d9c49f86fb0e1a1ca421f847508e6148c29284fb013e0fbc48647db853e1f562b288608f57184c3af875d0ece24fc36286fb13461ca4319862f06620cbc3e0826712621eac4228847107e1f8c3df8841108610ac22a848b08e6115c38683fd087a10fc1b4809d0f8f149448647c190b2217c3e087e710ba216c245842508aa10fc27e847508ae0ff4099809f01e2242c34080488f57184c3ae8633065e0cc431787670e52268c3af86fb04ce159445987d1100a237446188d108561154245870d08e60ff427d83710b020f1c48586f307611df627e8981093a245a3b6c76d0ee71dcc152829b106d1dce41d829f10a91db6309875f0d8a1bec3198329110a20ec42a888b111a221c444842304ce06ec13e848b0ed70b0c23a475b8eb6233c3b1c4dd11811d6e26984d5117d1d66472848f11b11d5e41d856111251d56103891882f71ecc47287d91022240441984fd09f605fc0bd8413882e104c48b475181aa0c3c1454747932a018c3a0c38b0a891cbe1038a410b1913c60b6812489df0204279409389e2020c277403b812600ea396c03b020d1c7e1c483bf08a2162c38f84850b722412227c44f029a112a38dc1af0e351cae0dd89248e3f162c11185928e37087c0e847158c7a26f200fc7b5003d1b863c98714810f1eac370403b805600ea023c02b008d008e04580330045006600c8086802f005c0434015802a021a00fc7db003d1c563e3801e8dc31f5400f407d80fa007a03dc07b003d01fe03f801e807b00f400f40598dc2016203ac71f00e9003638f800c8cd71d1c33546518e8e1942327c7470c9d14c63ad8530886b1d6c21a45558eb61552367c75b0d9d1aa63ad86a88d171d6c34546838eb61a0a332c75b0cc91c463b687408e1f1db438d46f38eda1bca35bc76d0d6d1a9e3b686a68d031db434046dd8ed61b7235ac76b0d691ab63b586ac8d0f1dac343467b8ec619ea1b9c76306e51c363b98a168df71dcc38846d58ee61b5233cc77d0cf11ba63be870e82c71ba40b146db8dd21b6a375c72b0e291a76395870c8c231d64308467b8eaa184233cc7510c2119c63ab86108a631cb4298466d8e5e14c221ac6fb08690dce375837282c71a740b140758cf601d2335c67900e9016633880588ca719ac02c46518cda0162006c6530019193e328800c8aab193c006454d8aaa156445344218c26239220dc63b13690e7e293854c873b15ac4dc42558c7a26fa129c08f04a909460478252830b02340c24189811a06220c3c08d030d031e01280c683af023c12841bf804e06fa071c03501c5038601a80e0806f00dc0eb438580720e72022c0290709008e0118044818b024420d4049804a0312020c041073d00ee01d8048871b026421040d7805a035a06cc02d01b1066e04a819a808f00ec0234197812a065a076c03d01d90996018838c83bb025c1324199812a066201fc03f03b90e3e018838e83a700bc0e941d1805e0742507c3db141d291e0c1829906a124ae2e986308ea7146428a819508c51d3e3b987531255100e20584030c0d101630084050c111cfe3a7873e8ee31dc43094a39839607ba39ec27d0d8f1d8c36346758ee61cf209ec13d06bd19a651e85df00ea19d43b68669147216842cf8058948b16e42c583db0a7d1dc63b8875e948702dc0794a418b6616d40314a3f92261892339c67300e928f62528a3b85f2186a51cc6190c2e0be417b84a300b128de26d8632946b02f417c827e946704ec13f466f80b2)) (q (ReplayFast.packedGroup 6 0x5fe133863306620cbc19488950fde1fb43e1878d0c261d7c3b386c50e5224641c2877d14e60614060817f04fe288c16d862694e71a7c350867314ca29c64bf84fa82ff1e343e187ed01820a040da817e94df099c23387e30f7e213c41d832905ba184c31886330ebe136c26c86c50daa246413f82c7058a02ec4b947b18f62230c2e6861d144125162ea888e82ff189431182db0912030413f86c9128a1ca44e5844509fa13ec52f817f079e199a3d8c7a70b6e17043d785d30f61299e29088c6948f12f44d84a23897a1e3c30e897d0b9a224c2b0888c942f109c296867a8f8f1e1c3f2841b109a174c3e34a0b8846115a0dec2e50f0e1f9413381bd0426211c16289b3065220ea4dcc4230cf51f1e3e3884a9233099c17380c304fd016e010805b1371241613f812f058d203e1e6852d14cd0f362c383cd0b11203634b86b703f60b2c04f811280f31d7c3b486c50daa197c03c405b80b622ec04bca61107d01e6133832905ba291a02dca17096e189c311822914160afc04b84cf1446120c240805b00f2204c482856508a2201c2db8a0e812f285c25b862314160afc31983290eae025c2b28919136616dc2e0880f1019246625b8a0b100e246420d88eb13d223b204bc4b71416204c04b841b13d224023abc4b70c4e188c1148a0b0fde0c6c5108141029612142288407141e16dc2d88757111913c618a894707ba0f9c24284f108a1285e25b8a0b0fca28842678633065220ec48c841b142e212a4b9c23912e5291e13f82c7069e291c1a8809f025a093406386830ced28863138a210c451f1e3e084bb097a1f1a508c4b70c4e188c1148a0b144628442db85cb00c605040a5848508a229b62038a0e942312dc31386230452282c5118a110296018c1ee848509e302bc2784a11845212dc505845107ce0e3c0318375142129ae41b88690ade215a534c4e309c2292c533c52f0c96299c48549bf884a184c3af893f0df610f423a84730c6618bc08683c907f226fa29ac4930a69299e19785e10c612996250849d0c99298e14f838584ce0e12530c56f113127660da81b913b11c16245842504ce0a7406089cb0dfa1c1437486cb08ea0b0c13f4943853a03044a189ca94bf109c214864693f3109424589f894bb141442a4a5b8866155252cc8ef14af159c4544a5590121f4c48b4a538aca29462b788a0949f2114526c9bb11c9292e29684310e1927fe0c28502937715bc44f49b990a2269e48188d58ade22aa42ec48d0f3520f62ad87ff8ab220f23cdc41509f51d6e47b87ad109114c62b788a687c70f8c1c6438585ca06e413e410f8b6e043c50d8622821f17343128227044215142c68591071210244dd40218eb600840878385117a236c473886b0fba205446688510846122c3198331065e0ca4481829f0c261d7c3b3893f0e5210fc06087e6870b1d6c1c2853110ca18bc2ed88628a631d6c1c2879b0a621fee470894b11bd1e6e46a894b11a514c6298894b1096156c47e45318c5e174447989e90a611bbe4d3875c8a6323dc298884911ea0a7c24585c10bfe184c20787670e5213ea298c8b5129622da1c2c5b70c46189429f83e5029e1332087c437004214cc3ad810f11b6239c4358903119a21442158267053e184c3af86c50df60e14386410f821e217c42e885b14961fa43c5891910ca14c44ff88668a631e2c3f48956821f1d6c08787fb0f3618cc3178329110e246446385db1189043e3ad8a4d021e14c2308c569107914c63c387e50c660ca441d89191096149c424410f8eb6293437786fb0d8a14cc31983290c22043c3cf87ff1112246446a852711a5043e14f89310c660ca419783310c5e182c21b83850f9e20043d1880311162464470852d0a5e16042ef847b0cee043c2aa4385853e24c43198329065e0cc4317860b0c261d743b389a30e52115422b89b500720dbc2a583fd137219dc0da83850a6129361338a4d108610ac3f0862f0a922122526c2670dde1c34215879f0ffe18cc31783291112246446a85db11a51bbe3af863306521eb4308c62f112a025c1f7c5db11ed00863ad82bf07de0084478886111a223bc461842b04ce237440287d10f4e211c3d28807086e1eb43af875d0ece1b1437d870d13461ca422a84570c6618bc1fe836f02be0cbc1948677111a26e448c81b511d60e162aa85810ddd008615f83ef086e1d6c01088db11ce21ac48187b7119a214421587ad037614141c240218042232c2b288408043008441b856510d100863ad8a4d00421844421856511b127d619889bf865e245a308c611109e1a762a888488c23099c21586790eba10dc0dd87ad0f66099c215863306521844375869d0cf21b0c3918a4f0fc11eb614f8612804329343ad852100421e7c3ff88d51232141444440218a4200843f28787137d008630584370376141401088950f1a0a7c30983858ebe1d743b386c50df6268c394845508ae26e431940978f6a204c48c88fc804318cc1928505037614843058267086e1eb41c286c50df6008448c8095012e204c1b0829f13e9008631980210f6a0a7c309875d14a21d9a1c2c6330662148c28f860b0e121c9422a89b50ace0e123d6c63311fa1eb414f86130ebe1d743b386c50df629464d1872908aa293e4dc8456949b099c3ad87a31006211446788e50a0a10ac14f888b0c2624643af88e10a42) (q (ReplayFast.packedGroup 6 0x1fba433c389089520de133838504fe194404f869b02251fbe39386a10fde242a407c94d14c5200e393869b0d2a19ac34f84d90fdf25fc0c285008edb055427e46a580421db43528a4e8fd30e1410a89350d851f964dd88448d4b099c174843b893e11f43b786d3058e0b1431886330472136426d849f08fa1dd4363870108ce099c174837b0fc61efc427867312161a9434b87af022610ec02980c30a660a0c3eac1a1037d0dee233837a8f8f099c48c827f0176044a1bdc49f08fa1dd4363870104ce0ba44ad837b053e1f64408890b0d2e1ebc08980c3050610fc3d8c1b5084d1ebe21480bb087d0dee24f847d0eea1c044ad87790e5225e4363826705d2184c5048919070a09fc3ec8811036a02ec1bd476d8eda00823d1c4e512651e2e27289908edb0ca41978331064a185415f876d108a1f8c3df884f1076127c23e87750ef225e439486130c920a541fa878789aa21023b6c32f0662119c3b687cf0f422004472829f0c261df614f826705d21d7c3ae89550d8a1b5423e861914c6282448c827f07ae06d405d84390cce194c2aa86790d2a1ad4296811303f60b2a3b6c329065e0cc41928615057e127c23e87790e521b9c14a829f053a1f64408889502fe0fd627e862f09f605dc1fa835f06c619cc112869f064204ac0c247318aba23da373c49f08fa1de4394877512f21b1c380832f0662099c1748a0912320e14497827f036a02ec30987d910220dee01180bf89b229c2011c67306f6242a010c021004602fa278c4b70c46189c2788a20817f02fc434461d882613ea127c6270c4a173430e40bf90d620dc05f85650fd21e2c42f883710c226cc42a87730c261da432f86310c6625c42e884cf0f62189431182db0c3a0d3c112824f0c02219a05fc86b0fd21e2c194885513661f5205cc6731216299405c84270cad02e605f80b906f7199c1bd864a8cb70854165460b8a4a148c325405b89aa282a011c021057e008c473880300b62844458442191be176c470408987a6110202dc84500b6222c4728329052e0b742b288dd10021f3c15f86310c66108404487690b82197c49c408987fe0b74309860b0ed2055c373405b90061e8c4d988dd0836158447140238042016c04488510046196c41a469d94ca272c213c4270852192a32dc65b1205199648e88aa8cc70294071465b81820a743db88150fba099c23386490ebe1b1448c8385050206d413d8a6f06620cbc316865d132223e20f2c3310ed9008e4288023053e240a011c85108ce240c40a87dd0c261d7c3628023112e0ca40d4c27b13a5008e309875f0d8a03bc3db88150fba0d1429d8a090f6e2054309875f0d8a0e141a287dd01de14ec11e832f06621d9c394891904a613644858a650ce6199c331865d056a0c943b2865b127e099c16d82c10e1a0d740d4824b03ca10f41bf80228a77184c3af86c5070a24643b38729036a09ec5378331065e18b412942c188462332044c05b011200820dec2810a422582044c089037a1f943c3884f05821dca21dc69d108d0b064d988470836157c42641bd81120a7c14b889502fe18bc40987b5148e106c4d789011226174c47e417f89aa232a044c26708ce05fc1a281bd0e6210ec309875f0ece1b1433a8729125e24641c28a0905020b6c05d80c10aca022429d823d06620cbc160825309b218b4339890b0d3e199c5328185101e140c20a88a1125a1ebc3f989b284a729cc0c2877c847b099c309875f0d8a0a0406080bb070a246449787670e521d9432d86d50c6218cc26d84d9047a1974339890b0cc61a7c35f86670d2e29940c281130a060b3420a8417034a008c12981e4847b08cc11c823d03ca0b34089856f0d321994011443b94ae10ea3ddc239122d1cc61a2826708ce009c0dd81b5037210ec309875f0ece24fc36287291232022429d8a6f04f618b4198832f0efa29cc0c280c10cba25fc4c885df09f612744ec866f0cdb1c34220836b0cd91976309875f127e1fba29dc77f0f7626cc3e8427b8c2618cc26c84db0c621d7c36289190daa24fc0da802704ce14ec36a893f037206d40dd802704ce127453289d90cde242c38685e10bca08e4336836b058a09ec22040898f0202244d988048c17119c53f453b94f614ec213843d06d61c3229dc64f0aaa1a6c33b811314f110ee3da8813136623ba0dec2670fc61f943c287870f7e213c4d988470c261d7c39886c5037a0a0432e860b087614ec2ca89ae837b184c3af86d50fca1e1c4d988470f7e1e143f181bd036e1f1c5374a7984720b32537c6130ebe1b1448c893f0c5e18c426d84d9065e1fbe33986771216199c532837b14f615520bfc46714de05fc26784db09b2135453c88950fde1fb43e18a7d0c5a15943d88a7f8c261d7c36289190daa099c312862305b6122416382c514f625ca53ec6130ebe1b141c289190ece1ca449f878d0f861fb41338631065e19cc33b890b0d3e199c532837b14f615540da8281018206142818415110529ee21480bb0cad0dee213837b087929e6537817f09aa133c194863114f229ec2b288ca94f71fcc3d84a7994de05fc26d84d909aa0ca431882bf0c4a188c25e8a1314f229d6365876914e929e62e882dd0652099c233891904fe02ec53b86d70dca0b1c1628351069e044c11c808d049e1a6c33586010fad29de4bc8a758c26232a511c3770a89) (ReplayFast.packedGroup 6 0xca43bc8729109e20ec422884309a61efc3f1829505420fd22c0c7bb01c20a7c2c0873b11c916063dd829f11ca1eec14a8297053e0a7401080e102fe0cbc1988325057e18543ac87d91022225423e87790e520fd227fc49f14590dc6197833104ce22ec46c87590fb2204421284d308fa1dd43b787790cf61ba4394847308ea18bc1fc858106e2042c32a866b0dea1a8c1d88185078e13fa3ddc0e100421eec4228843091e11f43ba89790c26213a3ddca4d01c200843dd89530f3a1ff40b8861311b104ce4da80bf09fa19cc09988be8f770ca41978331064a099c1748615057e1964247847d0eea1dbc3bc86c712f21ba4394892f14120e1413f81b50c261f6440887bb0eb71d6c05b84d3017e13ec485864d0c960f1c21884728f77225440887d909a620cc15a83f48cb323644e387fd0f9a1e744a6865912711e6e24f847d0eea25e4309873b8e7618ca3b5c6e7115e22ec39cc48f02b3271c23e40a582b2029408940e181c2293a352c6c70dad160e25586510e390386352802101c2160c3c386328e3f099c3af86c50daa2824162863104361eea2c1c583053e05fc31946bb802e007a2c1c007086b099c174876a800f119c13382e90e3e1dd43b786910d8e1b4c4978a09070a09fc16382c512e218c431981b5013e08e426d81130d321a6c341868b0d76031c07181fb0b0619ec21a80070e72023404580f68e3f119c4a7863309aa1e640b8871f0c261f623b5ca3d0eea1dbc36386d312091d6e51e890914691ce626c84db04ce0ba438f87750ede1b1c369827f058e0b1431880b712e51c7e26c84db05d211f430c84a30e3e1934337890b0e8618c413382e90bc208e42ec82c50b561b5c363872a8e3f099c3f4468d937a031a2f8c7f50f2a119c45d829f0c2605c613382e90ebe255436286d508fa28f416386330946136c41b40e1804205c4070884e88b7128c3cd40e188ce07fc14a82a10f0e0ca441d87bf0fc60cbc19883250c2a0afc33187750ef21c2c394862f07ea128c2528841015302a44c083fd030a116c22a869f085e1a1c07040a986520cbc198866b0caa1a8c37c81850a0217c406283a308b6115405481e48cc71e1c174847d0c32128c3178595147a1e1c3df87850fc61744334884b108215c432685a91376211a2b8c6890fde242c38583fd082b116c22a80a901c107fe3df87850fc60ca4197833104ce0ba40ff86130ebe1d9c4aa86c50daa1a4c23e8a3d0c32282413f84a3043602dc20a864d0ca2199c337862f12161a6c35a87430cd2175c08985ab059606dc0fd41ff8f7e1e143f182e90c261d7c3b389550d8a1ca423e8a3d0c322824251821b03fd104604e842f08ad07fe3268571121505c601082bf0d4a0e4414f88bb053a05fc194889510221f643d98295065e0cc4192826705d218540d886c70e1605c43bc872907ea128c25281fe82e30a5414f829d117606c438586c702fe0ca4197833104ce0ba423e8a3d0946104439286d502e218ba208c29d053e20443ec87b303ff22a40ff82038d0219344e581b9050507fe350890b030a10442804171857e0ba430c859508fa128c2448a3d117606c438586c7106605fc194889510221f643d9832f0662099c2e8866911fa232c10188ef03fe16342c5803b03e21c6c1de82cb0a8a0424223848309e605c40c580fe840706ec2d482830c9a1944485868507fa031c04e845a83ff22ec40987b511de284438f80d10192112c2c6801f071607fc03141b1906605fc40887d910261ecc194832f06620c94233826705d20afc36b8775026a1fbc23e86190c5e200c24484a30b2a1744334864d11fa08542d482cb11de0424089871f0906121404d858d080e007c0d88203052603a400b457189b202fc4bf84a30ed614021ecc57d03f50e361ec838c882b0cbc198826709b2135427c866b1216261c34d868d0c9a085416581130cc6290a1c8c75b0eea25e41c8861310210e463ad87750d8e1de4394876f0da625e438586f105d2099c13f861307221294099817f09f90e4630982e9141206d4395826704fe0e144978467082a12242518390882b1f64197833104ce0ba405f807512161ce4326880d02fe13ec31789e9082a176c2b8475b88fa28f424484a3129e1d6c36386f10e1625e41c84a11889a22ea1c8c94f04ce24bc1c286510d0a0ba413f80b50c9a0cbc198861311761f6448584d908a20ddc4548411139602dc021896107220e924e5c0c70146027422b88ca929f204449ac56f0fe11d6e4c589350dae11f425182e90c3228f4197833108ce099c3ad8035000a00cc3ec86130ebe1d9c3628693070a20dc07b866f059613e435e862f0af207ea3adc2e90c32165423e84a3147a0cbc198846712721b2c3b48613129e13544f185d10cd223f43ad85a911de26ee2c689b38e3615024a7c46714ea24e23adc32f0662193448589910eb524e636b847d094628f4197833104ce0ba45048385106e06d4326866f0596242c35e84d903f619a43174935927224d2499c329065e0cc4499493984ce13544d78939129e1eca4d7c039006a287c3ec493988fa128c1748619147a119c49c496194120e140da89149273135436b8329065e0cc413388030fde19341c282150d860b2c4d18113085e029422b493588fa128c51e8329065e0cc446587990f9624ce309875f0d8a0e14326890b09b2)))) (q (q (ReplayFast.packedGroup 6 0xe4421a84370722001a126c4370c660e4439c865883e7151438d859083af030c4f6406f91fa1484477406d92f21eb2019ca4f004200cc319862f06521cec03780330c660ca4010806d107618ec308884c82f705b424240b9830a19ac351409181ba192c216870d06de1152036c03300d9022e1d3858a80db01b43194079827e02bc06b4033806605fa037c8d510a101b6010856b065215bc441863b114d00ce26a8033119a008426a87870ff213543e5829f0f5a135426c84db086e01e42b588c90c76221a028c26703ad00ce010803311ce2114472805100da18ca028c8b1108a20043d087cf04ce008402888cf09c2138c2b288dd0f761fa43d6806f0ebe124c23586d50c9a0fd44858a790c6101be2128845053e20043d087cf04ce1eb453d875f127e1b1437d870d087a29a41bb88e10b6e15140d9871b141216442c683a70ba211e4161863080a3211414f88b110021f3c23387bb0f5a1d7c36286d500de18c44ba808b05ba0142045c26704fe0b1c16280bb02ba25ca037c84500db0ca4028c88b0c7615ac471403384ce0084028806d0c6618bc198832f065200cc42887e30f7e210c427883f10761094245863b109a27a42eb83f50de6022c1508660806718cc194832f066218bc037829d006622f43ca87f50f9222ec45788850c9218ec3f4875f0ece22e436287290bae09ec1fa864d0826123427d40338c661c1404888d909421274019406f8c660ca40f9863300de122c250849d0f3a1f343fe88d9053e1eb44bc893280df18cc194832f066218bc133806f120623643ec8811112a18ec48089e90bae0fd4379808b884a1f9c39387250e0219ec37d843d08e60dac1e483b080df1eb420b87670e5226d2036c4d309b613643ce87cd0ffa210c46d88af11b201b43f487ad0f7602e43b3832f06520fd4394866b11122994351863b030a235c209850280a30084028808b0c660ca40378851107618ec426824d0c5d01be319832902f601bc0f9423d8b6e18a2037c633065218bc250849d0e7600ce060829d0c660cbc198862f04ce19243f4875f0ece24fc362872912620a044da81bb036a00cc337806f1322177c4ec866c82f718cc194817b03e722f43b088ba83af0b9c519417b8c5e18cc19484a10e7618cc194832f06620a7c3f487ad0ebe1d9c3628729126226d412989af0f95022e26a884109b2136c0bd829d011622f43fa87c911761f1c3d641a987ae1932045c29d09f203040d4808b102203e44bd87ac83531354233806d119505ee26a88ad09aa232c49a849d0942135426c84db08ce099c14f87e90f5a1d7c36286d512622994333869502f602e40018113058e0b74401417b8f960fd2036c4d909b600cc197806c81730a7c3d6875f0d8a24c40d4823c80a3119c133802100a202e43198331065e0ca40bd88510fc61e143df884f107e20ec1508649018218ec3af8767109a1b14394891904fe13ec172841282f718cc194832f06620a7404888bd0f2a1fd43e488bb110a19243f4863b0ebe1d9c45c86c50e5209ec30e4091853a18cc194832f066218bc13380c10122075c48187b30fb2225431d89010bae0fd434b817b05ca06e41c289430d8610a421386d303e60b2c029811282f71f643d9829d01820244077817b0e4e1c04363869d036a0a020ebc29d0182024432480330ece1ca405f40b984ce02e442887e30f0a1efc427883f05421924060875f0eca24fc362874d088a246413f82dd05ca20ec31d884d03ae24f442441d789b2136c197862d07ea19cc209864d0d7e0f540eb85f28173136426d829d017222f43fa87c9117619243e3c0790ec3221431d856b117109ee13382e713a902e614e80c1012202e4233829d018202440bf806d81820a7426c84db04ce1924019875f00da1b1413d828081230244046808b0a0603e434887268173136c26c832f02fe00ce060829d04ce19243f4875f0ece24fc362869312620a040da80b9006a00cc07a40518042014442887870c6618bc194883b0c762134126c5d51091014601080510c660ca412688bd1176221431d88b90ad22262126c761102209344da47618c5e18cc19484170e77240c44a863b0bb3240420cc5d511ed105e3198329065e0cc414f87e90f761eb43af87670d8a1ca4498825309fa13ec3ee87c3030a18ec35087d7082e1932028c05103c7298445d40518042014431881e3012202344088503049b1d843d6405180a2203c048808d1241078e0f184d5049a0a5c53b424d83c625e43d68903112a18ec1ce890083c713543f787270dca1b5c26c84db08ce099c20c82dd052e0d3c163824d03c61f64485869702261f1c4a087ae83c71eb43af86c503c6282220cc4d909b6119c40189030fb22254454863b1202176420c86730e75200e14f87ad0ebe1b14498823d0a7715bc3e2423d853e14ec11e4051901e200c028480f92f21eb40bf480389aa1fbe46587bb853e184c491891880a31c9c3dd87e90fb201423f4c29f101d01463938329065e136426d86730d3e06142818051053e240c4548419120218ec44a405180ae0144499817e8f770ca419784d509b2136c46687990f96221c31d86731192104c39dc69f13fd16061758619042a0b121fac331065e242a010c02114d5038616282c904de044a010c0e1057e008430a87bb0b022114421848f12a611f41928331065e) (ReplayFast.packedGroup 6 0x22cc3e887a7100a201c22f84f1118620ac4688095012218ba044c329011207fa079c4e10c5d022626084c50fe61e5c4a3888480db269c194832504ce022444a80f300da22ea079c639098222a431585c10ace23ba044c08906521fa42b287bb053e099c3d6875f0d8a24bc31c83250be6122428684b1098e1fcc53d80f311121e3c3f687c3084a26fc51f870d14d22242079c7f30c720d841308a190cb21e9a044c63906520afc079888508be13043ab881f0c56170404440f38c720c942f984c10a1a1fcc3cb836104c22862044c29f04ce1eb43af86c5125e1d744d180890aca09f43e8880511a202540da862f0122230a044c2c30112159404ac8d109ba230a044c29f0f5a1d7c362827b04ce24bc3ae89a30df61fa431785650fa2201446880f3118500ae19483250876099c101809500561ed44098903112a18e40368947098a107c2e3808880db18e404c883301820a7440987b50836104c46c88fd084a196447781bb037900ae194832504ce0afc14f806d05b6175c0158817112e20d431f802d832a0ad41b182250642052c396402b84ce0a7c16d85d70aca0ca4016863900ee22343d3882b062600ac0ca8a19083e1472016c63900ee099c14f82db0bae0ca40ff84c50c9200ae4a3802b005a1e0c0ca82b5020d07fe2e080e38c72188a044c5150a3a133c1ac873480db0a7c194832504ce01b42b285d70c2218e432c888d013220aa036c29f06520cc4192826709ee0b9c172856500da1f743db88f10c2203043d6875f0ece24fc3628693050206d407184890111038e0608a7b139a195c21380e281130c9419486110182099c14081b5112e18fc40b87b904aa23e4044862f099e145c0bb866481131edc40a87dd04ce178c4fa83f5084e02240ff42558c7e09544ca406d8aca01b212ac193079501b631c807705860b9417383290792133c32c888d0f4a1f443d388050a36106c12a897d11a218ac21284e1091227d41d4847900da1c4a32cc6390b821892320c26106c10f263d6863905860ca4192875f0df6189c24484b10c3a23442e083c88c3b109423a43c991121e7c3204095865210ec04a87b51026240c45d8957112902b605680d6812b0ca421d82030c3a133c04a88bd0fee1e5c44282550aca1c544594095899e0ca41e488d50c72130404a80770a2a107c4a386498ade220a30ec329064a10ec10185650c3a22f43fb8797110a22cc31c85c10c820c4c4a38a19083e14741ac898e8c8318e43158a1904c20d8428787348c3b1594194843b0406235431c84c1012a01dc31189570b822232308c897106a18fc04c43c9879223522fec2610c090f2631c83c8812310ac22b845501220ff41fa43cb86c217f428e40f38856115423d847507fa0f2c4fa40e38d121a84071818901e517ce31c86268be3084c16245d781821924491827e8427068410981fa8347068c0df45a78846115c4fd86128ae3160c27089f486df0e541b7456b832a145a298c423107d1486256844c89d319f4274451b8f4e104c475448d8bb618c2229c4c70c4d10ee1c8884d0c22213a209c7c1098e104a21ac0c11239105e2e5895c87b3208c04cc195056a0d7a03bc07707b1025601680310f2e13042294077812a026403b851c88271f0451f831314310f6604a80990a350f262608626873b00e401a845887230e742988900852f0a7c14b889485d70bac1bdc5a70c310dc610d861886df0cbc198865513ea1d2c17585e706d7168430c425386ea0f6c1c7424d80f21142101c00714d507fe1408445037306cc5114133872604ca0d8c6870c8e0e4c20a41ab83560f620c2c6c704fd05fe484847c82f70a743a44159921209fa099c42d08a904b6012802705050156211845480671ba4391402182f61202003c02100661854321834500aa213c4728007053a04b445d813311b20dc44a9413391ca127c23e87790e521dbc36987750d8e1c041748267026618cc31882c7058a25d426d823906f504ce40887d90f6623941338331065e05fc09980bf050610fc3d883f4825b01544278033004218543218007053a23941a282e902fe05643ac812c82e316bc29f415980aa213c01980210c2a190c00388e5053a05fc1a282e902b204b623e87750ede1de436386d30e5218cc19783310c5e20443ec8267026602fc27e828307ea19cc0da81b90d6e1a7c0c2812d05960fbc0fd415980aa008401986150c86213c003829d052a232c47284a5094605fc319832f066218bc21b88110fb21ecc1a282e904ce06c42b886c70e16080a003c8e5109e0ba41338007049a22ec21d879a800f20443ec87b311ca213c1a282e904ce001c46c875909a6254c23e8331065e1dd43b787790d8e1ba4394892504fe0e140da875b026502a632583f480ab293c0ac8021006618543208643068a0a7c3c382a10f7e1f8c2f782e9015211f43ba876f0ef21b1c36987290c660cbc1988267017e13ec27e813307ea19cc14186a70d3e1bdc0c2805300aa04b406282cb0ac61f52054c633065e0cc431787bf0fc6128c25288410cc61dd43bc870b0e5202a20acc03302b205c439c884282e31efc3c287e308ce07fc319897509b6184c21a82e90ebe255423e861909461c7a0acc03302b205c412689530be222ba0acc49f02b109363b586e7072105c6019824d09a6001c32c86130f3a1ff40b84007886e)) (q (ReplayFast.packedGroup 6 0x53c03146a18862296a305c6fb08e6187431983f902b6027c097823f0cd619dc485869b0aaa182c088826d0e191a2634484c70bae16a434ec3090c4911ee23d847302b604c43d546898c4e188c18585a88d0f149418c862686670ba417b83330dba199a33ec63b04c6182227cc4f9078d19b63188975006208cc485466580b21d142d541898312120a331c0c3017a265c4f640bd8302128427e400f801e02f207ac00f01e9105e0078416825b003c0964661801e28fa06dc00f01b5093e007824e8cb7003c3a3410f801e043a32cc00f0e5d1926007875480fb003c03e407b801e01ea01ec00f007901fe007807e8c23003c50d45f7801e26522ebc00f143116ee0078a408b73003c4e145a9801e25f22b8c00f0e29159e00789468a6f003c4934063801e018a292c00f1225148e007891a871f0e3c22843c187b60f020eec22503b9038e26080e28a3b087c104419789ba18ba0a4c149032d0c9e0db8269050105fe0bf892483cb137428241638bee146200fc3970856134422a4013885613744e44011821a0c9c0b1400f8026003c008801e805f10ac0f2401f805e007a28dc32d122d079626e8456805f00bc0f287a682af10ac268845682ab127c4f9403182aa055c319402f806200bc2a1450d855e0a32117c23b045d067e0d3819f04f908be117834e87e7140c1f980c489e30c1c14744e1892a186a22cc425092a10fa10bc2ef04fa085c1a7443b85b60b4a20dc49f1389104e10282d887b31aa40df43cb85e20d3a1e4c20b05ad0f1e309897706a10e56272839508a90e962ef867286f70bdc1bd439b89a618cc1c9c475064a0e1608482d28707135c3b643738cf21d721b7c2fb05a10c761988a36862b0a842eb4313884a10fa173c4e512d90b960ed833b05250b0e102858c84ab255430b893f0e1a14dc21e41e58ac61e4a0dec5230a4a191a0dac183139a265c27e41b187060df448a4189880e1212096c5bb0b72018a083c0d3051503de1cc839b121903d618b831900c5036e31286230a82053c4d440bd86120c2c50d806307ce188a054c2d304420b62052c235034a07e204ac60d04f9024617b85a90c3101de29282690e1900b601c864d005901b613f8941087d00b61fd8161121500ae05b826b04fd008e011843b040600ac01682bf0c2a0c7431f832500ee1ed4409806d1066117c0ca82b5007622ec1b1822504b60c840a7814b01fe036c07480e701221dbc23e849511b2025420e84eb0ea5025600b80190079024645d88cb084622a44d18459072e23da036c8110f660ba4194833104ce13dc14e806d018205ec36186c90d961b4c349877b08fa186424a84a7095222a4021891d01ea062434f86a10d2a1934052865a80db0a7440887d90f660ba4197833104ce13dc45d88a91196010c04887750ede1b1c378870b0da624941c2827f04f606d405a80b700da2364256845106ee02541d2897f07ea27d4406864b078e10b42968372812b0e4c1ca80a88123010c14e88110fb21ecc1748329065e0cc42f7826708fa18641eb80910d861b2436989a30d26025448e80f7017a02dc083842b00da137433c84550a560dbc317410787ae12ac2c18719042a1a5405282ca812b04dc0c4869f0d4219cc38784e5072a28bc255409185d2186423e829d04f606f203bc2e9065e0cc413387ad0ebe2554362847d025a01dc04884950ade1fc43e2877c8123095422f8a6080ef0ba4133829f09ee175c0d8402d8876080c15f80230c2a00ac18e863f00ee0c9404a8091005a20ca048c56f0121025621d8203057e008c30a802b063a18fc1748329065e0cc413384f7053a02542eb80c102f61f6440886c30d921b2c4d186930ef611f424484a9115224740bb81890a2e1a7c267867311960e5402a4095812a078a04cc4e1132101b6215806c812b080c01184f7036100ae19483250876080c0158095112a18fc04c409586520c9421d82030ade220c31f8094805700ac01182e904ce0a742eb817b020e22a2015c0230876080c015832909ee079444a888508be06c440f41e5864a18fc0f283d90132117c12ac56f1041079627b81b103c71cc445441bd870a20443ec87b307ae27d43c588f683630a7417482670f5a1fa43af89550d8a11f430c812d04f60f5c2b787f10f8a228c4fa8571132100ae194802b0c922252015c02b14a62962015c43b040618fc192802b012a15bc04cc0991065025604c8820805726dc01586cb0ed20a7404a81078d961da43d68730812b184c45440919152156c451402b840610ec14e8023064a24940d981e300561502036c4dd08aa00e41cb8393072a2024054402b8c7e01dc4ca84c304a9008e21d8203005601b44d383290046225418a8a5910261ed438a4089881617fa011c63905b60ca41988267053e1eb43f485650ebe1d7436289a3125e09f413f81b501121eec06080bb004622343e887a7100a201c4158313128e065450c83c5083e228446185190cce133c0d84023853e099c16d87ad0ebe1b1413f8089017603043ae89a30652008c3f687c3111e220c4438423072e1e2c0f284588047170414f826705b61eb43af86c504fe02ec3dd827d036a24bc49f87e90c720cbc19883130c46122425887f314321dfc3c0879f137e1384011408985b60a7c13387ad0ebe1b1413e81b5125e1d744d185650c720ca415f8089111a) (q (ReplayFast.packedGroup 6 0x14c6298884093ff176c45b49b99372232a4fdc409078514360e6850c93e7050403149e990f21564437472b853e1caa125c24b137527660c9851893ab148c31345258a4a18a24e5c88f0536218a40dc29b103527263d18622938f028c063442988520122121c24305a5270e1338678937f1eb419b8360937b042440349bb85ba0a6c1a749b790e6099c42d49af94ba214a475c1a5006d0c0e18188ea935307243b649a78122199a4d0c2bd032a0d924cdc32505b1146e195851a932f0d0419f86ba932b0c144ca46f781ea18a2062c6f70189265616982d1023a080403147478ed2197c3af895505ea1d1c30d499387aa185a397c2f90e5d146e398851a93230c043154819854a0a9c40c498d90f2176c43d498789aa221a4c0c4a9094e199a073c0e7007925f61748267058925ee273863684470bf411182d08f9b1eb43e6497794562712421c6330fea123442146bb802a1aea409c4af102525ce1de85e90b1525b603c82d886d70bdc1b5476b88961dac22843c987920b4a4aec5fd00c5255e44a82f110d119063208062924f249c43f494f8a1e0d824a6c3971149250e406821f1285251e3d682d4928b098c159835a92870c1416849418846272249cc63f0ea524d610382d89267016c46244ef810a13ba092c083024923ee47d88f892630acc1ae480f8c36203c42989c510d9244e407891310a5249e4f588949233141448c862e924721bc194888290cb18bc31988650bb6234643c8329111d205646889eb1029248606887be923721d426a8872923325144494917844a0c8248ac2c502b6044a0fdc2cb058e08dc0fd491385e221b2484c92f0f1104f60a0813c920b230424f88ac91f7127c46f48f18b1609142c848eb83920a2246ac2e90595234644389e31115233e46388e110ca25c20b6c16d024922fe43b8329111922be4408329112d219643d83291121213631885d5909a17542e988f2909b23d42ed88fa87930cfc1e4484784021642421c8c709aa238241bca671185205e24687f4902b21d44f1887288fb21fc23e8868902712cc03142c1858222f2146c14d029e0a3a0b7c2b1051905ae0b7816b016601ea407c2e905c62152406c305051d09961ed837504c9202e43c85d510f92026441888f0aae224a403c26705ba0b1a3c7c78f10a5117622e8862824b02bc09248058722213a401c63f0c09049609f81249003099c4cd47fd9172108c46447f9855a0a2215dc2bb020d0fbe1f788fc8fef233426a88e68feb237c26a88c48fe7232426a88e28fdf232c26a88e48fdb244430b8885093e222a2b8c05f00c20c82229c63d08a615c212bc2570fd30cec1b147e7862e172431247e388a202d44a6827e849f12dc12786230b6e105c0a0814b0312121450784508fbb042c52445078a12141c22547d581d20a4a080c2b7007604023e6c33505a51f2e1d384728f8f1aa432947c180c60e2c22547bf88be1e7c226416989da05a21e5c4230fc10e962f083a4861b125423c4219861e0c3403141a985e21b943ba83cb06a224444e282190cda04dc0d447bb8c4a188c26480f48f73070414445c78c4e188c2e380f48f6b0ca443947b185ae05ac09347ad85fe0bf403147ab86160c2403147a78c4e188c18584168e83105c3a046898c721a223d2c559113518d631889750c6915962b28a51108d15962a8856510911a9e3f986a68d931fcc36446d38fe61b4a344c7f30d11003e3f9800e81eb1fcc07a44178fe6105a096c7f3025919863f9866081b71fcc06d424f8fe6093a32dc7f30cb5043e3f9810e8cb31fcc32c46498fe6192200bc7f3002d00563f9801480331fcc00c46118fe618422fbc7f30bed175e3f985d68b771fcc2dd47a38fe628322dcc7f30b7116a63f985a88ae31fcc2b845678fe6159a29bc7f30a6d011e3f9804680c71fcc03145258fe61492291c7f30a450dce21183730c251b2e14c802a8d771fcc00c86ba8beb1fcc0e689a10a860f9c36543058fe60c120b1c5f502c51e7e3f984bf0986018a343c7f30d0e188a3cec01d0776082a0b4c7f30772018c2598119090503b600d80ec816305a4058479b8aa2218a1c6c40107190396072807a8f2f080c429445d8bb621920afc4e70c66057c22e47938dd218cc3178473047e0fe431a478f90ee06ec41c40b18162049227fc4ff11621254467433382960c8a05cc2f10171008e1388022800f09c400340f78fe604fc03140b985f20cca011c1df004500e601c80f6811b023405c47878f522952172c2b305c906ae10a81aa8a3b06bc28e40878fe6005c00a8019010d1e1645e805b11991e0e18086268f0324fc4f9428584fa0a1413580c68eff006c092477d893e280a3b6c2af05111dae06984648ec30ba430c475b860e18a23acc0d308a11d5e103858c84630d441a9823104a1035e00d80d68e6b1354211849f0e6a1152281c219043a0d4a1e8c3d707a2140a3aac4db0e9b0cb4319409d813a09fa3a4c5b10c451d1e09b83508e7718cc39cc15f08ad1cd640587088e630bd4397c4a90c350dfe253837f08791cb606082848e3f268c3d1471586562632382c63b1325126624c86168de30ab414546e784c6180236ec30705a11b2e146828902961b2a369c289060b0c0c18280628d9708a403145a591ea15a445142ed8c2e186c2d282ed0ccd1b2616982d9029e088403146a787d2) (ReplayFast.packedGroup 6 0xe9407944cb818e002451044498c220c5c30881cf051e18440e784cb082e11242a2424f8b9a25ec30884b70c3e073c127854492f717343ad85c10c89212e24d86528b33212c503884080171254005454d8b3218542a68a2e92ef0cb44e041078562041a48ec49b147517e60c7863f0bf2107c3464919826e2472450c42b091e25dc22a454d946e1532433c601080a17b241ac57708e51cee273873a8b3322942cc88a0904f0cec19e8014902718fc10c835f06ba064c3a6c26100c50a3631c828c89c7138c3a647bb832a18fc15e468785e213820aac1550f761a1a405c195056a0d8a1ffc3ff046619ca1cdc6130ebe2554253899307350f3e39883cf0cce146c1d286308e7b0cb450e441389b600c601884fc801724fc0058458850309ac05d8280822b00f408a80b2824f117c22688670191033614c84128143149c050407b819a01ea08dc11b00f5045608a807a823f047c03d40c9819201ea091c12300f5026e04d807a8037006c09346ef9046209c27088348d3b18bc48c880a8043204c010452388461bbc309445b88461c7a1cdc4231356184a10fc14d0c2212dc066821f073503c62ee80f082df034c0b7438382aa0c2429186110c45055631384cb0cc102e626a849f02aa24fc38087250eea18cc2ee845b0c360e0c05c416783520bc439e414986ca0d740b381488b9f017c2e786f6850f052c1138287063517363d386110b9a1a724b5c4c50acd16e6442887113ce22c213bc5b90982272413b40eb810602042f640b3816601ea01ec0eb0079050e1f486a702851ffe3ff88488fd3096c3f446d390ea0ca436948db8982276a1bac2cd06ea11e231ec63d0c551f5626a885a819f033c3e0c2b10515093e12786288dd7173451f46d991b60a220f9c3dd07ca07ca1bac6eb0db10ade15b87d4848317fc300841d06ea09042c741698bd217ac00a402182d20082396c9671191104e178872c86870cfc2094223810602141a1414385a6088c0a180628197032c03d47b18c7e2762376c9e910fd1b763cf87c08d770ce400a407f9196065c46c407d8ba6240203dc07b00fe01f400a468d8f5a0ce41b045179176125446c444188c6145a213c3f512f6242a193c0d308be09da13ec617111904e60db8009064e09f409c868c86cf192c21383670881185e2b188828bbb18bc11f8632857b0af44b544c79492105c263830b0c4d036e2db86230a7e0f9406d44a19256231a07bc44b089a0f9c07b439b860e1ec436e40878dd20e6a00ac015010d0f3e25383ab8b3e185a1c0c3cf087907ce2db81f286db10ac26e847b08aa0db41d84379853606a200ac0150ab21aea146c4c10e9109de260844c84ab0df4250862e849f0f94147828d08921332050c3ab0bba1612022c6a70a81002e4aa893f084a138430b843d043a04e41ea86670ca2016434286ed0e8a093c005804904ee290c523870c8017002c05082550089093e49f8425087a0f5437d838106f216ac52180490142027c386857b049d290e49f843d07aa1ebc5218646931313744c4413585c204d23c0c7810e110e761ce843c8667230421188b0833320944608703110d0596054833305a5051e0a381650331236e0e7806289ff13fc46d88e7091622f2524c6250c460c242eb4a47837a14b42d54a4380ee09a42d5852f0e191eee35387ba83b307040ec81ea94830a8413580b7050128fe0e785409417044c0fd49858ab2220a41dc59f0b42194a154c83b0552207a4c0c5c50c050bb608981a105950bae175898105d9243e08982ca87e3087c105439d9162243c46e42df8a6e072c031413585be193201ac035130903c624f84230ebe1d743b38979127e268c394813513da0154505839d09f613f41f880f082a70d741b187ad043208a40a3832081e3054c078808c9473127c40749f791be156444f45a5946e228c2a6c56311d114762a685a487a7237c458889f128223021e7c3d3079e13ea120c2410a39277e4ef870c8ad7117c2b5425d84ba28e2207c40f13ed07160e28540946f15442ac88a09467105c0318629044e150248bc35f122e0d8a517c8fd11de1664481459384a6164a338c67105b116d610085b50b19280e2938586844b0894304412d840204b42c849ff808e07ba4e0c03106a126d60608282928727fc45a48d584b2076c0f6424384860b5a383c62907d61eaa0acc1590c351b8650388a48da7280c47144d788461c1a0dac3050da60a2c0e780cf00c5016e26a849f084627140da87750ef21c0438587290f5e0e7402d84d7136a2612338c0a904150066319862f064a174432440178c7e096c2d785eb0c01005600a8019002e1b820dcc0c112c606e4141466d8e7e19c2334c0c3087d128621284a08cc7178433442ed85d60bb2186c4f7000d093e212830c821f093c087460b8c721f9c2eb85c688a718f422989c10acd1286012860a811f023c33641038942198a030c0611285040608081028f3b099c46a42578566095a1e0c0850f390dd61ba83c08d4f08a43534a2d8b6e150226bc4d702fa13f2515c62f0a960dca4b9c5af12e5288604f81fa943f16dc29f88f191e2150250dc88b11220ebe44384d51296223a0fbc1f7075d28660e6876c93bf10bc4ef4a0d87320e7a06cc32901b123c6132818591e214742c840d985c6099c14c80c1030a06a2057c0af027e0362501c92b11c1))))) (q (q (q (ReplayFast.packedGroup 6 0xba430d83d7004e012c350884a8147107431f80170366255417487610c36165424485ff0bd2102c2a68753083a18fc05184050a8e09841c5879f0f62018a05bc263056627fa051c5c50bee1e7c3d8409188da160a032c263104e0d8c0c78015008e235201ec41d080a181c20186a702c5005e362826705d20a0c0128a090346012c36a89550ec2186c1eb813b00ca14cc04880170ca2199434d8685007a0a84386857d058a0b2c0ad809f05d6044a01ec2670122012c0d1895505d2186c3b083d70d8a0a0c01280650a6604ec00b87f10cc900864aa87610daa099c38680230afa25f200bc6c504ce0ba414189550c3604ec3b08a090daa08542c082cb02b6027c01e8495136a044c34c86cf002e0ca405b40178d8a099c174828312aa186c09d86d50ec20854165809f0b02056c01e849502261a5c4da849f086e1684107806505ce28240258615053e274c3ff80a3105220bc377881f12e6005c010801481470c9415f80a30f761f0c1fa88870f162342051c49f086e18543e783f511f61e2c482403d8d8a099c17482830daa25543b082150596027c084858102b60c942d080650c3604ec2ca82e7016a282430a80a3053e274c15087ff018e19fc34a811308ce24ec01e8823110a1eec27f41518c7e202a01ec2bf0a8214fc0e183890166039c01e8829105e207c0b4863f0481028e362826705d20a0c36a89550ec20854165809f0b02186c09d8a0911760ca405180c70d021b3405bc0230555028e17389550ec2165403282670daa16041948895065e1b141748283042a0b2c04f810902b6024405a8a09052a012c077829d008e213c3e381c30a7e235447b83890e1a14ac294881101660fb401e801481230194362826705d20a0c4aa861b027612243b083d705ce02d450481a300961b5421c80a3012208542c082cb02b611b408986990d2a1a0c38c80c7095603bc15084f708ca2842048c0a3087214cc09d848907ae165405a8025052a194433286850ae6031c07782a105320a7445d8895109e098c226804711aa219c31f846480cb1b1413382e90506255430d813b0ec20f5c0128a0900961b540328439014602dc06382a10fb223bc04888f702a20b1c4fa85e3031201fe233807e831325642c141518ca21a6c244810908da160c08988d909ee0544241818909e502de4aa82e90c361d841eb804b0daa099c33f86850d2a194410a858105960cc4236811280cb1b1413382e90506255430d813b0ec20f5c0128a0900961c3403282a1016e1f6447781bd134d0196133870d12aa1d842a685730d8a0ba4141861b02760f5c01281a300961b5403287d10cca08542c082cb11d2027c29585290c9e003434d86850d7a06ac175c4e1018d01964aa82e90c3604ec3b083d7004a012c36a8267012201dc328866f0d361a1435e84cb03f6125403242e78c3e068e02586d50d8a255417482670ec2186c2cb837b07ae0bac21b83d90936068c5048283004a1934328866f0d0a1af426582a10fb2232c17383f512cd068e1ec86d512aa0ba42f7859706f6186c3b083d70096126c013866f0d7a243423686ab04ce1c341c881a287b30bac21b895505d2186c3b083d706f6012c36282710a2e243c01383d903be0a7c10180510b4713dc2c143d98a2e243c4aa87610b460ba430d837b0b2e1b541ec451792aa1d842ca85a305d2186c24482eb086e0f5c1bd859700961b5436282670f6623bc2a0853b03662844141813b0ca219bc2c186850d7a13dc26580ef08c90bae4aa804b0d721ecc2f788bb05d61ad434a872f0a2e0ba430d87610daa1b141338391122a1ef414146b98a2e25542f787610b460dec17485970c361b54487839107b32454098879d121a06841ec86b8922b009c4aa87610b460ba430d83d706f6165c02586d504ce194433780670d361aac35e870d037e243405581a1122901964aa872f05d2186c3b086d504ce10e405d870d0226056c032490f92aa0ba430d876107ae0dec2cb804b0daa1b141338a0905060a84012813b0ca219bc34d86850d7a132c3dec43901761c3403281ab865e0cc40d5890e80cb25f440080650355145e4aa82e90bde186c3b083d706f6165c02586d50d8a099c23384e10936145c3ca87c90ca219bc32986850d7a0e443508a0905060a8426546a192aa0ba430d849b0ec20f5c02586d504ce1a843de4213842625f2486c2e904ce0b1c3ce823704251ef6033870c80d3012c4aa82e90ec2186c24d8069107509ee4aa8761086e168417489d70c3612241eb84f700961b14133892f124a09fc0288583016a20ec525844d0d52117c03480050f7a09ec0df406987ae012c36a82e904ce01a4350870c80d314bc2d0806890231f643d9890c8fe31d3c47b47c784c60acc0f740698daa292c2be80688d4311b435081a10f3901a63ee82ca80cf086c3e381a280cb01c4089404f92aa271436a8329100204c448883d704ce001c38684f708da12aa026c1bf0346168c3eb89df1191012e408806900ce0194027804b009a25843f8453b816a14ec14149618ab21e1a29dc1b30a81068e29c81a284f70a74174802b04f614ec4b048f5856202ba3acc4490eb1229e06a84168f0327543114371831e1a3219fc2d106820cfc00a40df81be037448642f78f020152008c0df0021025617b83710129187e45389010ab223d2079c4e30ce6) (ReplayFast.packedGroup 6 0x138c04c8188885b08144cd4427831a03a408240bd884a1dd43b787790e021ba4394843f08ea1c0c05e809f0091056e26986e90c6617744ac847502b60bda088c09f025e0442089c1130d2e068a0cdc0c1001505160a2819a823f047c169440b89c617740d1415182a2061a062c97f031203120a8c1510d4500fe0d6803e87ff1adc0d143678176030c1b343f5871a163a1f9c2f30a061dc21b8c803083a107c1b88014829b053418c828a87d7068435780368763159c31e40ed81da01ea1d2c3a507610f6603d844c829316a4315861104c205221e7c8e5099e134c4f888d8874b1bcc0d1437987160de21c8c2af0be90a1e143854486f70e2c1f543798b86151a03ec07d11f90db62d0859f018d06f60de869a86cf06ac06343158312031a025c04b102101a60258664801701a4025800a81bf01a402580de81e701a402580f2861f012c03483fe85ef01a402586de82cf012c03481668173012c05c42ed80d2012c1e742eb80d20d9a09ac04b026904e6025813885cf012c03484268597012c0348378857b012c034836c836301a402581b08557012c41d4035809600d206cc06900960362141c04b00d213a213dc0690096146a12ac04b00d218d2120c06900961f720d4c04b00d206a2109c06900960e92103c06900961e4a0fdc069009611ea047c069011d00e60258038805b012c01641c380d2012c32e41bf8096160a046c069011906f6034864e837701a432541b780d215520d5c0690c8d068e034804b12150686034804b0ced062602580690ce5058e034804b0ca90546034804b0cd501d6034804b00e9050e02586508263012c337405980960162095c04b0ca5045e025864c818f012c33340b7809601a433140ab930e222a051c04b00d2137424a81970a92135c02a82f704aa1c22048c39709ad020e212848b0cad01a603487d280e30734187853680d70ddc0b840698fb215643e240678faa217a032c6fb0c3901461038201023e045c1db8062809f020c19f404d86221892015c44908a20e2c07a828e804f0c043c181430c49008608d8062802f117c3df80d10db9003651686eb0b6e14fc0c283db04ca184437b400987e613f2003c18f0a1e05a440140058bee1714490400392aa000c0ef80090e5e0012001c02b12aa0ba4001861b0d8a09c41868773000e008404840098056255417480030c361d842ca80170daa1b1413382bf03be0014252813100a2126c163879d05420a6c44481a1103e22143e1888b08be221c0068065117d00164aa80030ec20ba430d83d7002e086c013804b0daa099c32880670d361c34026833106521f0c063800500120bb2026c95505d2186c00b86d512fa20040d0846d000900ae4aa80030ec20ba430d83d7002e086c01381a300961b5413387d9112a0ca44be8801034204c433786510cce1d0c38e802b0e1a11b452f800503be013a015c21b0a7215f42d540038346000c3ec802b002e009c02586d512aa0ba43b0861b04360f5c026806b12fa068403881df037619942be8017004e25543b082e90c360f5c10d804b0cce099c13880690e1a080c52f85a280e325543b082e90c360f5c00b821b004e012c32987d904ce019c35080050e1901ae00b802712aa1d84174861b07ae086c025802b0006013432886d10d0a03bc1a286c504ce008c03382ab04fe1c3421c89c6809b068c48086d50d8a0ba430a826704e20afc09584a50262014447282c7052a18fc0ca8325122d000e01586d512aa0ba4133861b009a000c252813100420b1c3ff832504c605444fb400392aa1d84174861b07ae005c10d802700961b5413386510ca619bc34d86a90d7a028c00381df00ce1c3400180c7000a00240d082c505960cc40894005802e25543b0821b05d2186c1eb804b004e19bc35e86530d52194434d86d504ce06fc4eb81fb0156044c038815b0425000e001806b000a1f3c0df893b13ae282a051c017004e25543b082e90c360f5c10d804b0ca21a6c333804d00561b5413384f70c7e065401080670e1a1ffc15e832512fa20040d080ab08da160c089806b14bd01364aa876105d2186c1eb802b002e009c0d1804b04ce1f5c1c880c7009a028c21b872f00ce1ff438640a38346238c46b87d712aa1d84174861b07ae005c10d8595004e012c36a86c504ce22e42c1845f02621e7446481a1001a23b4032c53b0a41003610d80270daa25544eb853903f61c3435e842f085a0032026c1a3072225543b082e90c360f5c00b821b004e012c1338a3d0ca6199c3548065036e0132032c59503661504476402b802e009c0d1804b0daa1b144aa82e904ce019448087d710620e443b0861b018e0a8418a8a350056086c1eb86510ca6160c051869b0d52275c0b1406580ca001c00b81b3016d058e0df831d05d9028e4aa876105d2186c1eb80170436009c0d1804b0daa1b1413382a1146a194433785830cca1a6c35e81b703f60c74089406582c6078c0b180a3109e18fc159806482c7028c27b86c512aa0ba430d802102c60246028809082c718fc14a80650ffd0246133804b002e009c4aa82e90c361d841eb80670e1a086c33786bd09ee1b54362827f0872160c063846d000a1f2413d81fa8043005c4aa876104360ba430d83d7004e068c02586d50d8a099c3958023053e200413f80510cca008421c8090818f005c4aa87610436)) (q (ReplayFast.packedGroup 6 0x38c2b841b989d61eb425f820a82f723dc27588fd1206000c4548733072e15741cf884f03aa0acc13187bb008e07b209ec4eb0b2a04f4434831109960864517863f131e17fc12d85ec827b13ac09e887f0f5a0c0417d8a2e827b09c446582db104e0224275863f0b2a0afc13389c30dfa1b0c0bd8a2f037220cc0ca82b510161fa41308015064203a409e817482f710dc16d863f0ace107c26285190a2a0654231883302f6213a075c82706c102262ca84eb0c7e022447b80eb002a096c304850b1152095c148c55d109d022620e808881d723dc31f80eb0dce163a08cc63f0232209c20e851906ae101208cc1190521100631f841d08121ec44ae42918c7e0a4400a841d0f62018c130835d0566078a148c63f031e0d7c1488174823321fc08c8401002a04a420e87b0880318fc3158903031e0d7c156886911520dbe00187091196004c47b41198c7e0dbc0c781190c810dbe31f8015083a1ec4031877f0bfa27ec24042fb83c6014631f8050841716542a38a2f09d618fc10587ad11ee22a42ae898f04c6213a122c25b048a1812105c4eb0b2a151c517820b066a0b4417d826313650bee19a863f0aaa0d72105c3350c7e0ab417d872106ba073c0e3825b04160dba1ffc4ad09621d3431f84050c1209fc4a743c3883a12cc28c4375895e1d6a166c68909d5091e31f8263031e263c3464241899e120a085c4250b46125c08582410dae1c4c166857f08f109062128a170cf614bc2be857b04820dd20f4c63f08f6098c373804710ce091c0f4425f8fde22a41ff88ca806711cc01984fc8493279c43f41f790ce1804124824505a1058e50a8163023a048c4fe853f05be0f9424041638906104425e84bb13fa0f0c4fd80630802097c4c0404b865e058c02586f503ed16b63d3862509761eaa0fcc23703f10f361e285ad0799170e47289a51195153613d848c836312f42a640af93d621fa040c1b1060e0a2c14480af0101033e27080ce8b5b07c43d582d089db1fbc27688948b4701643a285ac8b2f23dc3f7894a83c7078c427458f909e15744544583899e0c522c0c4650899155e37488348aab0acc4d9454d8976018a040c2d7048606ba027c081035e013a2a4ca2711c9151e31d89908a7b189431184bb0acd14ee52b884e862b0c5447e404d8c76013229cc89510fe0ca447e848d11ed05b6240816d022504965368a0f024a120a1e7c895096e114412983cf09db141443f44df89be23f2275c8e511fa232c26fca0711ed13362a988a8890b0c1c08343f1912a1c0c4724315929623da086c5df0bc215dc23b810d02160c52115c57907e2084a106c25f038a180410681cb04550836122820c81cb039400a4277910605e62ac888e825b117c13b400184d20002078c4d501e100460bc801080431d5c010405d80ba04b2233c4670999006e233801a8253119c094409388ce024a089c4850225120624081128907120c08941238246044a25ac4b5022512e625c8112897b12f4089447f88fe044a08cc1190225047608e81128243048408944b7896e044a25dc4bb022513462768112896713ac08944b18966044a257c4b1022512b62578112877f12b408943bd877a044a1d9c3b302250ee61df811287530ee4089413989a22282000c0010271004626f801084ef18e413b402b889200aa1b3c4250751093e012836681bf262c06f41b1860e093a014c0290361076615781d8890f27dc472446d939623da22bc7ff109d0d1e21d829b111e0d1c21dc8570ab2218a208c48702250d1e14d898485e7240447b80a38aae22a202dc8e5120622ec24f87b311961fbc236850510fe016c08980bd05e6028c1e280c711ee1e2c0bec7550bba062205ec423093e186c3f587750ede060c0be87010e161c7c21f84570822177401a40a3868a255c4b7899480b7108c24f85730bde1d54319805b040e1dbc39183470c35016e24f850510fe18cc19281970ba200642ee878b06a6028c02d868111de02f42d7861b004210ea295c6130aa20a6c430446d85ea11b2294c10b018d00862c680210b1514860b1874a87ff0e5c21587e087e3043416441af835e0fc20fcc3ff03f1146e442848b111512962068014871b237c49988b486a70264205422b84be08aa0d4c2db0f560d4c1e28181018d00ae228802b071614f437b40b785e20a6c4e786130ee2129425189790b4206a408b8755065602da1a6c5af0423162c1c685fe81c329143d5408f8652023c1a68697022e084407040cf856203d406786d889f30ca427c85048a2f18a416d87e289b318a41f5c2d1040218420dbc26b036d02de05b84d9034502de3af8955016e18ba11dc23b05ed0f662c5838d0c050f0618b89a8833f067c1f54337856225a405784f080a3098c4c74021840a08040288015076a0f0401042b98006252213fc3370d7508e613182b906b905764af83d880131be4004412f84760faa089c51711b1027e16e82670dca1b8c36386d504fe0b14403823902ba027c09781128a2f234c2ac889c89ff22f445d89cf110913a6226844b01a20e2c51944e187161d6226bc2950bea0aa640c82a88927134427e44638f76118a1d4c3a9092611ca209c7670e52104a265c2ad083e1074413881288f7098c4d0435b86b617ec1af446d83021faa1d5c4a3075510e610880c6885f0bc43ba89c50c3210bc24d836c885f) (q (ReplayFast.packedGroup 6 0x60c24484b70c22134c4d484fd109e1c9c021869101f2279c31980b510fe0c94030401b8036184418b89a9109e112452c401b912a13ac0b5801b060e21fc44a807d13d5013e07a83070b960e2c14384508037029403e80af11de24042e7801b0ac2213a00dc2af07821db40e0828b00f60f24027801b047102964808a19014905ae30584ea827f079443f4129875205b2067c64502a9017e067805f0552072409f84c9008e11940ec815c80bf04fc26481c900be0a540b780d3090a041c0e681c108a20f6c1c380e70166051c07f81e7052605ac111812909e612020e6c13f019e13842b241c9864e182c06782a9039207342a741c9852a033c15481c90c16011c4ff81eb03b607720e4c60b019e0a540838289055207340e482a71062157c41541c99126157c446413f819e0a5407a810705160a2406a806303920aa207bc0d50b51033e44a80f7019e20cc151884f0a1a073450c80d50e8203d207bc8cb112a0a5407b819712ce0c94194887f060e0b4c1458289027e087c29283ee81ef225414a84b7045a035406988330546213c07b860b120208e443f816d065224ac47e8525075203d211cc0d5096e0c1c18183750c4e01ec03183df070e141c24040f781a612dc232876b04a605b4089830301ee1d6a116c4b7052a0a2c2268451060e03d412983e70902188c28483ce82c3058439c422b810a01e4089848307b6141a042c44d08a214241ed848080e323dc03888950bae172431c8a490bb612bc43f831f09ba232a038c63911ee15cc45480850bae25ac2e4855311de1a240384085915202142e083b100a20a42051c0a3120108a6293825e844b26dc16388728417254c25b820b044a159c3198631099e12041d485d4844b18cc4a984b7099e13542408483044a12843f94225896e149411e813f041b094c228420b896e19144a881e18c46189c114848109060f744f941d7877a120203dc7b900f5075608e81c70cb2048a0e3c3b90b1506e6100884704fe11fc4a341b5877a09fa0bdc3bd00ba05ea0d5c58b0b6a0ea403140eb89ea285407541a58c5e103c27d41918bee064417f835a82f70bec1de84b3090104f608e8112826b0a7c22b4119873206aa008c01105e504363d582d28217122418984ae814b22a42b6884e80e701cc29383fb07ee0e7c2c480a5034a0b8c1948037054607841a740f384b21802008c583007e004404488f707de163c2ca889513d621fc4658a1501da27f40cb848081db232c0cb80eb8246120a014c07f1151004627580290bae18e4008841d0b2a08942ca84eb005223dc2eb86390d1222a426688ef00e30834148402989d60fbc01488fd007e004447b88a91206167c2d083ed112a1ecc45d80490e1601c4465807f89ba2502038c7b311fa00fc44a801107da240c2d0859f11ee22ec024870109120fbc4938a2f09d613dc25682fb00e2240c44a87b310d218bc318832b065a0a0c0c481d706d901c624481cf0a8620344658377016a108c221406f856206d2024c7750a9900a603f83be802301c400880291206232c45d8489007e225427588fd009212b417d806f138a186c359886905b621fc0e78997101a0a2447a80a880df00fc44a88fd1206012418a84e509ce1dd438085390f66265c0548121002a08b40fe8189067e0db418281d710d1012621187b309ba012417a836d0bba03ca024c4dd032e186c2ab876e805314cc45d88cb0846122401f88950bde13ac47e87b30c2a18e425785d7098e083c43f84dd0652182c43482dd04ce042c07583670afa1c5c36d82c4802301c445d88cb0846122401f889509d623f43d98a2f11de01bc25785d70b36167426e80eb059a21fc194826704de09b431b85790bc2177c08687130e2e1c0436d8011059208ac294401188460b8409a812b0052068c341844300220122075c67b0e2611d423981090aee18dc1928329015221fa044c8f7010b1334477407189d60efc1f7807e807f13ac0dc88bb007e1e7c13084c1145e130c2ca80eb044e14da01fc1b9117602242758595041604f401f833b104e0d541ab841d11b6200c517840906f6046201fc4eb027a18fc2ca803f07620754315403f80e213ac09e818f0c7e082c43f88cb007e005412d835d02f60ab4434403f919601c42758a2f027a063c0dc88bb011218fc2b5820b10fe02140bd8869055a1fe411c86f1007e071c076829280e31654275813d0c7e0d6430488fd09d623dc293841d00e104f604484eb0c7e082c47e85950a32107409e863f0a321074413841f06c2096c08c41b9811213ac31f8437037209741388519083a209c1af82b5088109c60dc859509d618fc12e8089041621fc138833b06ae219a138c43704e221a4265893884e3065441981770c7e18ac481843700061a3c138851508c6213c21a88a884e30654419819302ee18fc20f88a900c610d41308931109d03ae31f8609080a143c075425d837213ac2ca88a911ee09c412e42fb895a12c40314271883a143c41389450521097647b863f0c12098c1484257808e09740314219808e235443341d5883e0d6430441b98b2a13ac0dc88f70c7e1014131858e837323f409ec0710a4e23da038c8cb00e2108c09e407183720c44517807103c506e645d81b910fe13ac465882710d20754260817a83ab21a445d81b910fe165427588cb104e07541d8817a83ab) (ReplayFast.packedGroup 6 0x1f7c384802900f101c603d88fd001e01c447b88a90aa607fc477407b801e035c022827d001e035c34480e1008a182c2b985ef015a1d7c3b486c50daa197c03c84e301ca1c5404c81a30d6e033c194807b04ce0b742f889d2819f109449f860b0c7221dc429874900ee007c06740e591a221e443182550c6208cc4dd40e1808a000404940d784ee003c31c85a50b821a2406b80e1068e184a070c7690cbe27a419489eb0ba21174125860081af182c00740d5884a125c33440d1891a2312067c4890bae042c21e820f06fa093a056c6130a5611b2055c08f069d01162d88639125a188c02285d6812722cc2b1889880f71e6c4304045844e011203cc639095e1d22033c12109a2120a030c689001d013e1838a188087108c318873b047500de0d38036803f109429a401b8a42179a007c51d05e5000600d88950002003c0214001801e006c472801f009e134c00085b700c1007e00784eb0037006c4418179003701e4033801b068e24dc00784871346279c43c886f003e21ca033c01b001e01e425b83470c261d7c36a80670a0a27a203cc0ad0156006c0078001068e01ec04985c109a601e42e08061824a01842e880e080f3184c3ae89a309a601e451388c71402229203cc6130ece1ca43ae89a309a61ea447988a3118a1d5409285df10ba01e409985dd0f0e068410782ef0c2218a43d5838b0fc602c613481b6815b003c24340ab8126000403d85c100360d1c25b862905b61eac1c58451016a27940d983788127006c21d407b801e0004322810f0b9a01ec194820b0da501ee43a887b10fa174c4f0862f096e133c0f04079830212442494067899e019c055891b09060ca44de40618c660c9426c404f896e0e0c32285b10c5203d43d5401d824613bc3384001803a0004007807b0161010607f888a803b007425b80010a9e003c00d85b10c520b6c083831b14260884113804f08a2112c05a846501f603f40f782030f1e21fc429834713c90076000800f09da003c00084b7019e11942a7801d08a2094c24084cf10c9007600d800f068e12dc067844701a216a443284b700ce246c13385168003010400084b70c220c24007801d064a0faa000c00f09d6010425b86110612083c244800f003610dc1a386130ebe1d9c092801d0d8a1bec394862d064a018407782d3021211d423b860f086610ac21883f91212216c44388c11136230c205885d000206ea030c347003a0c94092862d0c261d9c394875f0df6035421580f68083153c007801b00c216c431487ab061603d404980f5003a049419285d10c9202b403c844d08a2119412983e10b26081416780410166103407240798c92032403c40ad876e162a03cc465028a01e406b80ad089605d412983e10b26081402084a481eb0ea408980e383aa04840b44061801e1694275400f801e04b400780610b82038a058c895027e232a030c01b001e1a242608061112a232c43f83290162259c22882530281018600d800f01ea051c12981410036184c3ae875f0daa003c344828d02960554030863282ab13744438873106e0b7419489c308e208920a5c85b09ba26ba0a0c6890982006c08985f301c605042e4831a828f003c2608451098217cc3d180e281eb09dc153881a816301e44b382410c65003e00d80b1112a003c43f8901083227aa007c8cb1202130404488f70296262400740b18a9e13040a580f502aa051c34e862d016105562a78155098203d4087801b045608f434e84cf09060504519415581ea055442640f58a9e130407a814b88be13a207ac54f0982006c007814b0b6e08f418487ab06160e2c36e80f508a1052e2ea8197113615a4464400f8b9a1304007823d0c5200ac08e8416828f065c31887b5110d041e0a5814108a2094c08940f58706130428985110a1218a418587ab00f2111c05683430e0e0ed400a80d3868205d2058c72d12ce24f44624085853609da027c2530b2100be0a58141020e1142015c483020e141a007c4c10f5608ac1ee800f049a044a00dc01b04ee00ac07a84c9005e034c027830702de02142de820d03090216015816b060e02c400e808501ff0ca443a40b1805e0ac40b7816b005603d426480d3009e0c64183845104a6041c2408147016213bc0b980ff0526079c01d41298652037648d886480bf205c432402f82d600ac07a84c9078a0c1c00d805f08ca05740ce81290c261d744d180a50ae600bc441881f111621b444380ab003a0cbc21581570e3e04cc06f402f8eba268c3af86fb003a03740928329005e0ff45188872825313240678129089905ae305802b01ea1324027854e81bb20940f2881c805f0cb41958329034621cc379802f01ba0af20aac80906521bb2067c0cf089904960cb862f09a62302083c11314da120a07cc75f0ece1bec39480d50856007426e839281ef0e1423a40d59182134c0cc40cf82da049422540af913e158c46e402b80561844224801b13521592052c487010b134c432407b803a018645f8563124500ae3148627020e00ac2c080f70c8900ae314802b0c16153a015c8a7005500764a989671181006e44a801b02aa007418380f50c420554021828d1196240447b8989075205b404240438b8621fa00ec01b112a017c02180cf098218a4292823d0b7e16f406a828f05160abc0e9801d071d010e454810710660a342d888e50c52)))) (q (q (ReplayFast.packedGroup 6 0x22aa02bc001112e1edc44088af04ce0b744f5850512ea027c4dd897706a208cc18786bf04a2014c02b82170d4a023a00dc9a3085613740cb871f0e76177400d4081823e0052037c9a3085601bc0b0896680f7064c007406f80de084c0cb40778c7e0ad40ca845f0fd20f0c213801480e3096c00a406f934610ac4b381970e760e5411f801a80db066c3af40658002239448187ef017a232a02ec49f04ea09cc4c18a04809b0be425480c302b1011617c84a9018601b2013c11d0b76038a007c2ff00890006000802708a6003a003c00706c1003e007806e804f00040328027055a0132007c00f0ac9013602e80010c7601c4382804d029a0fa4233405d80020c4431d82bb0ea20522013c07b00ca009c02e8869000218ec2e0807710fe099c04088fd045223da03dc065004e000431d85c100ee003c3cb8065004e020c04080010c76170403b805d001e01ea041c00f0fc90206000863b001e24b43a481f30acd01ee186898d13c101de5148000804f0004032863b00ee0cd4013407780de003c10187da80df23bc007853a80cb1474402800f81ae0194000800f01ae170433e8263000218ec2e0840507c50196229800080bf063c19e836280bb000431d853d0b9216a40d889b0808b09fc1b04035826e0232019c1b9077a0172014c4db05ed007e0eb848302420052006c66d0b0d00060008029008a00d402f800d0066225447288bb003e23bc26989e710fe16c431786330ba20c94522806e803f21a447287b30ae617bc03b8249057e122c21284d309c6177431980650dc61c9405f84fd09f605f41a580c500ae007c37e8087069206a2032c93f0f5e019203bc48b084a134c4fc86fd09c6154c1034065927e109421e837d00ee06f404040338002003401483470c26017c02280350b6215cc2f7803300ca134c4a9862f064a1744522806f0b720106245804080df00840864065801a0d1c309875d134600a400083d300521d8c02f4033868e184c2b985ef015e00cc442851b008100ce30989e70bde15cc0328092801b017c006802911ca2254124805f0002003445d84250052239424584d3060e021c37e8723087e0fc405a87c11065003602f8045006a16c42b985ef0052000401988851116146c02086130c2e2234006853f09ae1d6c1f2806e8083134c212875f0eba1d9c209893f0df6081c394804f087a11cc2ee809906d20e92019c041054a017c01a8573008a17bc0148001013a00cc422899f00f500ce4f3848b09a6109427189530bba18bc041834900360fe401940658916134c212875d0826019204ec83f133e024a020c05f008a00d42d885730bde00a400086130eba138c0538425013a00040148045006a16c402f8613014e0104056800c8083000402f80290c261d7c49f8045006a16c40538929084a138c3b4865f0daa237400f80ad10ea010431989eb073a122424b846b0c520b6c1a782c9061e10e2056c05f084a00a43098045006a16c4183875b0912195c05a828b056203e2053c75f0df622c44a989e7064a21c43ad8969091204244cc88ac813b134c245820713ce020a032c083040d017e01a80450002019402f8a1e80f304542794065811209f4022803500be01941948079117d0196032807b12e215444614065808a00d402f802910f21fd4282405f8b62038c02f84bb01e9017e1a187ab05a60b5c1a08201002a018c1de84bd0279013e24e8380806b00d447e80290b2d00d6014804f014a00d2027c2bf006a017c0278065112223cc041c48b09a6254c1a984e30d2e0204392875f09fa0d243094081884a24fc05640658916134c513862f0bba223c2ef84e3019e068c30980830d2e1d7c0888064809f017c01a80d70052238421088df0a4e00a444587a1084a123427180990e2a0c940d081a3009e0d1c42f86130ebe24fc33a874f01aa0f340588117075a161410a8588809f00a402780e480bf00d401480011162250c4f04035805200d44678029006a238400088b71122011406b85c1118e1354479805f068e2534291405f8eb6122425d891f00de20ba01ac035014e149c014805f111d00d605385270f5200a446f888f118a14b4297860d01b61fd4040834710c6184c2d381030ebe1d74362845b0e7a177406f81c3006a0bbc04e40e18406034641c855b10f1029e06d80d7008a00a400080d1068e0384053805e81c30ebc44540a78c261d7c49f80610eba268c07087fb0bba252c3178755118a0e3443185df06e6148c0538035034609a406082ea81c3133c3fa80e101ee156c42040f789aa03962ad884481a309dc040802900bf04a402f408181b6011406b85c100520004027875b091212f425d806f00c6020415481cf0c2613c419b875f016a0c9449f89ed01a103862e0816281b7000401488b1116a281c45640d78b4a0222067c48b084a18bc31984e30a0a177c1a4840b09fa1a5c39387250e0202b637d843f0222187203ec7550e1a03140538501030600d203dc029015d01e62a8887880e3171c3f381b0808b01ec317807b0c6200a403888e509a622540228645065201e443f407b80e2176203cc781097a12ec3d5866080e30114014864501b6241a030c9650f31011601486450a3a225447e807d11ee153c2a489eb10fe1e9c2d684bd082d00a6000800f00f622ec038804511de0184305886910fe23dc28f88cb0846) (q (ReplayFast.packedGroup 6 0xee00080d7007623dc454804b052100ee086800101ae015401d8057821210ea01dc03b0c7e015c1df8067002a096c03d8077066a18fc2fb8059083e0e2c122896d08a101663d6806303fa0cfa02bc3bf083a12cc3d884810bee0ecc20040558002012c06b400f84c6014431f87ad03ee17dc0c983c3001d013e3af800313d1012e1318051077e0acc02581950326095a025c63f0786209c1b1402d8b5e01c2014c065117500761b68499018d002624a84250c2601b432b400181ae00740048203005a000445d88e501be23dc1a2802910fe239406f849f11ee00c64ac834501021094269815b0c661774391803105ed00b600487e50bde035c299801d001200b4025805b0159012e02b88b0805b00243f28009015a007400480970c26035c3be80e1068a03c4462875f12aa127c30d82db127e041c38d802d087a156c298402d8b2a288a004c01d001200b4000c895000213aa016c8bb11ca037c47b80d7068a00b415f804b005323f401f83ef0a4e277431887770e7e161c4ac894b046e00a2025c8f7008316bc13188e501be127c46587ef08460afc1a28059034a0264391402d91ca037c24f88f710d2035c43f847d04ce0ba40bf87750eee05640d9873f01760c744ac899d11fa0fbc2938a27091a285c025400983be00742f780090082013c46f885f116202f43d0888b05e2184c4e787710ebe1d943b48979094e12a44aa86750e6e197c165871512ee015421088e10ff6149c1b5836d05da00b435683f7073e23ac2c44055817a22c442f888b139e1254309875d13461d7c36289550952129c24482f10ee21e8406b85330bde15cc01380690686025410d801f11820ccc1b98281099e11541348038809f17bc06b801d001214cc309875f0eba1d9c4d1872900ae016c06280db0e2a256449f80b501f203f407b8055128218bc027854b00f9016e30987670e521d7c4aa893f01ae14cc2f7849f0efa256c209861b017e087402d886310aa1cc438a82ed031201a433f83d507a210f422281830851016e3af8955083603c444340578c261da432f875f0d8a255442c80cf0f2a22d444281030fda28f44ac82f1016e1c543aa84a3031201a433f83f30436060c14240418082217c05e82b910e901060ef80410c261d7c4aa810f014a015c02d404183be15cc309875f12aa043c02d804100af28e402b405b819e000c4384009803a035c2f7834500b60afc51286130ebe1d943ae893f12aa1cdc4d180610012237c42f80bd11820ccc397839b08b6002c040842111c20dac3a780430256283405840818b5e0162005c93f092a27340054059866a0202004c01d00b62894309875f127e01843b3872912aa0d1406b85ef066a024c088849f0efa03c430d821d10b6231446382db05f20eac4a280590ab205dc0044093866a17bc2b985af0082020603c80270ba21f3431783a9012501e601389350b1a162c0d581c7040a0ef417f808080b70d1400e84870c26016c03c885901aa03c442d40798c261d744d182670572031405a80f9019e28ac02a405b90e2029c0788872803b035c00e88e511ee027c101887f0196038c465805b11962254472886901be0d3445485e90bd60e5c4cb8139004e24d403c40cb803a035c04f820310fe23dc47288cb0fde016c00cc5af0c5e0064319409f91ee239402380e311960276065805a808f098c47b88e51196281c4f188fd0ba216bc1ec401d808e007410180d701a21f9404e8a1b0222027c3d48863016e23ca04ec0e3069a17442f5862f0c62133c2698325003e027401386c8808f007410187e501ae27a4023809f01bb228c2b78848813f156c2cc40478b5e011c04f809d006612e403140ad818a156c056404789a616bc4a9862f0033006419285d10b6a00840e8865b05fe0b4a00ec0d7008e038c00e885f10b6278c2e8834d08b9007602380e301ae00740658110803b184c3af8955008e038c06b800301ba038c06588431436121c19289c512221224247859501d6285427a801c819716bc0b885410422285427a838b039605a403180cb0229037640a80dd0ba20d32088c0c501f2252c072410f90aa217c06a8853122613e440740478876011c086c0c501071564041404781ae0424059810b066a0acc131804708ca07b446a87c7035a06bc086838b07121eb416f811b05a9043622785f70a7d02ce19a82b30322285427a80e7019202cc29f811b07160b7a085c5af02e2285427a838b05be046c3e64109857227a2047c3bf011d041e19a82d0800f18fc3cf826105fa001a03cc09d004e03fc05482d300c6053c00f811307720ef403c405b940e23f2000c00100b5040e00084fe81ff00040b240fd80020b0207dc00102a503e600087f681ef00043c240f580021eda072c00111fd038e000864281bf000448140db8002225a06ac00110d5033e00088bc818b000447c40bd8002239a05ac001119902be0008322815b000442840a780022202029c955138a24441eb80030df61b143ae876912f2268c32f82cb0f161cf438a81a303121bcc38787110d3e16ac0298503043612ac0c38a410579021e31f8086813f009c04f81b50225027e04e80270f5a0b4a04ec4b50b6603d204cc48f02b5024e2678410811f019c0138483099e12cc319842d0029021e4018371083e08143d682d080e318fc0b485ff0c02107403840838002) (ReplayFast.packedGroup 6 0x1c45d849f012201044b8878b04f2030c43f8331065e02343f540098876000415080090b4a000409a82a1068e004c00a8a25090e043402e800f0f52231445187f511e602e41d089e30e6a15d41e5401580020a541a381350b4a0a840098461002a16bc131833507b205a4074818b056e04140f38540802b16940008347054204d400b8013868a02cc003810d090e27a400187090e4a0c7400788c511461fd447989e30bba177c0d0868b082a0e8c4f780350a01003e2ac86e11135001e05982630b5e05c427a8541142a0e2c07380c903960b7c1728209022a05a41fa80068013001441640078b5e05a430140058ab22082000c0050002035c007800701be21a447b8009112a255c00685af119613742158013117612540cb86870ba21dbc2c586e90f95004e44a80df10d2232c21584dd0b5e255c15f88a9002a006c41980130f16259c384832b0d8a1bec365819703f61744045401b8682117c0c680e9020203fc4d68020802b232c454842b09ba16bc01f82bf003a05a400a879f0eae162c1f683a70776101c04d80ed0026259c2f287090df607ea006c8f70f66037c47e801107de149c48887770e7e280c050858509c6252c2468237075a11a40d080b108dd002600388f710d2037c00780050002035c46584dd001222ec24a88a901220304419800d0521002600388f7001e000406b88a9001222a447b802f052100261238290800f001400084f701ae14cc2f78007021a10ec00d80090c26273c3af8495003e00da00dc5ef04ee0bc401287a9118a228c30989cf0ee21d7424d801b00de0db2012c277086e13dc29985ef003f184c4bc898b0e2a10bc01987a480131e340048884803b05a42da40078876003c00280010bde043400f86130ebe1d744d18007006e007400987910016226200ec799005622b2003c10d01ae091c309875f12aa24743ae85ef1316007419c8247031e18fc2d78019000e009c4e8401f800a009400f40378f5222d400588c4803f007c0864025800a0434007800101ae00bc06b85ef0c261d7c3ae8955123a262c012801d907a231445188f300de0dac00e40258b5e05a400c80250b6a162c267879f076a1002017c63f00a2042c13187ad006e130c0c989bf005d00de02885f700c6072c0f4402f84c6014431f801505be107420187b0805724fc0cd8458804f107c2fc80210f9900960b4863f002a09fc12d807b0bee021a00fc5ef144a125421286130cae1d7c012819a801f00ac43f800510d222a41b780de801b18fc02887ad08f5001600080d7000a003415f801f01be21a447b88bb001e2254465802311fa00441f7852712221dd43bb89b90e7e09a4501873d0f1618c40fc81f1064a083c16882d9023a02ba011c5af004e05ec01f8997002a02a417d8066801f007c47b800d0002035c017800f0b1d007e21d800d057e001400080d70046007c01b87a9018a23cc44788b5118a0bc41cd86130ee21d7c3ae89790b42255422d827b059500de01d80f501b6033c05a80e50c261e2c293876506e61cdc134826b0e2a1cf401c80750ab60e7c3588036807713dc29985ef008a010c30982f10ebe1d943ae876912f224fc4aa86c50cea1cdc32f80610e5e24444e2871512ee0f5c01d85db06d6252c155836d009204c40a1855b0d5e1ad436086a300e6061c118403b918e01a401d845b07e603bc0a840438f1a221c448839b0c26149c2ed878b0ebe1d943ae837312aa1cdc4d1826904d61cbc1b58043018e04641cf404589ee17bc3ca8885115a22dc30982f10ebe1da44aa865f122227141b5878b0e2a1cf41eb8075037e1b0409b855b046100ee41780690436033200fc023001a000406b85af02f600fc00a801f018a223c4e7848900cd007e00080d7001a008c00280830b5e05ec01f80270ae614cc02286130076007a022c4f70bde1e5444288ad0066184a01fc5eb0585007e0bd801509a2007a01dc343002a13440c680e901a5007e3af893f12aa00ec4e28489003d00ee443881f00d6258a019c0530ebd008e006800101ae00bc00780dd01ae00040068023005f16bc0bd827f00f205a403384ad00660bea011c83d001f014400787ad096217dc1ff400d800a000427b802b01be1ecc43488f7117621fc13380030e121ccc01788a91196108c1cb8395008a008c47e803f07de149c1cf800d0cf208d40fa86fd05ce0dfc08b402d8c7e098c016402381ae16bc434863f004618c42e886e70b1a162c38d82650a89008e31f8023109e098c159802d80be00b2017c0df00061b8c17482670f66225402680d9065227ac4bb835112ea17940a8402b80ae043200bc5af11e205c2002c0010076001406f886911ee22a444a8957002e023c46588fd00220e5c30c87750ef61b1c37f865f073e15744bb878b045e067a00bc0df112a035c43487b310fe099c1948167036627ac4ce83ee800b00ec00080d7009e043421d808f0056184c3b386930ebe25541df843709ee00144c5883d114623cc4168849111e0dac4e2891107ae06fc09d8918800b001409381c5002d00ae1df8067011e00ac2fb811d005e120c2598243002900ae1df806701d6285427a84cf0966048c317801500561744079404f8076184c3af876912aa1b5432f804f0f12035442a885310b6244c40786190e7a0ca41e383d70e8e02aa027c04f0219012e0028a15024d))) (q (ReplayFast.packedGroup 3 0xc47e80110a4e24443ba870b0dfe26e40af839f04d204bc2464003917622a4001870900fe008c00b40038f66037c2f780030016008c43f400d802600341df804a802716bc27a8a150a8203240e587be80130014003800903c5003e04480058876001c00082a1026a0214004882d00020a8409a8085000a002631f82630f7611ec0ca803d104d001e000800910d2001c419829d0532213c44a804701ad001e00488cb11ca23dc43480df0002035c0038297112a255c071884f013a00a2003c0d700121fbc46588e511ee21a400088a9000e080c26f887f01be006445d849f0061001e47b88e509be0d1407788e501be) (q (ReplayFast.packedGroup 2 0x35c47b88a905220e440004003800216941c8883d01b9000600188f70002028a001c51d0003000414a8007000a21a40018833053a0a64427889504c618fc007802d00a2086431f85f701f6064c413803d06c9000e00288cb11ee21a406f80070002002414b889512ae213c00788a9072e003445d84230f16) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2445303 : (runProg 6 (evenMask 217) (s2445303,get4 s2445303 0) p2445303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h52 h58 h59 h61 h63 h64 h91 h100 h122 h123 h127 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2445303 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3999,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1039,(R u71 Z1988 71),(R Z2907 u116 116)⟩,⟨⟨(R u71 Z311 71),Z4088,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1293 u58 58),(R (R Z2323 u105 105) u125 125),Z3413⟩,⟨⟨Z575,(R Z4162 u124 124),Z575,Z575⟩,Z1511,(R (R Z2460 u44 44) u64 64),Z3710⟩,⟨Z755,Z1707,Z2712,Z3901⟩⟩,⟨⟨⟨Z35,(R Z4020 u100 100),Z35,Z35⟩,(R u70 Z1091 70),(R Z2059 u100 100),Z3200⟩,⟨⟨(R u1 Z376 1),(R Z4106 u100 100),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1391,Z2342,Z3470⟩,⟨Z622,Z1532,(R u57 Z2493 57),Z3757⟩,⟨(R u1 Z798 1),(R u52 Z1802 52),Z2762,Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4038 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1139 71),(R (R Z2141 u44 44) u58 58),(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z437,(R Z4124 u107 107),Z437,Z437⟩,Z1430,Z2367,Z3550⟩,⟨(R u70 Z667 70),(R u91 Z1572 91),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3811⟩,⟨Z873,(R Z1900 u69 69),Z2790,Z3947⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4056,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1204,(R (R (R Z2270 u100 100) u107 107) u124 124),Z3341⟩,⟨⟨(R Z495 u27 27),Z4142,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1484,(R u63 Z2396 63),Z3613⟩,⟨(R u7 Z706 7),Z1637,(R u52 Z2660 52),Z3860⟩,⟨(R u52 Z958 52),(R u70 Z1944 70),(R u63 Z2821 63),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4003 u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1051 u69 69),(R u71 Z2000 71),(R Z2911 u116 116)⟩,⟨⟨Z315,Z4093,Z315,Z315⟩,(R (R Z1317 u89 89) u122 122),Z2329,Z3424⟩,⟨Z580,Z1516,Z2467,Z3718⟩,⟨Z763,Z1727,(R Z2726 u61 61),Z3907⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4024,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1103 70),(R u57 Z2074 57),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u1 Z383 1),(R (R Z4110 u100 100) u124 124),(R u1 Z383 1),(R u1 Z383 1)⟩,Z1395,Z2348,Z3491⟩,⟨(R Z630 u69 69),(R u63 Z1538 63),(R u57 Z2502 57),Z3762⟩,⟨(R u1 Z808 1),Z1860,Z2771,(R Z3927 u115 115)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4042 u115 115),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u71 Z1156 71),Z2161,Z3318⟩,⟨⟨Z451,(R Z4128 u107 107),Z451,Z451⟩,(R Z1452 u61 61),Z2372,Z3569⟩,⟨(R u70 Z674 70),Z1593,(R u52 Z2600 52),Z3824⟩,⟨Z882,(R u6 Z1912 6),Z2794,Z3957⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4060 u124 124),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1225 57),Z2278,Z3373⟩,⟨⟨(R u91 Z506 91),(R Z4147 u115 115),(R u91 Z506 91),(R u91 Z506 91)⟩,Z1488,Z2404,Z3620⟩,⟨(R u71 Z723 71),(R u1 Z1647 1),(R u52 Z2664 52),Z3864⟩,⟨(R Z1000 u116 116),(R u70 Z1951 70),Z2835,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4009 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1060 6),Z2016,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4097,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u123 (R u91 Z1358 91) 123),Z2333,Z3434⟩,⟨(R Z601 u5 5),Z1520,Z2478,Z3735⟩,⟨Z777,Z1747,(R (R Z2751 u113 113) u125 125),(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4028,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1118 7),(R u57 Z2081 57),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u65 Z405 65),Z4115,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u91 Z1404 91),Z2358,Z3505⟩,⟨(R u6 Z642 6),(R u63 Z1550 63),Z2511,Z3776⟩,⟨(R u65 Z830 65),(R Z1875 u5 5),Z2781,Z3932⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4046,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1184,(R (R Z2168 u105 105) u122 122),Z3323⟩,⟨⟨Z460,Z4133,Z460,Z460⟩,(R (R Z1476 u89 89) u125 125),Z2383,Z3585⟩,⟨Z686,(R Z1610 u64 64),(R u52 Z2649 52),Z3833⟩,⟨Z892,(R u6 Z1921 6),Z2806,Z3965⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4079,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1269,Z2289,Z3380⟩,⟨⟨Z528,Z4151,Z528,Z528⟩,Z1494,(R (R Z2431 u107 107) u127 127),Z3654⟩,⟨(R u71 Z730 71),(R u1 Z1659 1),(R u52 Z2668 52),Z3874⟩,⟨Z1004,(R u7 Z1965 7),(R u52 Z2865 52),(R Z3991 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4015,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1073 6),Z2028,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4102 u100 100),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1387,Z2337,Z3445⟩,⟨Z610,Z1526,Z2485,Z3742⟩,⟨Z789,Z1760,Z2758,(R Z3919 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4034,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1126 7),Z2124,Z3304⟩,⟨⟨Z425,Z4119,Z425,Z425⟩,Z1412,Z2362,Z3521⟩,⟨(R u6 Z650 6),Z1563,Z2548,Z3799⟩,⟨Z856,Z1886,Z2785,Z3936⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4052,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1196,(R (R Z2194 u44 44) u59 59),Z3333⟩,⟨⟨Z469,(R Z4137 u124 124),Z469,Z469⟩,(R (R Z1480 u89 89) u125 125),(R u63 Z2390 63),Z3595⟩,⟨(R u7 Z697 7),Z1627,(R u52 Z2655 52),Z3840⟩,⟨(R u91 Z926 91),(R u70 Z1935 70),(R u63 Z2815 63),(R Z3973 u124 124)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4084 u115 115),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1281,(R Z2301 u61 61),Z3386⟩,⟨⟨(R Z553 u44 44),(R Z4156 u115 115),(R Z553 u44 44),(R Z553 u44 44)⟩,Z1500,Z2439,Z3696⟩,⟨Z745,Z1695,Z2704,Z3878⟩,⟨(R Z1025 u5 5),(R u7 Z1974 7),Z2895,(R Z3995 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4000,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1043,(R u71 Z1993 71),(R Z2908 u116 116)⟩,⟨⟨(R u71 Z312 71),(R Z4090 u100 100),(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1294 u58 58),(R (R Z2325 u105 105) u125 125),Z3415⟩,⟨⟨Z576,(R Z4165 u124 124),Z576,Z576⟩,Z1512,(R (R Z2461 u44 44) u64 64),Z3713⟩,⟨Z758,Z1710,Z2713,Z3904⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4021,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1093 70),(R u57 Z2067 57),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u1 Z377 1),(R (R Z4107 u100 100) u115 115),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1392,Z2343,Z3472⟩,⟨Z625,Z1533,(R u57 Z2496 57),Z3758⟩,⟨(R u1 Z802 1),(R u52 Z1805 52),Z2764,Z3924⟩⟩,⟨⟨⟨Z161,Z4039,Z161,Z161⟩,(R u71 Z1150 71),(R Z2142 u58 58),(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z440,(R Z4125 u107 107),Z440,Z440⟩,Z1431,Z2368,Z3563⟩,⟨(R u70 Z668 70),(R Z1584 u127 127),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3816⟩,⟨Z875,(R Z1901 u69 69),Z2791,Z3953⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4057 u115 115),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1207,(R (R (R Z2273 u100 100) u107 107) u124 124),Z3351⟩,⟨⟨(R Z500 u27 27),Z4143,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1485,(R u63 Z2398 63),Z3615⟩,⟨Z709,Z1638,(R u52 Z2661 52),Z3861⟩,⟨(R u52 Z964 52),(R u70 Z1947 70),(R u63 Z2823 63),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4004 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1053 u69 69),(R u71 Z2004 71),(R u57 Z2926 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4094,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1318 u89 89) u122 122),Z2330,Z3425⟩,⟨Z590,Z1517,Z2470,Z3719⟩,⟨Z771,Z1736,(R (R Z2747 u113 113) u125 125),Z3908⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4025,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1105,(R u57 Z2076 57),(R Z3210 u122 122)⟩,⟨⟨(R u1 Z386 1),(R Z4111 u100 100),(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1400 u27 27),Z2351,Z3495⟩,⟨Z633,(R u63 Z1543 63),(R u57 Z2503 57),Z3763⟩,⟨(R u1 Z811 1),Z1866,Z2776,(R Z3928 u115 115)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4043,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1163,(R (R Z2164 u105 105) u122 122),Z3319⟩,⟨⟨Z454,(R (R Z4129 u107 107) u124 124),Z454,Z454⟩,(R Z1453 u61 61),Z2374,Z3570⟩,⟨(R u70 Z676 70),Z1595,Z2606,Z3825⟩,⟨Z884,(R u6 Z1914 6),Z2796,(R Z3959 u107 107)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4061,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u57 Z1226 57),Z2280,Z3375⟩,⟨⟨(R u91 Z512 91),Z4148,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1490,Z2410,Z3625⟩,⟨(R u71 Z726 71),(R u1 Z1650 1),(R u52 Z2665 52),Z3866⟩,⟨(R Z1001 u116 116),Z1952,Z2836,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4010 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1063 6),Z2019,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4098,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u91 (R Z1369 u89 89) 91),Z2334,Z3437⟩,⟨(R Z602 u5 5),Z1522,Z2480,Z3737⟩,⟨Z781,Z1748,(R (R Z2752 u113 113) u125 125),(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4029 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1120 7),(R u57 Z2083 57),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4116,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u91 Z1406 91),Z2359,Z3512⟩,⟨(R u6 Z644 6),(R Z1555 u27 27),Z2541,Z3786⟩,⟨Z845,Z1880,Z2782,(R Z3933 u124 124)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4049,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1186,(R Z2169 u122 122),Z3325⟩,⟨⟨Z463,(R Z4134 u115 115),Z463,Z463⟩,(R (R Z1477 u89 89) u125 125),(R u63 Z2385 63),Z3589⟩,⟨(R u7 Z691 7),(R Z1613 u64 64),(R u52 Z2650 52),Z3835⟩,⟨Z894,(R u6 Z1923 6),(R u63 Z2808 63),(R Z3967 u115 115)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z4080 u107 107),(R u7 Z297 7),(R u7 Z297 7)⟩,Z1270,(R Z2297 u61 61),Z3382⟩,⟨⟨(R Z550 u44 44),(R Z4153 u115 115),(R Z550 u44 44),(R Z550 u44 44)⟩,Z1496,(R (R Z2433 u107 107) u127 127),Z3663⟩,⟨(R u71 Z732 71),Z1661,Z2700,Z3875⟩,⟨Z1009,(R u7 Z1967 7),(R Z2883 u64 64),(R Z3992 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4016,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1076 6),Z2034,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z368,(R (R Z4103 u100 100) u107 107),Z368,Z368⟩,Z1388,Z2339,Z3446⟩,⟨Z612,Z1528,Z2486,Z3743⟩,⟨Z791,Z1763,Z2759,(R Z3920 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4035,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1127 7),Z2126,Z3305⟩,⟨⟨Z431,(R Z4120 u124 124),Z431,Z431⟩,Z1413,Z2363,Z3522⟩,⟨(R u6 Z651 6),(R u91 Z1565 91),(R Z2566 u58 58),Z3801⟩,⟨Z860,Z1890,Z2786,Z3940⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4053 u107 107),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1198,(R (R Z2195 u44 44) u59 59),Z3335⟩,⟨⟨Z474,Z4138,Z474,Z474⟩,Z1481,(R u63 Z2392 63),Z3596⟩,⟨(R u7 Z700 7),Z1634,(R u52 Z2656 52),Z3854⟩,⟨(R u91 Z929 91),(R u70 Z1938 70),(R u63 Z2817 63),(R Z3974 u124 124)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4085,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1286,(R Z2302 u61 61),Z3388⟩,⟨⟨Z568,Z4158,Z568,Z568⟩,Z1508,(R (R Z2456 u44 44) u64 64),Z3701⟩,⟨Z746,Z1698,Z2706,Z3879⟩,⟨(R Z1027 u5 5),(R u7 Z1976 7),Z2900,(R Z3996 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4001,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1045,(R u71 Z1994 71),Z2909⟩,⟨⟨(R u71 Z313 71),Z4091,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1295 u58 58),(R (R Z2327 u105 105) u125 125),Z3417⟩,⟨Z578,Z1513,Z2462,Z3715⟩,⟨Z760,Z1716,(R Z2721 u61 61),Z3905⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4022 u107 107),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1097 70),(R u57 Z2070 57),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u1 Z379 1),(R Z4108 u100 100),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1393,Z2345,Z3488⟩,⟨(R Z627 u69 69),Z1534,(R u57 Z2497 57),Z3759⟩,⟨(R u1 Z804 1),(R Z1821 u44 44),Z2767,Z3925⟩⟩,⟨⟨⟨Z163,Z4040,Z163,Z163⟩,(R u71 Z1152 71),(R (R Z2143 u44 44) u58 58),(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z442,(R (R Z4126 u107 107) u115 115),Z442,Z442⟩,(R Z1450 u61 61),Z2369,Z3564⟩,⟨(R u70 Z670 70),Z1587,(R (R Z2592 u113 113) u122 122),Z3817⟩,⟨Z878,Z1905,Z2792,(R Z3955 u100 100)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4058,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1213,(R (R (R Z2274 u100 100) u107 107) u124 124),Z3353⟩,⟨⟨Z501,(R Z4144 u124 124),Z501,Z501⟩,Z1486,(R u63 Z2399 63),Z3616⟩,⟨(R u71 Z714 71),Z1639,(R u52 Z2662 52),Z3862⟩,⟨Z972,(R u70 Z1949 70),(R u63 Z2824 63),Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4006,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1056 u69 69),Z2005,(R u57 Z2927 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4095,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1319 u89 89) u122 122),Z2331,Z3427⟩,⟨Z596,Z1518,Z2474,Z3722⟩,⟨Z772,(R Z1741 u100 100),(R (R Z2748 u113 113) u125 125),Z3913⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4026 u115 115),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1110,(R u57 Z2078 57),(R u63 Z3231 63)⟩,⟨⟨(R u65 Z396 65),(R Z4113 u107 107),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u91 Z1402 91),Z2356,Z3498⟩,⟨(R u6 Z635 6),(R u63 Z1544 63),(R u57 Z2505 57),Z3769⟩,⟨(R u65 Z821 65),Z1869,Z2779,Z3929⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4044,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1168,(R (R Z2166 u105 105) u122 122),Z3320⟩,⟨⟨Z457,(R Z4130 u107 107),Z457,Z457⟩,(R Z1454 u61 61),Z2377,Z3582⟩,⟨(R u70 Z677 70),Z1601,(R Z2620 u59 59),Z3829⟩,⟨Z886,(R u6 Z1915 6),Z2797,Z3961⟩⟩,⟨⟨⟨(R u7 Z293 7),Z4077,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u57 Z1234 57),Z2283,Z3376⟩,⟨⟨(R Z522 u107 107),Z4149,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1491,Z2412,Z3641⟩,⟨(R u71 Z727 71),(R u1 Z1653 1),(R u52 Z2666 52),Z3868⟩,⟨(R Z1002 u116 116),Z1958,(R (R Z2858 u115 115) u127 127),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4011,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1067 6),Z2022,Z3158⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4099 u124 124),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1375,Z2335,Z3441⟩,⟨Z607,Z1523,Z2482,Z3739⟩,⟨Z784,Z1751,Z2753,Z3917⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4030,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1122 7),Z2086,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z421,(R Z4117 u115 115),Z421,Z421⟩,(R u91 Z1407 91),Z2360,Z3517⟩,⟨(R u6 Z647 6),(R u91 Z1561 91),(R u52 Z2544 52),Z3787⟩,⟨Z847,Z1881,Z2783,(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4050,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1187,(R (R Z2191 u44 44) u59 59),Z3328⟩,⟨⟨Z466,Z4135,Z466,Z466⟩,(R Z1478 u125 125),(R u63 Z2388 63),Z3591⟩,⟨(R u7 Z694 7),Z1616,(R u52 Z2652 52),Z3837⟩,⟨Z898,(R u6 Z1924 6),(R u63 Z2811 63),(R Z3968 u115 115)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4082,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1272,(R Z2299 u61 61),Z3384⟩,⟨⟨(R Z551 u44 44),(R Z4154 u115 115),(R Z551 u44 44),(R Z551 u44 44)⟩,Z1497,(R (R Z2434 u107 107) u127 127),Z3670⟩,⟨Z735,(R u65 Z1673 65),Z2701,Z3876⟩,⟨Z1013,(R u7 Z1968 7),Z2887,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4018,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1077 6),Z2045,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u1 Z370 1),(R Z4104 u100 100),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1389,Z2340,Z3467⟩,⟨Z616,Z1529,Z2487,Z3746⟩,⟨Z792,Z1769,Z2760,Z3921⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4036 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1129 7),(R (R Z2138 u44 44) u58 58),Z3306⟩,⟨⟨Z433,Z4121,Z433,Z433⟩,Z1418,Z2365,Z3524⟩,⟨(R u70 Z661 70),(R u91 Z1566 91),Z2586,Z3803⟩,⟨Z863,Z1892,Z2787,Z3943⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4054,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1200,(R Z2196 u59 59),Z3337⟩,⟨⟨Z478,Z4140,Z478,Z478⟩,Z1482,(R u63 Z2394 63),Z3606⟩,⟨(R u7 Z701 7),Z1635,(R u52 Z2657 52),Z3858⟩,⟨(R Z947 u115 115),(R u70 Z1940 70),Z2818,Z3975⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4086,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1291 u58 58),Z2306,Z3390⟩,⟨⟨Z569,(R Z4159 u124 124),Z569,Z569⟩,Z1509,(R (R Z2458 u44 44) u64 64),Z3707⟩,⟨Z749,Z1701,Z2707,Z3881⟩,⟨Z1032,(R u7 Z1977 7),Z2901,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4002,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1048,(R u71 Z1999 71),(R Z2910 u116 116)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4092 u107 107),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1312,(R (R Z2328 u105 105) u125 125),Z3422⟩,⟨Z579,Z1514,Z2464,Z3716⟩,⟨Z761,Z1724,(R Z2722 u61 61),Z3906⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4023,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1100 70),(R u57 Z2072 57),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u1 Z382 1),(R Z4109 u100 100),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1394,Z2346,Z3489⟩,⟨(R Z628 u69 69),Z1537,(R u57 Z2499 57),Z3760⟩,⟨(R u1 Z806 1),Z1852,Z2768,Z3926⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4041,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u71 Z1155 71),Z2158,Z3317⟩,⟨⟨Z443,(R Z4127 u107 107),Z443,Z443⟩,(R Z1451 u61 61),Z2371,Z3566⟩,⟨(R u70 Z673 70),Z1590,(R (R Z2593 u116 116) u122 122),Z3823⟩,⟨Z880,(R u6 Z1909 6),Z2793,(R Z3956 u100 100)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4059,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1223 57),Z2276,Z3372⟩,⟨⟨(R u91 Z503 91),Z4145,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1487,(R u63 Z2401 63),Z3619⟩,⟨(R u71 Z720 71),(R u1 Z1644 1),(R u52 Z2663 52),Z3863⟩,⟨Z980,(R u70 Z1950 70),Z2829,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4008,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1057,Z2011,(R u57 Z2928 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4096 u115 115),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1320 u89 89) u122 122),Z2332,Z3433⟩,⟨Z599,Z1519,Z2476,Z3733⟩,⟨Z775,(R Z1742 u100 100),(R Z2750 u125 125),Z3914⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4027,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1116 7),(R u57 Z2080 57),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u65 Z399 65),Z4114,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u91 Z1403 91),Z2357,Z3501⟩,⟨(R u6 Z638 6),(R u63 Z1549 63),(R u57 Z2506 57),Z3773⟩,⟨(R u65 Z824 65),(R Z1874 u5 5),Z2780,Z3930⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4045 u124 124),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1181,(R (R Z2167 u105 105) u122 122),Z3321⟩,⟨⟨Z459,Z4132,Z459,Z459⟩,Z1462,Z2382,Z3583⟩,⟨(R u70 Z679 70),(R Z1609 u64 64),(R u52 Z2648 52),Z3830⟩,⟨Z889,(R u6 Z1918 6),Z2802,Z3963⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z4078 u100 100),(R u7 Z294 7),(R u7 Z294 7)⟩,(R u57 Z1235 57),Z2287,Z3378⟩,⟨⟨Z527,(R Z4150 u124 124),Z527,Z527⟩,Z1492,(R (R Z2429 u107 107) u127 127),Z3645⟩,⟨(R u71 Z729 71),(R u1 Z1656 1),(R u52 Z2667 52),Z3873⟩,⟨(R Z1003 u116 116),(R u7 Z1962 7),Z2859,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4012,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1069 6),Z2025,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4100,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1386,Z2336,Z3443⟩,⟨Z609,Z1525,Z2484,Z3741⟩,⟨Z787,Z1754,Z2755,Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4032,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1124 7),Z2117,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨⟨Z424,Z4118,Z424,Z424⟩,(R u91 Z1409 91),Z2361,Z3519⟩,⟨(R u6 Z648 6),Z1562,Z2547,Z3789⟩,⟨Z854,Z1884,Z2784,Z3935⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4051 u100 100),(R u6 Z263 6),(R u6 Z263 6)⟩,Z1194,(R (R Z2193 u44 44) u59 59),Z3331⟩,⟨⟨Z468,Z4136,Z468,Z468⟩,(R (R Z1479 u89 89) u125 125),Z2389,Z3593⟩,⟨(R u7 Z695 7),Z1621,(R u52 Z2653 52),Z3839⟩,⟨(R Z919 u27 27),(R u6 Z1925 6),(R u63 Z2814 63),Z3971⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4083,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1275,(R Z2300 u61 61),Z3385⟩,⟨⟨(R Z552 u44 44),(R (R Z4155 u115 115) u124 124),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1499,Z2435,Z3689⟩,⟨Z739,Z1693,Z2703,Z3877⟩,⟨Z1022,(R u7 Z1973 7),Z2888,Z3994⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4019,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1089 70),Z2051,Z3198⟩,⟨⟨(R u1 Z373 1),(R Z4105 u100 100),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1390,Z2341,Z3469⟩,⟨Z618,Z1530,(R u57 Z2490 57),Z3756⟩,⟨(R u1 Z795 1),(R (R (R Z1796 u100 100) u107 107) u115 115),Z2761,Z3922⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4037,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1130 7),(R (R Z2140 u44 44) u58 58),Z3310⟩,⟨⟨Z434,(R Z4123 u107 107),Z434,Z434⟩,Z1428,Z2366,Z3545⟩,⟨(R u70 Z664 70),(R u91 Z1571 91),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3806⟩,⟨Z868,Z1895,Z2788,Z3945⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4055,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1202,Z2262,Z3339⟩,⟨⟨Z481,(R Z4141 u115 115),Z481,Z481⟩,Z1483,Z2395,Z3610⟩,⟨(R u7 Z703 7),Z1636,(R u52 Z2658 52),Z3859⟩,⟨Z951,(R u70 Z1941 70),(R u63 Z2820 63),Z3979⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4087 u124 124),(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1292 u58 58),Z2311,Z3412⟩,⟨⟨Z574,Z4160,Z574,Z574⟩,Z1510,(R Z2459 u64 64),Z3708⟩,⟨Z752,Z1704,Z2710,Z3897⟩,⟨Z1037,(R u7 Z1978 7),(R Z2906 u116 116),Z3998⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2445303 ok2445303)
