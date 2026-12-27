import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2471392 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 131953878499386) (lf 548899) (lf 548899)) (lf 132503030833321) (lf 122610110881943) (lf 69826438225983)) (node (lf 10330428900450345598996) (lf 1116994424628740248) (lf 123709890928845) (lf 3211543)) (node (lf 10671579287) (lf 1144019321196232862) (lf 141302345490593) (lf 3424597)) (node (lf 128104447385737) (lf 7449731147) (lf 1974385) (lf 3375485))) (node (node (node (lf 1695903) (lf 136353669906516) (lf 1695903) (lf 1695903)) (lf 11363446580124630417428) (lf 1008925627905638552) (lf 141304359002353)) (node (lf 1270046982769180699) (lf 105015911211163) (lf 69825498701915) (lf 3227941)) (node (lf 2617548835) (lf 14228750533) (lf 24025546790) (lf 3342685)) (node (lf 3288703019) (lf 6510223439) (lf 9445818464107210014896) (lf 100065759117336))) (node (node (node (lf 12147990677) (lf 138553498501216) (lf 12147990677) (lf 12147990677)) (lf 11437260579666835947558) (lf 122060556427418) (lf 3219847)) (node (lf 2214830101) (lf 103916399665325) (lf 123710025195735) (lf 3424565)) (node (lf 99517413531813) (lf 180325276221448) (lf 7584194637) (lf 3408231)) (node (lf 12684992677) (lf 6107619411) (lf 141303956185273) (lf 117659019165736))) (node (node (lf 10671562903) (lf 66524279136281) (lf 68725987057741) (lf 3178765)) (node (lf 8117414157133615939732) (lf 69823216705583) (lf 9371954918371161194702) (lf 3277119)) (node (lf 12215238823) (lf 14027432139) (lf 8523751535) (lf 3482023)) (node (lf 12819243183) (lf 121510330671253) (lf 68726792364093) (lf 139650057355316)))) (node (node (node (node (lf 145138219417609) (lf 1736788) (lf 145138219417609) (lf 145138219417609)) (lf 3691421747) (lf 122060220711062) (lf 1720444884026638398)) (node (lf 101715094462613) (lf 34638710399027) (lf 139103322218653) (lf 3490073)) (node (lf 14966579351) (lf 5570617411) (lf 8302034753247350751392) (lf 3359063)) (node (lf 8560118009301034123400) (lf 14027448523) (lf 1657386792662171696) (lf 3473789))) (node (node (node (lf 1269909) (lf 123159664394326) (lf 1269909) (lf 1269909)) (lf 103916265447573) (lf 52233044189267) (lf 141304358904033)) (node (lf 14698127515) (lf 103366643761306) (lf 53332690001951) (lf 3408169)) (node (lf 3422871587) (lf 5839118407) (lf 16108036264) (lf 3342687)) (node (lf 4094042157) (lf 62128917192781) (lf 9445818463007429755056) (lf 117657945423896))) (node (node (node (lf 117108525703317) (lf 138555109113976) (lf 117108525703317) (lf 117108525703317)) (lf 105015642742935) (lf 1810525) (lf 3293443)) (node (lf 6241361941) (lf 139100906021021) (lf 123710025162959) (lf 3359031)) (node (lf 1368103) (lf 14698520779) (lf 8389501005) (lf 3539303)) (node (lf 1433647) (lf 1744981) (lf 140754200363192) (lf 136350717116456))) (node (node (lf 118208171548823) (lf 66524279021593) (lf 105180088500219139439820828) (lf 3293453)) (node (lf 4228128799) (lf 11732412989545260630046) (lf 9371954918370892693662) (lf 3408201)) (node (lf 26940786647049) (lf 14027432133) (lf 69826572574767) (lf 3473779)) (node (lf 16040452267) (lf 120960574849172) (lf 1711436585126035516) (lf 117659958689846)))) (node (node (node (node (lf 147339658756124) (lf 1966192) (lf 147339658756124) (lf 147339658756124)) (lf 3691405347) (lf 136904298930391) (lf 141304358756543)) (node (lf 6789122479188201341064) (lf 94905178124558541550665770) (lf 8265136760400524181660) (lf 3277083)) (node (lf 53328528793625) (lf 5704818755) (lf 9445746396616225063072) (lf 3490135)) (node (lf 1342097980676988962) (lf 13893198023) (lf 141303419363561) (lf 3383707))) (node (node (node (lf 29139004497941) (lf 139652339056726) (lf 29139004497941) (lf 29139004497941)) (lf 103366442524820) (lf 104576584825608357357895706) (lf 141303956250849)) (node (lf 120409073901723) (lf 33539064504349) (lf 69825364451415) (lf 3195179)) (node (lf 29139809902627) (lf 5839118407) (lf 1941675) (lf 3490145)) (node (lf 7315365933) (lf 132506252353743) (lf 203417839091762) (lf 136349643374616))) (node (node (lf 1237015) (lf 855785096552431766) (lf 53332555816989) (lf 3449251)) (node (lf 12684861595) (lf 1135011022429913260) (lf 140202833862815) (lf 3506487)) (node (lf 3691323431) (lf 5436448843) (lf 16175177933) (lf 3309933)) (node (lf 3154468903) (lf 51132995510293) (lf 8523849851) (lf 102266661453876))) (node (node (lf 14429905047) (lf 101717107875993) (lf 123709890977997) (lf 3244303)) (node (lf 6375596059) (lf 140200551866551) (lf 12986944728738600452128) (lf 3162443)) (node (lf 10920724719606218145800) (lf 15906480325) (lf 17114734831) (lf 3375481)) (node (lf 8781505959783715651750) (lf 47834326425623) (lf 140754468831452) (lf 136351656640566)))) (node (node (node (node (lf 13691617436) (lf 117661971955796) (lf 13691617436) (lf 13691617436)) (lf 29140480991253) (lf 123709622493337) (lf 140754602934462)) (node (lf 1269787) (lf 94905178124557991190806554) (lf 9298167940976408625308) (lf 3277089)) (node (lf 88521290514584) (lf 5704884293) (lf 23891312676) (lf 3440987)) (node (lf 12550774955) (lf 16040714439) (lf 132507057856721) (lf 3506559))) (node (node (node (lf 1243022086335823893) (lf 138553095848026) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 1499191) (lf 122610379350171) (lf 1157563659344281824)) (node (lf 2214830107) (lf 68723570810925) (lf 69825364418639) (lf 3178801)) (node (lf 3020234789) (lf 4765294601) (lf 1663147) (lf 3424613)) (node (lf 15906218155) (lf 131956429430988) (lf 25233924152) (lf 100066832859176))) (node (node (lf 47832447049751) (lf 31339772813337) (lf 68725718605853) (lf 3383707)) (node (lf 14832378013) (lf 1564735) (lf 140202699612367) (lf 3440955)) (node (lf 10846928735012546469922) (lf 7315529805) (lf 139104396091597) (lf 3375473)) (node (lf 7449468967) (lf 12544200348022960848916) (lf 8523833403) (lf 119858847760436))) (node (node (lf 18143619768341) (lf 136901614280873) (lf 139103053766869) (lf 3195157)) (node (lf 10805829787) (lf 140200551833759) (lf 123710025179345) (lf 3342673)) (node (lf 101716705222823) (lf 5436465223) (lf 140203907735727) (lf 3473785)) (node (lf 1369121227842879528) (lf 1540278906820018198) (lf 139104060407996) (lf 116560715481146))))) (node (node (node (node (node (lf 17314627618) (lf 136351925076026) (lf 17314627618) (lf 17314627618)) (lf 97318457409704) (lf 122060287959238) (lf 1720444884832075870)) (node (lf 10330428896601853558792) (lf 1116994424628641944) (lf 139103322218709) (lf 3227927)) (node (lf 12819095707) (lf 1144019320927797406) (lf 123709890961617) (lf 3473749)) (node (lf 6789194545579406164104) (lf 6375989319) (lf 62129856946257) (lf 3391869))) (node (node (node (lf 1695919) (lf 138552693194836) (lf 1695919) (lf 1695919)) (lf 11363464594523139899412) (lf 1117015867454570648) (lf 141304359002337)) (node (lf 1270064574955225115) (lf 104466222637226) (lf 53332690034719) (lf 3211559)) (node (lf 2885984291) (lf 1630279) (lf 196819963920422) (lf 3162463)) (node (lf 3020251173) (lf 62128917192783) (lf 8892402629997261095088) (lf 102264782405656))) (node (node (node (lf 14295474325) (lf 139653010145376) (lf 14295474325) (lf 14295474325)) (lf 11437260579666835947542) (lf 999920078253801626) (lf 3227907)) (node (lf 4093911069) (lf 103916399665309) (lf 123710025195727) (lf 3473717)) (node (lf 11544101029) (lf 50033081278531) (lf 7584194605) (lf 3424615)) (node (lf 15906218149) (lf 5839151171) (lf 141303956054201) (lf 119858042454056))) (node (node (lf 12282175639) (lf 31339638497305) (lf 68725987057693) (lf 3195149)) (node (lf 1302559) (lf 69823216705567) (lf 8265145767599913156766) (lf 3350935)) (node (lf 1384489) (lf 13758980293) (lf 7584211023) (lf 3359091)) (node (lf 16040468655) (lf 120960776315076) (lf 1711436586065690716) (lf 102266795671606)))) (node (node (node (node (lf 1245321) (lf 1753174) (lf 1245321) (lf 1245321)) (lf 3959857203) (lf 123709622509781) (lf 14093884496544365527102)) (node (lf 119307280507029) (lf 34638710399003) (lf 139103053717709) (lf 3162395)) (node (lf 14966841503) (lf 1613893) (lf 9445746397716005191840) (lf 3408215)) (node (lf 8560118009301034107016) (lf 14027448519) (lf 1657386792661942320) (lf 3506557))) (node (node (node (lf 1269911) (lf 131955757547606) (lf 1269911) (lf 1269911)) (lf 101716973625493) (lf 51133398278171) (lf 141304224751857)) (node (lf 120409073885339) (lf 104466155389082) (lf 69825498701903) (lf 3457321)) (node (lf 3422904355) (lf 647239) (lf 16644907176) (lf 3375457)) (node (lf 7315267629) (lf 7584096337) (lf 1007699) (lf 119856968712216))) (node (node (node (lf 117110136316053) (lf 139654620758136) (lf 117110136316053) (lf 117110136316053)) (lf 104465954168998) (lf 53332555817045) (lf 3326211)) (node (lf 6241624093) (lf 139100905971885) (lf 140202833862871) (lf 3408183)) (node (lf 30239321546787) (lf 14698537163) (lf 8389500973) (lf 3178861)) (node (lf 3288719399) (lf 51132995625029) (lf 140754200232120) (lf 138549740404776))) (node (node (lf 118209782161559) (lf 101717107974313) (lf 105181121531399715726917660) (lf 3326221)) (node (lf 6375612447) (lf 11732696719070832476190) (lf 1843297) (lf 3424585)) (node (lf 31339370061833) (lf 14832771277) (lf 8523735119) (lf 3506547)) (node (lf 12819226791) (lf 990910679573102740) (lf 141304224653533) (lf 119858981978166)))) (node (node (node (node (lf 1417373) (lf 2031736) (lf 1417373) (lf 1417373)) (lf 3959840803) (lf 123709622509721) (lf 140203773386943)) (node (lf 7969822186296669536392) (lf 94905178124558541550665754) (lf 9298167940976811344028) (lf 3178785)) (node (lf 53328528777241) (lf 5704884293) (lf 7315431461) (lf 3539287)) (node (lf 1342104577880981547) (lf 14966972619) (lf 132507192074449) (lf 3408255))) (node (node (node (lf 46731190542357) (lf 123159932829786) (lf 46731190542357) (lf 46731190542357)) (lf 101167217803412) (lf 104576584816600607743361050) (lf 1157564759124410592)) (node (lf 14698373275) (lf 68723570860085) (lf 52232909938719) (lf 3244331)) (node (lf 2751766563) (lf 1687751) (lf 15906463915) (lf 3514795)) (node (lf 11879686315) (lf 132506252353741) (lf 2039929) (lf 138548666662936))) (node (node (lf 30238650343447) (lf 104465886920854) (lf 51133398294605) (lf 3482023)) (node (lf 14832345243) (lf 1135011022429913244) (lf 122610245099727) (lf 3522871)) (node (lf 3154436131) (lf 7315497035) (lf 16175177901) (lf 3342701)) (node (lf 4228243499) (lf 1531274456545771588) (lf 8389615707) (lf 1474612))) (node (node (lf 118209782210711) (lf 136901614297257) (lf 139103322218715) (lf 3260687)) (node (lf 4228112407) (lf 140200551866543) (lf 1585320401457250336) (lf 3244363)) (node (lf 10920724719606218129416) (lf 15906611405) (lf 16175194319) (lf 3408249)) (node (lf 1450033) (lf 52232641372183) (lf 140754468831420) (lf 138550679928886)))) (node (node (node (node (lf 385055) (lf 119860995244116) (lf 385055) (lf 385055)) (lf 33538661720085) (lf 136903762026649) (lf 1153061708313116862)) (node (lf 50029859676187) (lf 105016045559979) (lf 1826911) (lf 3359011)) (node (lf 123156108132508) (lf 1671365) (lf 195720318058532) (lf 3490139)) (node (lf 12550791339) (lf 16040845519) (lf 141303419314385) (lf 3539327))) (node (node (node (lf 1243039678521868309) (lf 139652607492186) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 31339772796951) (lf 121510733373595) (lf 3162371)) (node (lf 1946378261) (lf 68723570810909) (lf 69825364418591) (lf 3211569)) (node (lf 3557105701) (lf 180325276237892) (lf 130857723052202) (lf 3457381)) (node (lf 11879686309) (lf 5839167571) (lf 25233924152) (lf 102265856147496))) (node (node (lf 1252030385236410391) (lf 66524279136309) (lf 53332555767885) (lf 3178761)) (node (lf 12684861589) (lf 34638576148527) (lf 140202699612319) (lf 3522875)) (node (lf 100617059377319) (lf 6241755205) (lf 139104396091565) (lf 3408241)) (node (lf 7449600047) (lf 1531274456545656852) (lf 8255135803) (lf 123157382692916))) (node (node (lf 13745439023113) (lf 136901614280857) (lf 121510733455517) (lf 3227925)) (node (lf 10805829783) (lf 860289795624386718) (lf 141302345490649) (lf 3277139)) (node (lf 128105521160359) (lf 6376005711) (lf 17114718415) (lf 3506553)) (node (lf 1369155862660497452) (lf 1540282755446259734) (lf 1153060608667254972) (lf 117660227125306))))) (node (node (node (node (node (lf 1122313) (lf 138550948364346) (lf 1122313) (lf 1122313)) (lf 131953275027628) (lf 122060287959190) (lf 1720444884832075838)) (node (lf 10330428900450345598984) (lf 1116994424494424216) (lf 123709890928797) (lf 3277079)) (node (lf 14966579355) (lf 5570601027) (lf 141302345474265) (lf 3490133)) (node (lf 8560081976655523119240) (lf 7449731143) (lf 62129856946225) (lf 3416479))) (node (node (node (lf 13825851550) (lf 139652204838996) (lf 13825851550) (lf 13825851550)) (lf 11363464596172608667668) (lf 1117015867454554264) (lf 141304358969585)) (node (lf 120407194837147) (lf 104466222637210) (lf 53332690001999) (lf 3309863)) (node (lf 3422855203) (lf 5839052867) (lf 136905372803241) (lf 3277151)) (node (lf 7315234859) (lf 6510223437) (lf 9445818464107209818288) (lf 1245208))) (node (node (node (lf 14295670933) (lf 138554572243056) (lf 14295670933) (lf 14295670933)) (lf 11437233557518980268054) (lf 120960977551514) (lf 3260675)) (node (lf 6241394717) (lf 139100906021045) (lf 140202833862875) (lf 3506485)) (node (lf 12080971941) (lf 1486230763086635074) (lf 68727060930637) (lf 3457383)) (node (lf 15906349229) (lf 6107586627) (lf 136904835801273) (lf 123156577386536))) (node (node (lf 14429659287) (lf 66524279119913) (lf 68725718556749) (lf 3244301)) (node (lf 2214846491) (lf 69823216672815) (lf 9371954918371161194654) (lf 3547567)) (node (lf 26940786663461) (lf 14832738507) (lf 7584210991) (lf 3391859)) (node (lf 11745452199) (lf 120960776315028) (lf 1711436586065690684) (lf 1490998)))) (node (node (node (node (lf 1376393) (lf 1785946) (lf 1376393) (lf 1376393)) (lf 3557187619) (lf 136903762043093) (lf 141304358887647)) (node (lf 119307280507017) (lf 33539064487979) (lf 139103053717661) (lf 3195163)) (node (lf 8191210140627843104918) (lf 565315) (lf 9445746397716005126304) (lf 3424599)) (node (lf 1400875) (lf 14966989007) (lf 1657386792527724592) (lf 3539325))) (node (node (node (lf 10335994004) (lf 136353804124246) (lf 10335994004) (lf 10335994004)) (lf 103915996881045) (lf 104576584825608357357961290) (lf 141304224751841)) (node (lf 12550660251) (lf 1548349) (lf 69825498701855) (lf 3522857)) (node (lf 10699336765825203077155) (lf 712775) (lf 16040960203) (lf 3408225)) (node (lf 4094009381) (lf 12396716473473078771788) (lf 1007667) (lf 123155503644696))) (node (node (node (lf 117110136348821) (lf 139654889193596) (lf 117110136348821) (lf 117110136348821)) (lf 104465954168982) (lf 53332555817037) (lf 3350935)) (node (lf 10805813403) (lf 139100905971869) (lf 123710025162911) (lf 3424567)) (node (lf 2751782947) (lf 119860593524939) (lf 13429788193594314162220) (lf 3195245)) (node (lf 4228259887) (lf 51132995624981) (lf 136904768684216) (lf 139649252048936))) (node (node (lf 12282224791) (lf 101717107974297) (lf 105181121517887267174711324) (lf 3162383)) (node (lf 2080595991) (lf 105015911309487) (lf 1585320401457348688) (lf 3457353)) (node (lf 10920724719606218145828) (lf 15906513101) (lf 8523735087) (lf 3539315)) (node (lf 16040452263) (lf 1761367) (lf 141304224522429) (lf 123157516910646)))) (node (node (node (node (lf 1679517) (lf 2064508) (lf 1679517) (lf 1679517)) (lf 1482805) (lf 136903762043033) (lf 140754603065566)) (node (lf 7969822190145161576584) (lf 94905178124558541550600218) (lf 9298167940976811278492) (lf 3211553)) (node (lf 1297054836638056472) (lf 630853) (lf 23891640388) (lf 3359067)) (node (lf 102816082665643) (lf 16040714443) (lf 141303419363505) (lf 3441023))) (node (node (node (lf 46732801155093) (lf 131956025983066) (lf 46732801155093) (lf 46732801155093)) (lf 103366241058964) (lf 104576584825607806998102042) (lf 1157564759124345056)) (node (lf 981886983952629915) (lf 68723570860077) (lf 69825364451407) (lf 3260715)) (node (lf 3557072931) (lf 1753287) (lf 1958091) (lf 3375461)) (node (lf 11611234469) (lf 123159329751244) (lf 3080313) (lf 139648178307096))) (node (node (lf 47830836387863) (lf 1515577) (lf 68725718605909) (lf 3514795)) (node (lf 10805813397) (lf 1135011022429847708) (lf 140202699612375) (lf 3359035)) (node (lf 3691307043) (lf 5436448837) (lf 16980484301) (lf 3162479)) (node (lf 7449468971) (lf 1531274456545771540) (lf 8389615675) (lf 116560312827956))) (node (node (lf 963870386419859607) (lf 136901614297241) (lf 123709890977949) (lf 3293455)) (node (lf 6375596055) (lf 140200551866527) (lf 1585320401323032608) (lf 3342667)) (node (lf 92919941079177) (lf 8707854109071898132676) (lf 16175194287) (lf 3424633)) (node (lf 62125695688745) (lf 1540282755446358086) (lf 140754468700348) (lf 139650191573046)))) (node (node (node (node (lf 148439304618014) (lf 123159530176596) (lf 148439304618014) (lf 148439304618014)) (lf 11363464596172608782372) (lf 136904298930329) (lf 140203706269886)) (node (lf 50031738724379) (lf 105016045559963) (lf 53332690034775) (lf 3391779)) (node (lf 123156108132504) (lf 1736901) (lf 24025874502) (lf 3195229)) (node (lf 102266259734699) (lf 8781650092566125297862) (lf 141303419314353) (lf 92369177608216))) (node (node (node (lf 12147957909) (lf 131956428636256) (lf 12147957909) (lf 12147957909)) (lf 31339772698647) (lf 122610245001371) (lf 3187075)) (node (lf 4093878299) (lf 11658617006051033448476) (lf 105784551419033653416149022) (lf 3375413)) (node (lf 3557138469) (lf 180324605132808) (lf 1941613) (lf 3539301)) (node (lf 12685025453) (lf 6107603027) (lf 25233924152) (lf 1376296))) (node (node (lf 1252047977422454807) (lf 31339772715033) (lf 68725987057749) (lf 3211529)) (node (lf 14832345237) (lf 34638576148511) (lf 140202699579599) (lf 3178813)) (node (lf 11678318759) (lf 7315497029) (lf 1135039063399170220) (lf 3441009)) (node (lf 11879702699) (lf 121510599237829) (lf 2072701) (lf 131953475846196))) (node (node (lf 31337759301641) (lf 136901614182553) (lf 139103053766861) (lf 3277077)) (node (lf 12819112095) (lf 1144019321196298414) (lf 123710025179297) (lf 3375445)) (node (lf 128104447402121) (lf 7449747535) (lf 17114718383) (lf 3187075)) (node (lf 97318524526761) (lf 12617996332616565440534) (lf 2089087) (lf 119859250413626))))) (node (node (node (node (node (lf 2751668233) (lf 139650460008506) (lf 2751668233) (lf 2751668233)) (lf 131953275027624) (lf 118761685827734) (lf 1720444884831944766)) (node (lf 10330428900450345582600) (lf 1531963) (lf 139103322218701) (lf 3408153)) (node (lf 12819095703) (lf 5033746499) (lf 9445746397716005191888) (lf 3539285)) (node (lf 8560118005452542083208) (lf 7449862223) (lf 1657386792662171728) (lf 3441021))) (node (node (node (lf 1237141) (lf 119861129461846) (lf 1237141) (lf 1237141)) (lf 103916265447589) (lf 1794139) (lf 141304358969569)) (node (lf 12550643867) (lf 855787295844155546) (lf 69825498701911) (lf 3375401)) (node (lf 2886000675) (lf 581699) (lf 16644964585) (lf 3318163)) (node (lf 3288703013) (lf 7583965261) (lf 9445818464106941382832) (lf 116558433779736))) (node (node (node (lf 99516339658901) (lf 139654083887216) (lf 99516339658901) (lf 99516339658901)) (lf 11437260579116744491030) (lf 122060489179290) (lf 3285391)) (node (lf 4093878293) (lf 139100906021037) (lf 123710025195679) (lf 3522869)) (node (lf 12081004709) (lf 13893214411) (lf 68727060930605) (lf 3506535)) (node (lf 8707709976289488486564) (lf 12470404365078758056002) (lf 140754200363224) (lf 131952670539816))) (node (node (lf 100615985504407) (lf 66524279119897) (lf 68725718556701) (lf 3260685)) (node (lf 2214846487) (lf 69823216672799) (lf 9371954918371161129118) (lf 3375433)) (node (lf 31339370061861) (lf 15906480331) (lf 69826572574799) (lf 3424627)) (node (lf 12819226795) (lf 118761551593620) (lf 1711436586065559612) (lf 116560447045686)))) (node (node (node (node (lf 630813) (lf 1835104) (lf 630813) (lf 630813)) (lf 3959873587) (lf 119311441764505) (lf 141304358887615)) (node (lf 101715631349909) (lf 33539064487963) (lf 9298167940976811344076) (lf 3244315)) (node (lf 1318945) (lf 46734412128323) (lf 9445746397715736690848) (lf 3473751)) (node (lf 32438747504683) (lf 16040730831) (lf 132507192107241) (lf 3359103))) (node (node (node (lf 1220629) (lf 138552827412566) (lf 1220629) (lf 1220629)) (lf 103366442524836) (lf 104576584825608357357961242) (lf 141304224686305)) (node (lf 14698143899) (lf 33539064504365) (lf 52232909938767) (lf 3162411)) (node (lf 1351717) (lf 5839052867) (lf 1941707) (lf 3440993)) (node (lf 7315234853) (lf 132505178595533) (lf 679987) (lf 131951596797976))) (node (node (lf 954862087519273109) (lf 101167352037526) (lf 68725987057755) (lf 3416479)) (node (lf 10537361557) (lf 851282596235411612) (lf 140202833862863) (lf 3473719)) (node (lf 3154452519) (lf 1679437) (lf 16980517101) (lf 3244397)) (node (lf 7449485359) (lf 46734814781461) (lf 1153058409375531192) (lf 100067638165556))) (node (node (lf 14429708439) (lf 136901614297269) (lf 123709890978005) (lf 3211535)) (node (lf 4228112411) (lf 105015911309471) (lf 1585320401457348640) (lf 3490121)) (node (lf 10920724715757726105608) (lf 14832738501) (lf 13503584177088541343790) (lf 3252619)) (node (lf 16040583343) (lf 52232641470535) (lf 139104127525053) (lf 131953610063926)))) (node (node (node (node (lf 1679533) (lf 2080894) (lf 1679533) (lf 1679533)) (lf 33538661834789) (lf 136904298930389) (lf 140754603065534)) (node (lf 7969822190145161560200) (lf 94905178115550791936065562) (lf 9298154428528259072156) (lf 3244321)) (node (lf 1297089471455674396) (lf 696389) (lf 23891640356) (lf 3391835)) (node (lf 11745468587) (lf 14966972615) (lf 141303419347177) (lf 3473791))) (node (node (node (lf 46732801187861) (lf 136354072559706) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163456660) (lf 122610379350219) (lf 1157564758855909600)) (node (lf 1286173) (lf 68723570860061) (lf 69825364451359) (lf 3309867)) (node (lf 29140078370853) (lf 5436399685) (lf 1958059) (lf 3391845)) (node (lf 12684992683) (lf 131955422773452) (lf 25233924152) (lf 98967321215016))) (node (node (lf 47832447000599) (lf 31339772813353) (lf 68725718605901) (lf 3547567)) (node (lf 12684894365) (lf 1135011022027194524) (lf 122610245099679) (lf 3391803)) (node (lf 3691372583) (lf 6241787981) (lf 16980484269) (lf 3285391)) (node (lf 4228243495) (lf 1531270608053633044) (lf 8523833435) (lf 117659824472116))) (node (node (lf 1253401) (lf 101716973658265) (lf 121510733455565) (lf 3326223)) (node (lf 6375858207) (lf 140200551833775) (lf 141302345490653) (lf 3211601)) (node (lf 128104447402149) (lf 1695823) (lf 140203907735759) (lf 3449251)) (node (lf 62125695672361) (lf 1540282755446358038) (lf 1153060608667254972) (lf 1523770)))) (node (node (node (node (lf 1433759) (lf 131955623329876) (lf 1433759) (lf 1433759)) (lf 11363464596172608782356) (lf 1117015867454570708) (lf 141304359002361)) (node (lf 50031738740763) (lf 103916399583387) (lf 53332690034767) (lf 3178789)) (node (lf 123156108116120) (lf 14228750533) (lf 24025874470) (lf 3277149)) (node (lf 1417261) (lf 1712209) (lf 9445818464107210014928) (lf 98966247473176))) (node (node (node (lf 14295441557) (lf 136354475212896) (lf 14295441557) (lf 14295441557)) (lf 34638307680295) (lf 122060556427466) (lf 3195139)) (node (lf 6241361947) (lf 11658900734477227884572) (lf 105785658228184424664121374) (lf 3391797)) (node (lf 10773132750418941878306) (lf 180325276237832) (lf 8389533805) (lf 3359079)) (node (lf 15906250925) (lf 5704933443) (lf 141303956185305) (lf 116559507521576))) (node (node (lf 1252047979033116695) (lf 66524279136297) (lf 53332555767837) (lf 3227913)) (node (lf 14832607389) (lf 69823216705591) (lf 140202699579551) (lf 3277117)) (node (lf 12215189671) (lf 7315628109) (lf 1957999) (lf 3457393)) (node (lf 11879702695) (lf 121510599237781) (lf 68727732019261) (lf 138550545711156))) (node (node (lf 18143619751945) (lf 833265998702641304) (lf 139103053766813) (lf 3162391)) (node (lf 14966595743) (lf 1144019321196298398) (lf 141302345490641) (lf 3391829)) (node (lf 128105521160357) (lf 5302214727) (lf 1144046262788145326) (lf 3219847)) (node (lf 132503030849705) (lf 122610110881991) (lf 69827243663455) (lf 123157785346106))))))
set_option maxRecDepth 524288 in
private def p2471392 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28ae18b83da945304ec11049f78bae27da513c32d144b0fd428e8a238e8a1c3a467c8cf0e7d28864718602940f281c2024a1f8a7e178c4bcc9790f0d287615689188ec30f044c2475f8ec21d7a50dc32d14330eac19d48ed8b6a25cc1e947058e0a23b410f4a178ac20cb450ac9610c0519c6338801c9427015c508c32d07f1237e46f85b4941f18844834a0d803a19cc3ab86990229282e2af85a48e631ccc3984a09922e17a2503c051048528162b8863894070f044e24a018baa0acc2f348fb92be1caa3c1c8fb0f0522ce2d8816f11661d8a42dc5b70a7e216a4ffc8c10f011e3e2c3878f13fb1e443ac49fb92d6179a4fcc85b0b6d27de4bd860293eb245439649f384ea02524f8c53d0be527b601789ec93df011411a49ed86160f9a4f5c13b0a2d27a629b82aa93cf10544b746598cb21dc42da49e582ca16224f1c53d0a29278646086fc8ca3276c32885b493bf00d411049dd82a2147a4edc3ab09d9193e0a885b10a3e193c3b249d98f2a1b363bb86cc93af1e543a1c7770e8523f647e83d493ab153c2f949d380d602524e8c32d07560fd438486590e5613b24e7c7110e661b42443c70b0f0a1d923bac3bb065a0c5c1fa888707a519463288774939b0ab42f349cb827608924e4c7090cb21cac27749c792be1dc24e2c05707ed270632c80511381270e37e80570cb2270638483f6937f153c2d249bd8abe168a4ddc3bb07a526e62af8614936f09cc12749b584f217224d9c3bb07a926c64be851690af16c442b85ba935f11cc2fa49ad8c4217ca4d5c6210be126a62538602934f083c121485990b21ce24d2c3ab0b0d268e1d5858c93430cb4290499f862a14524cec30d064a0cf24cdc62f0be1266618583e8932f117c444c3bf10e121b643682428c7f1dfc31f46418c820c44444487790ee00724cac05707f1264e02b824493230cb41d585870eb221ae3c8886a931f00c410f4921806a2482330c6610021263613385b890b7216c3ba498b8776262601a83d4930f0c5c28a463d8e76145231dc63d0c75261619683f4930700d410f46f1862e145438183d285a71df437842d185a6004c16849818bea17cc246893292ff22c41a6496580e6009218fc36f063d021e1318007010d221623f88848d7f259435f497d914e16d24bdc79512f324c42da46ed8ec21bb24bbc49d09dd25d616f894492e723a43b9497188fe21a24b7c27b0b9525b60a4824e92d723843c04969882a17324b3c571116d25963c286a892c7129c4a28961919a0fd2386c7770e19257e3c887089273230439a42e9803a0ba4370c6730eae1b82394c54f0be10dee1bd89388e471df439146778e52193600e864d0ced2576159829292b70eac27949598782127421749578166111a4aac2550b951bfe37f87850e59254e2d783d68d5b0b142fc46578cae1ab24a8c56b0c0524ce2ac8932929f2164360494d90b21c024a5c5610a3925262b0851e928f0bc41524945894e181a4a1c6031283238439549018c2e240430c493f83d60092328c6510e5d24f613785ca927712ac279893986fa180a36ec6dd057d24de3c286be926b130420247378f0a1cda499c55b00311a9e36486a68d131ccc34449318ca21dd2345c77d0d1524be0858302925b181c1c386048cdf0074051866f0d1b1dfc346492b8a7e145a494c2c50549249e3a28520924b133c491c57b0c2924861dd83d68d5709bc12646538ca61aaa48fc4d3123b0d2c223491b8b7624662f389178ee624563c28782922710342e3464f8c9e1d02488c4a10c0d243e24d8404921b102c26584049217135c2044909914a0872483c5710c29241623784408d8f195c36349038822231a480c4df11ff15e401248fd8dfe23ee32787730b7123e647185b891ef09ac12748f587ae195632a870491e7146439dc3d70e071cec3b0870291e30884477c70511db1ccc36248eb8dd223a63c286fe91cf09e42e648e591321b0a471c77111c31e443c748df8a3a2376460877091b7229c2dd48d98eea1ddc3ae48d789aa1022323c6470145235622785e691a70cac28e48d185221b5632c86d4919f19643b885ba8ddf195437748cd8e1a1ddc3ca44af878212bc465c33107e922962dd86b5914a1afa323c6910c8e1ad40c848c984de093a463c6310b8d231634887570d69230e10582b3043923063c8873e917f0c5c28c48bd8c4e10742e548b186ca22c245dc40d080922e60f78024916f189430a48b586ce1112459c7910d4d22c61b385f0915f065415348ad85ea0bcc01248ab8aee22a63108614914f1cdc452c7850ee5228e02c88608e8b1d843a248a1805e0f5244fc0df05492276152810b0881226e05984409133194c39d489780ae090a44ac5ab11270c5c1e9489182a20902447c057006a0fdc1ea8887910e1c22446c4db1117136401248898c7e000a443c6590df921be001813d10dd221623e801891070b24434488185920b1c00c487f865a147243ec349003121ee2be88798af6009243bc66f10eb0044331c6410cc518ee31d800290e700dc438c00310df004431d877d0cc121b63b886c98f221b22435c73f0a3921a62ab85550031219e1a5886589b210fa431c2df0c0921860aa815710bf000c00e863f0efe19ba42ec66f0039216e2f188598ca21e1a42bc7630f221dc242ac06b080d214e02583e690a31f94427c25b0fa5) (q (ReplayFast.packedGroup 6 0x172c12a8b2b0d521e4c303860312a22c5417182e10f0a158458080070a9e19b40b985f10d7229740cf81fa965b04ec595c737126e14644f682209653103c593c06b08092c961e287169647045427a4b21829e053442f4a21944216da58fc44d163b0e942764b1b80d6093258cc2af026e087258bca5d0be1027e1e2809f10bd2c565848602928715844a189da9627037c2484b1191f6276a587c8cd0c052c3601a844b07a91a3e3be82df04ae05444ec8ab68cf7028c01d867b0d1d2c2e16f8242961315844084b0592622c123fec3c110191c4614387110ff92c1e17182e110ed2c164098b0384ca16e2388cab910161c444064b018b9609d43d247118e22203a57fc6430d66064257ec7a515f7106c576c2750b951c463e987bd15ce1c4410583c10e2e1e4c30388168e2304ec10583c107922b9c33a869d0e2e221c39586bd0df61c443c983f715da205a57cc67b0cc92bb607982e10c060e14333866d0cfa1a6457c842f09de02745764af9841611442268661055e088c521826300752bb6145811504c6290a3fecaed0ff92bde18b88ec8ffb1ff43ff87fb093a1fe4225877495e30ef45784aed95da2bd62ed880c95e71f0c41b82650416215a576c80915da209c3eb8829077a082c578c44b1127224c577c6750df92bb6406880f0fa6112c1dd820b0d3a1954575c3bb11250f461e8822295d3112c4494ac99592028205cc0e701720282573c5d90bb620ea572c6830ce12b8e3be8ae18e2e1e4a56fc70111252b7608a8adb8c961a6256cc3bd11d2224a56bc20b0e2d2b5622d8ad386320f4a379c3450c861bca568c81d1036127440c4acf8f5a1c643d54acd8e2e1dca565c69302291c661de844b09da13bc1bd86670d32045405c80c1085e0f54380871895931a3442e4ac787820fda49dc4ef1276116c43b4ac58f7a09943e94ac39586097c13287ce95871edc12d87b895831e4455fc5d90bae1ff255ec5d90f212ae655c8abb106612c44144abb8942129c4134ab9908620c424e883a956f083c1204ab5832e14ea26fc4dd09be00921d1c3a9074621da559c05707f52abe134800702e5212e3f888030efa212a3c8c77f0fed1e1616f87e48eff1f943bec2df0c0d1dde1cd857f09cb007c27444e189ca0084270476f8baa1744403476d8b5616b41fb89cf04891dae3b4849507c51da61f380dd07c51d9e038824c8ecb174c2ea87fc8ec704ec4614757808a1d3611982310382050a399c349086e0c6c1f147278272145a371c1dd155d0046371801080071b8c001401d8e4e0072324c7270c91199e3ab86668c971d5c32546458eae1912321c76f0c851a863b786a08d071dbc341467b8ede19ea32fc76f0cbd1c763bf874c8e371dfc38e46b18efe1ac233cc77f0cf11abe3be86ae8cff1df433f469b8eee1a6a38bc7850ec904b63c2812c8e2b1e1438b46d78f0a1b5a33ac7910ce919ae3c8866a8dcb1e4438a46db8dca1b6a388c7330e351bee39987108b631db42d8469d8ed616c234dc7670b6119d63b185b08ce71da42d843c78df60f1a096c69d025919ae34d812c803b19d400e46678ce60072008c66b0021199633280108c97199c00840038c96000a324c6490005191632280028c87190c00142eb8ac20baa4bac5d912e9218e2ec8862956317443024aaf83660812556c0df09322aae00b82d695530d2c21f438f8b420e3c2d44aa7866e161a552c34b07392a8e12c88968a6714cc22246c18eee1b02550c5510aa6006254fc8690be52a760cc82a28cdb19b400e4a9b898a186254cc4cb0c312a5e2318a958576179a549c1db03b20902548c2e7151f12b43034a8d80620aec10f4a8b8192087a334c0110e4e19a2544c4b107820fd2543c42508092a16227881a950716841b685a69503082402b8259048a273c1fd4a7f8ba2179231fc63f0005198e0fc80110cc61aea53ec02f043d29ee2e9844f0bc529e602b87a68dc3055428f42eb8ac6159400e86e105d527de25089f694ef0c2c28c4a7589aa1872539c149030529c608784f293fb161c39fc9fd0e7d29be1e0881a94db16242f28a6b922a1d6a534c20f05be0a4a533c8630fc92996220843f038a298e06888b100310bfe083810b11750bf617f801f05f9298619685b5138e0fea51ac7870e5e118c51a85e68f1f1e3c4314a5f8b5a242252ec48d0916006252cc48709120062529c015002e0b3a525c10b060123762db88dd0a4126fe1b683b4936b14944da490194b218944808a5d03c215e43128615099629645298a4b137d1d963b285b094bb296401284df12cd296e2bc82f30c2d296626e88aa94af0ef44494a5585f21862529c5a10b4e15641da4a5185ee0092527c20b04121f8a526c40d07c9292e2cc83b506d617c2524c2f909be1862472c13b11ca27aa523c107081119b63be866c91cb239410e49398a3a24e428a48878b62221c1fa4a458c7218523aac77d0ea91c2600e805b0ce61d5c34246598cb21c22521c20b04391c0e1e987030a31290618b833b11d60f4a51fc61f0c2928f631285c6935317444d44a3b8ba2178a51cc1490a41253629f83170bc625341e947018eee1c021f9c3f3067d1ce63bb8738946328c43cb4a378a72111a4ffc5d10a7e252c4ff85e28dd71ddc3754a35818613ba519c6cd04851b4e37286d294631d1428e4a2f8a720aaa516c53f130d) (ReplayFast.packedGroup 6 0xa445c786d891a3082c4684af995f200ea5b1cb630f792c762308b1c8347048c0d1819080b7016c1fd4b978936129c59487c096c7270414386550ede2d8c5cb880904c62bf657e8784973321642f24b978caa0a1c3b78b4916c52e5609b822297271a5442e8115074213ca5c8c49b094e2ca44164b6396c62e3e3608762971b103420d87a896c71b643c38b6286c30d841da4b818f0e2e025b1c2b30bca28042308449152e2d8c2a5879505c20b8c5c5c87512a221725b1c2e105c6082c159849b0956217443a81a516c60a5a5c0c6d91402118454b82e105c6082c1598a4315e62e1c098866917020a5a5c4c2e105c616e43b9893715e621d442e84ab17052e1e579864b170b1a4405143c780020f1a5c1c7950e5e1a545c1885c9633229458c4b8386f604542794b818d6e06425bfc20b16fb1a6c3c348d195e6069446886bc96f72ddc4054b79806e088a5bbc415164d2dd611183d516e704c45a149c18caa27044074b718e8a19ca5b7c32916db12e44b0895093831ef422e8a010f0e04ec39c88be861f04c418788fd89562702187c66d061e217232ac6550fa500ce336885d168200cc5a188fc806700cc187c661061e18fa320c6750a32084c3204b6b894e2d4a32ac655101d2da62ec83bb0ce9195632a881496870efc31f49718d86226445f490f8d961e4c121860700a2243a388c5b90ee624dc5798b4f0ef61cc43b888e10bb204c45ad897105c60b84300893a8cab2d0c3888b470caa205a5b3c3bb10612d9638289b296af1054576468581460a4a32ac6550d0a2d5c56287c896af1a1432a8b4892772d5c08a893a96c3082c2dc8773126e088401a8af3169e1dec398877111c21de432986050c0e12b42558b5d0cda2174349866116822b3a5aec1cf03b205b25adc5b90ee2238430384ab095a18143b98937169e1b5c098820b16b60efc38b4b5b8c8a190c34886710146075414c49718b721dcc49b8b4f0ee2238447486030c0a12b425582e10cda19c442e866116820c3c32146858caa109c3de868512e2126c25684ab10262d643008b5d0b721dcc49b8b4f0dae082c2f982ad052619bc1484b598b721dcc49b8af3169e1dec39888e904161814170866d0ce22174349866116820c3c3218131044200d4567c115159d0c3e1df830f07a52bae1218a9315ca01724b8c6850416181c17182e1102616e43b9877b126e1cc45a78af312762d5c08a803512e22bac10f4b578d261a543368b4113830dec2764971806a08840988b568d0b1e5449885b9102519563de865504aa095c13187e50f4a2d64405800d094e0eec09d83170eea11242fa85f10a7a21a428d80db01ae1cd44e080908cab1ef4342813b0416195424d860116c22d6c36c89710bea0ab41498b63813211025b0c2870abe17cc2f88a5308fe0b3c0de81b7161216941da83890a7519563de813b0caa21a423f85f5055a290c36188990a7a2d7e18b851a96b71b045218aeb855a25c42fa46558abe0a1c2f985f1055a112423f8a43059e1af4362819f037a238432a87310f22181c17182e116b62d64575880a96b713bc2768113073e0e8c2d2881096af17cc2f882ad089200d410f86c50caa1cc44c483db09de13b459d811306aa1982342c7bd16b612b425584a716be2d5c3424a2b806a28aa342c60505c2218c1058a671016199c5ac8685006a0884362868900be020e003808296af1e543608b5696bf04ec3de4b5d92e229925adc7bd0c061e54360813b16af290c1568b5696b31e9420a8b0096af17d44b885f296ab16242c381f507452d4e1dd83f696a3015c3ce4b4f84160ac401b821e968f176440b4aaf955e208a59cc21f01760a4a557c4a7095612b424d87cb109209942dc8773126e2c6439b813b168e0ac459c882f0ee223843bc86530ebe181443182e10fe6217433688750d722ca45a581fb155e1eca5a6c00706812d2e2a083a90b0d2ce609d89eb0ada2ce2278c11509e12d261328812968f04ec4528a42968b04ec28d4b438e222d0c40a446d80221c842364b43965e2022337c1d50cdd29962fa8a650be12cbe23c89f18bea17c40e289f101b600644588ae7805211124f8c47911e30fa43cdc37106351c4638887d288a7114c56947118e22203a36dc6db0f351c662b0883c8e23205c597871115ce1ef44788719094227c440d4b4188be116c43a4b1984ca2bce1058b18959f0e9427a47198f7a099440485b90ee21dec47087310e3227c613285b90ee624dc39b85b3041604ec57983cf84420f3c28c47198c0e0b84171828b0e3123c640a8ae713e22cc44068ae70c0e0b8417188f110420ef4225828b16861c62478cae70c0e0b84171820b050e20241de844b11e10a2e22583bd0416098c01a89890dfa1c1c37286c7085e0a2c10f48f182762d0420a88f1159e2d0e56f872e91e3098c4784b418b9609544788b01158123c601a88f1131127c63ca820b13e2208441b8b3f877a1a6a4f8c9f110192cf622489da96770efc31d4b3788b62c724f8c7950e0227c412a82630b9610543d38ae9877a2ba24f8c13b0f2a1b0452182ad0f2a1ce44f88516965f203c3e988170e221ef45978265041616dc3b98b3710292ce628c885d06ba21d259bc13b04ca24dc10e82ad166b17cc2fa848d10d12cce2a680110ea52cbe5978b3189422032597cae7102a204c09d820b081a))) (q (q (ReplayFast.packedGroup 6 0xd6c276482d86162d32410c5b907822b32184c2650bb2181c17082e30c0616e458c87730ef21dec49889370dda1cc44108b8917060c241d2869309da19b41ad8385067520862ec860705c20b8c10582b10f62030410f430990ea04541d284f280bf204c02f83c90bb22abc3de830904ce16e43b984a100be208440686d70936176410584790882026414982ad0bf2126c23c8441015221a2410cb1904ce16e43b989370ef21bb41338687094e202c24d82df09561f945838007074a0cfc19187c980e21022388c47907ca110401780cf1096087a184c4a70936017c10588210f92129c25584ad0942126c105882d08921c4424d84410132129c2ec83090f821e742dc8b29081e1dcc3dc83e50dae29a4024884b855a20de43485f88e2309945818773126e1ec436b8b19093611242208099094e12ac25683c90bb2082c38886050532075442e86790d620644098803b04411ec610587b08f93129c25584ad0942126c10587c9105b2ae43e187ab1652099458187eb0ee20b7c4c788628f93129c24d820b0f9220863e587b3105e09945818b29081e1dc43f986c905be281a3e4c49b08f2110421f8099094e12ac256849b0bb2082c3e483090f821e742dc8b29081e1dcc3b8877b0f720f941f186d70d921cc44318a9314d201241b18667055a0ac415780190d3217e42ad8b0b0f8d1f2658187730ef61cc436b8b19095612b42ec820b0f921814149829905620754567885c8f93129c388c49b05be1a363f287a506af2ca4405405f80be203a145c96b0d1a0d5c43a408385c20b8c474896b0cce21d439284bd07762b4a02fc05f16621ef457e88090bb2181c14587c9106d017e02f80830f7a1c4440488130f9300d4131820b131a1dcc49b8a288e231c4440447b185622a2a388c45f1026176430382e105c62c6449d408381061ef20a5cb4110b9020e0a5808310111a36300896b0b0e0d7c43a414b9012204c255842716322d044b5871080bf1764143805f02961df442587b90fce20b457d414b841612b425584a702961f243df87b9158616e416f88630ee61dc447489370d922bac55b8a93006a262442e822102422d0a0a5c4ab095a109c2ec820b0f62098c04188210fce263458c82df10c61dcc3b889370dae1b243438ab71526052c42e868d0d62028c5654083884e204c25584ad160a0b8404147b1894e12ac256820b0f6220843f3826505be218c2dc8771131f1b2457547b1884e204c3c2871080bf1ec402f87bd105b20242ec860705c20b8c40985d9131a2c143bd873111f9017e3de805f10111a1e10582b1131d017e213805f1026020e01a82630bb2082c4c68773126e2d6c110405f806a098c255820b12d6017c38086c113122dcc110405f895612b417086710d0600d413184a70472020c0898b4f0d8a017c34480808107126c25684ab05c22c14253882d0e5e00d4131830f0d0e00d41318077150e0144041430f8bb2082c474893715e60c3c1104b05806a098c105898d16321dcc4748937044204c401947b18f7a1ec457ec80910262bee2ec860705c20b8c58c8b2312772c0c3bd873112751ec640487b1084e204c388c2650bb21c445b047b1960a2bec2538b230f622bf44164b2384ca16e435a8b4e95fb0b6457e8b1a95f71cbc57d88131633099458c4b0b87462c8a57ec2550c0212ac25685d916b2204a57dc2e1095612b44b58acf8cda21d43498ace9597064414c496b85c60b8442e483f8a961c9a3c6c20f161506960d287d28cab181c17082e30bce178c27688fd056a0d6443b41a5902e1ef43c681a5050e19543b7825704ca098c57e8b3910661fb441f87ad15f62b2c40e860708aa25aa59cc2870ede2d8c3f588370f562e345658a85167125ae4b58a0095fb203c3c68263034a195459f8afd170d2e363f58afb0f552e1e5a4878c967f0a1c3b78a8514021e1c406880904162cfa565cb5715712a1622e8a848f1b1ef440781a5050e19543b7878d16c620323c6cacb0d8e1e34500844f10192b2e17082e304160acc5218af3043e04c45c6844f094228043c0878b0dca23843988b8714021e2c398878111c2030647e84ef0cda03045654b8d971e2e025c3cb9b06a3128447e84ed10ba21d431f8351078a10b25b1c44f09422ce6500896b0c0d270607680a2834b069440b471f90ba0e84194833e83a7074c0c841a5834a203a234c4690d7f192c38f4137826e2bcc0d586bf02e51fc6452821e834b270432a8b63034a1ef2323c41b0b950c265618267172e1e720d2c20b05660a1c3b788090c8e095412b826504c61fc430387950f261b0438686d705260a4448a842704160acc143876f14022a5c2f28461034a204c2e5830917191fc625387f1171a172a3f8c7f117221ec2323c8d10c8d1b6636c88d184160acc59c4647884e082c15988d10f0e1e0436086d511c2290c579829305221814303813103aa12b432348d1884e1b6610582b31402179423088d10db2181c3ca87930d821b5c5218293052219840988b870d5e006c0c843098cc2192c332868b0cfa00ec051822301da04c41fd83f70612190a59cca970f0e1e0436086d516712e6e54b894f151919be25584ad04160acc36c87810daa238414982910cde181236cc4ab095a082c1598a010bca1184468887510ba1b6430287950f261b0436b8b8705251b6610582b303aa) (ReplayFast.packedGroup 6 0x21e105849b096220340438b691011020e24d87850f4a020c405813788262c9a041c7a5041624dc24d84eb0962020c4068809010f1064388408590222d2440985d909d616dc3b987790ee21dec49b875f0dda23843448af30d0e04dc49686050ad20fcc4058085010e202209bc5d9000e1a3c14541179692176440888130b6e1dc4470846c810f00d404380eb0cce1a6408b4085800e126c2058403080a0c8c028833f010a0e9c07581368d1f0dec1c1833e87e71a1c0038af30bb212ec25c828b0c0a15a4333885d0d321a3c08b83a707e60212145c601160e0e9c2c3835d1699020e25884b9126e2d3c145808291a3151c416866108c215142f1482d88c60adc2f3478b8756276c58e84f308c62b2a38fc72f146a2c743304547856a151c2f246d9929214fc4f285168d270f8c346c363063519ee220866f80520fa21d1c3a30fa50f4618b8824834b069419d43a38092205a0eac32507a104de347885c8183103c1f2405f88f20f92024c80f0f7a0124159805f0bb2082c09b80c116c6202422e8a010f021b5447082930c0e24b430280f104161e0436a829103aa0a4c3c386c10cce21743488b7f1686028c0988b7881830acc2ec820b05c60b84404878508ba28043c387810f161c0436088e10e620e8c3d288fd12d62dd4060849b094e2dea1d1c263130507de4a7821e826f0124159805f0bb2082c1e481370936128425684a703ee0e8c33788d10db21e1c3c086c10daa087c33d82928cdf095c34643a38bb2082c1318b9b094219ba0fbc785101601c445d41378566176410581f7026e181c3ca87930d8224543d28a01083611241f2802f0276088a09bc2b30bb2082c17182e10f4a106c09d83510cda04dc3c387390d8214644f6822286a315ac1958a3112a107de2ec826303ee2d8c3038793122a1b620fbc5d90416098c5cd82e305c20d44406844f03ee28021a8c26305661764105842706a2180c3ca87930d82245410f8a01005e112452683a310150d462ec820b04c62e6c1a843d187860fd21d1ca0108c2176400382e105c6098c5c0868f0dd61c7a1a8c2b3041623942a5856b0a922c1a189c44f061328044fa84ec83ef1e1c3c0878b0d821b94470873111862bcc0988350834b257c37341378566280454b85e508c2152c33040498f7a017c0d28049026e20520fac05116a505ae036824c826f18ac09b41678f321cc44ed4137826e0c4c40887950d9a082c40487a502ce126c253880b16ee105420287850fca014412b824282cf1e6439887970ebe1e5438686eb0d82082c0fb81f504aa095c3f283090756276c2c58587089205ac0b3853d0bf20d0415683d086131e942b38569001a0eac4ed84f308be043c50680e716a6202c0358415012907d63cc87310f2e1d7c3c986d70f2a1c3436686c10bb2082c5798b4f06120eac4ed84f30b16161c2248b4103ea14f45c985f901ca0ab414943098f4a159c2b48309001a0eac279810f01ce2d4c121880b0fca0c3e035841513e507de17182e1061e0eac4ed858b08be07dc1d1430f8ace199c34c830e87472d045c9430990ba199c5a0869906110c4e4088313093612b425584a70bb2082c40487a510162ddc20a878514ce1f94202856904ae0144336885d121e090c34989370da22bcc5a7873116822c2a189c5d908d90c3e1d584f314d2045209bc20b102204dc3ca8809006a098c3608a28826f176409b85610c0904de17182e110120eac09b84ab0c0225ac1d183ab006a098c397875d0b1607dc5a084f502260c3c43a86e9062504de1d5800704c61764301856712d604dc1d1c6c10dd61a3c189c313169904de1d5872f0eba276c5a081f7026e1632024c3a300922052347c2630d0e2bcc43a404980be0694557882d0c561e5440887990e621764105880d0f4a1284024868f0fc9012625086c1083609d409d800d075629c40178049044621a41568b3d0bf129c65388096905b0694416805e955f069402f862b105a2034250881104162aba565c11110ed20b631585d9101a2044250846d8ac2180a1d1c8150746017c2ec820b034a18ac23c8acb0c0a1e543cb87990e721b043af8731102211b43d2841b07ca0f8c017830b14522bec11182ad0bf214f45a2446d884e0f2410582630d0e2bcc416840d1016129c1d589db08da161a416c26308f220b2567c02907c92b2e0d28acb00bd0e8e02f81a5159e1e543cb86c10ebe0e8c40a826305c6082c31584790f4a204420d83e5005e15845698afb04460ab415885f90a7a2d5257dc16715b70eac2c54ad384160abc5ca43a3834a017c56787970ebe1e5437586c1102a0b84171820b0c5611e440883a30f4a106c416ca8b07c90e8e23c8af304161a1c1d1856116aa14f42fc82ad043e00bc41683e8959f1764567849b094e20544058479149a00a42204acf8c062054565c62b161113c6278843e80bf069402f85dd0c65263e228898e958713bc27680e7022a0ea456d4aaf84c61e6439887950dd61b041d58b4d09da0c2c22483e9151700bc5144a698756276c06284f288db0d7c236405f80be204c3de879512622c0a02fc05f101d263e04e842e80bf017c409484b800e0cf202fc05f0f7913c6082844486130e8c278405f80be212c184493b89de23f4506484b8bb2181c4c6877b0e6209943b989370d0e1de43768b1912a225ac43a83a5169a)) (q (ReplayFast.packedGroup 6 0x2f961b980df00312f8e1e2864289132f7c2448a5912662f8616385f2959310d421680ef017e2b225efc5f50be20b244994bdd877a215a5edc869059a17d25ecc549133d2f2658e84ed09de0e84061887696072c0c220445b8412221a1d4c3a908b62f225ebc45f09dd18f618b863c854f037c06982a685d7095c1754bd586360fa25e9c5d70962180a5e8c36306992f3e0de8204979b06d40ce490984b608244844bcb846208d413c81429793129c2764bc78c4617c239fc31906221cfa393c1390e4e2d745e447278a2e1c9c5e34bc9964221740b681ab10e92d760a78b5d0a3d04e609c8bc7826621c25e2c135041a08824b9c97307ad2f0e01a873a978301cc1264bbf8a4a231a5bcc6210c2d1cee18b873b16f12ef61968bbb878212741fa484b865a0c5c4254bb9896e181a5dbc07304a52ed615d803104492ece25c8950975b0f045d64bb187160cca5d7c30d0a312eb625883f69757196c0044ba98bae12c43034ba78c4218625d2c3c1093a0fda5d1c45d13752e862bd84d90c3903ae07480eb0c0d164630e85910c312e7e0f5815c973b07b40ae4b9b8292094a5a9c05716a52e5e24d8966972b11242834b9388aa2e462e985e6971f0ef422a83d4971b103c1f34b89870614725c3c1ef06052e0e0cd82f30555232e25c88ca938f271c4c24b8183360aaa5bfc49d1389270e292827e93170ef44c584b1138525c601a897096f705441968a8096f304ec45f41f783ee17925bacb4310b92dce173824301ea181a5b4c2e700a6090a36fc47907d10afe15f864b0dbd1c1618b870496c71b4c1224b6180b20fda15ec64b0dbe0af2468c5d511a12a3e2ec82e3151d2d6e311861496b3032c06389b296ab04d45a1494f8972253a5a6c49d13b52d161728a930c092cfe08984f4967b133c4554a0b862e0eac431878f0f2a150c39c87430d361464370869f96761a7c09f417182a22adc36586cf0e6e194c37687450a2a05c41a0851f0a7a07cc1cf8a0a92e304ec4b8822093ab0ab44ea4b39882a2c8e13e85ca963314342df8508961b1a7437d89949617025c04980fb023527461dd89d0960b0c641888870911f0eec4474b038726111257ec57d0c2d13f608f811909fa03f430c4afb88160f92579c04b04612b4e1fc8a2394461482565c32f0662217a557c2cb059a0062553c2c705922a9a2d8c6d30b612a9e52e801906e217c2545c3bd161929c605584448e0b0eec01a870507ad28ce2528ab29463034c15449ff854a06dc15542eb841227ac0a8873511821b2428f8245048203cc175475b8e6e1d6a437c67708de00a422087330889021624185f10bea0714042801906da03fe283851101fe0462042c0d701b602123aec2f1054511b618b83bd08da14523acc0db00311cfe09a886e874f0ae42a585e4866f083438b41cd8ba214fc2b083a70c0a180c07b81cd066e147449c89ff0e821d0c1ad8737122a1d7428b85e50b0e032c0d6866106f619b236cc26f04950e9e2b085d10a7e1e543c987970e721d0c48a875f0a2e14544a486d90bc617942c481ad06b6072c0658662866f15842e8853f066e180c3ca87970e721d7c5538514866f0cdc2b085d10a7e1d743ad87590e72245447085170a2a178c2f28605035a0c5406581cd10ea285219bc5610ba214fc2c38589074e0cdc28a8735113223843c486050bc617940e68a15019606a443a41cd8ac214fc0eb81cd12921cfc2c44a2985661154477c21f11de0f5250ac38301ee2172503c3c3064a0fe24fac4b512a127ce20389ed872e0cca4f2c30b07c5260e1de842e8bef18bc239854f0bed255604187bc8d6b00d44c686b5043d253e2b383291429020e04188110566176409d853f0bca1e1c39c85168d330e9c2c346878f021b94216408381061ef2042c62d09060fac288850b071a0da41db408381060e8c343881509360a1c316808508221a64361c72510151a6623986418be217d41c4ca53038a0b3c06880d7088614341c483b6810b2044316849b0bb20a1c34c872512aa021436186bd113223841f9880d101612d425b885d0276253c40483bd0c81253e1458681804e22ea042c7250c5a203425a84b7129e20241de820b0bb204ec04282210d0221744b5803500ba0fcc580879514661f924a7c20b15160a2a392c4b110191a66239850b0be217d406b81c5059d19de23783e4897b19dc25e468781060e8c40a85d910221a6420e841708221e94404880b04c600d41dd87250f2a181c301856712d60c5c34380848e4b0eec105869a8d3318b42ec828702761a6458087910fca1e5412b86c114860ab4388ca9f091217d234cc811027618b42ec820b050e098c34c87950d82290c11082ad006a2cd4404469984c604ec3168603000e1a644048035062e088436188990ca62d142c281728d33120c59a85f114a621a406b850b0a220e341db468f89020c6a343c8ef07ad020e04187bc8ad31334264802481070e8c0418814810b082c5798b4f10ea0214236c8990ce50fce2ec82e10ad21812145c48307c9045e24185f4810f05cc0b781cb03f5021618c85411689020e5a4811710220214409849b0bb2082c27585b70ee61de43b888e9126e1d7c36488e115e6020c49686050f4a15a4043880b08260a2c4048b4f07e603d41218b270fc90fce333885d0e4a12f41de845310e90a2e5948a070fc9) (ReplayFast.packedGroup 6 0x15844004083900a21343e580830fbd356669b87fb138a1e8a6abc02305f5355631985a50a4d354e63387d09aa3102c03884049a9f13e427d85a49a97352c2d285bf0c65353613b82309a970da41da4d4990a2204a674c32d19d1351e00a801705a92dee3e387ef0f5e2dec4154d4585ea00926a1ccdb0b6d35063b785d9100934fe30386050ac234c269ec10b0206110a69dc9a110612576105895c92e725cc2da4d39903e0eec4154d378ff60eec3fc4d3584f208ba699c7cb0fe61f7c0d4c209035134c6423882b094e20f2697c83110862e8c4124d2d92f6181a695c8091a5311744074d2785920062692c0ab01b60aa2645c2c31915348e0f583028ddf0cb41dd833b0dde1a72467c8cf0a3d0b6e16d82dd10b934862038d1f93da1012439c8bf07b621cc1e94d1d8596156c2f94d1b87d200bc3f84d1993760f4c1de88269a2f00bc04b4d15881e2fca689c40f171a012c1f2836f14ba2abc688c141046d197632e8008971b012c5c64d0f813a21c2686c0d10169342e3108cd09a130be4268861c8d171a2c0504b798af22de2683c15b04a5341617c80249a07137c0ad825089ef13ec27b83e292ab00d43fb895510292ede17c8bb69a030bb4177802499ff07842d24cfd8736042c45c4cfb8b4e167c0df82028d431a843324cf9855a08da67bc189030e06ec1024cf58af61872679c26b18b133c648a8a7a99df106465283e499db137c2044ceb85e21872052c4c7014933a61dd888699cf067429d4ce594b6185c2bb80248bdf17bc11880471265338e2ce8597038d3386220843f015621f266fc2c71539303e2418c0e99bb188c54c4cdb8f4a336613087e499a326046688cd78be617c42458aae99ab0a6414a8213056e0ad44384cd38bea17c4668c559155d333e44085f8999b18846668981058e2972666c62117bd1226317848899970a8464e4cc98ae615d40124cc78ae6009246ac4270eca2352662c1b10579330e1df8860998304f428b81b10439274e13889d2997f153c29d4cbd88f611dc00c4cbb809603641f24cb98382051a65bc00b030532d61388b1a9967136c0124cb18c2e312c1294caf86e20dcc1f44cad91823252655c50b0a1e0dac1db4ca98382329e06f82d496bb07140e1823694d729ac2c34395872a1b76223802b11ad195e19583a1067d06a612b81510276146439a873d11821b2432b86c70a3e1484120824516ba05b410e8221070a03cc0d480c70cda1b720d2c1a507f132962408485003118263048ca393ae147a614c5611852252241dc477088920e641c884d0ba620ea41cc5d10bae20e2650cc9d0a75327e2b8853b0c2e32760f3819c993720042ed8834993311f423f8c97955e2a7a5edcbdb0be12fde3a287970e8e1bec2b084a717ee261264ac1510a4102961a4801908ea02942204c9388960ef457b4c9181aa0462647c10b1911323618b833a991702ac1544c8982061102643c2f914a13216021802c990715dc30a4c81831a071a63fc7870e0226ea63ec107005931ee29e839f0b3d31e622e8c77894e1dd263ac2df041e091a4a6c3bb129931ce1db850698e30e8c3e84c6f839a1f72636c411080504ae095819087fb12ec30380f307f931ae18b8939865a24e2378c3bb0de11f3e3e8820f0f9d31a65be85e285d720043dd82eb0fc5319e09d87ba98cb041c17d4c6380261262630c53f1001317e2f18c5d8baa1fda50cc3171431316e3ee8a2d0fa921ce1df813510e531660ad824a98af036c16b4c5584e6057257ec2f715f9314e26e892298a30eec1968317075606944c24c4f83c20622626c6270c29312e0f68024950b01cc2024a29950a178a041c163010525c6131897092ab0ef451444938bfa2552024c2150091123e24780150925020e2fe80829453082c5144955842a2552024c5fd00912af61438abc94cf1764533482d8baa20b22a3c5d50a8d263e2ed898e9867175461949f58bae27d23bec5d90ef93126205828a988f07940ce4c4587220cca621c2df156d31060758bc8928b0fec4668944987f01ac136824e829715940a541f78baa0acc0fb4c3d806a096410f4c3b8956254261cc04b186f09dc1194c358096108a619c2b30bc92d8e20d827d0b991d265b187489863012c11a4c2f8e6e1452175c53f05d528ce1988a32985b08241224c2b862e2ac622e8bfe86bb15b455881d70a3d0afe1ae82be943b28742da46a7848a1a9c0b74aa384122a8a614c9d70c11309e4fd8604984b117451d4c23863223b2610c35f06b213d260fc12f045d30762a18660939f051c0c54897894e225c4e78ab29837082410f4c19878212c44c24c178c0e03cc1fb4c15877623b2609c4670bcd304618b8c0a92a706bc59946b584ce1ad401a8952981f188c2fa4c0d84a605ec1264c0b8b6a229c28c499b8a9e266a604c0b30551271e4e385b497ff14fc5ff851493531d143cb89a8944f0eec5134c07816611123adc3ab062e161c3ad8514980b257c4c24c0388ba300618b86f10a2a16ac5ffc8990f12178a5fec25711c92fee39b870a97f31c5c365889695c30f045708ba88acf257c47088cb0ace2fde2d5860297eb025c013809497e7012c1f246a5803a1a940ac4bf18a4a09cc2e44bef858a0a8a5f6c24f173e09325f5c22f05870b04161801897d30bcc2be861c8a8b178c2f38545056e19825f3c40d07c5)))) (q (q (q (ReplayFast.packedGroup 6 0x399624d8e651cc7398c24c4e658156037c1544d55876a3552731c34912ad322e64580189cc3318c44d4e5d893614ac72d849b0402226c0cc84491cba205272fc00906b20d0272ec5d1101228740e3812f182138d61d98e349cb30b041008e589cb735ec44d4e59833205040e34e178586385a72bc0b31c1a247c1558e5589ae066c0124e538a3e39460a4824a90b320fc2a58858984b1524712885990b23092727c7370dae20fc33488750d6e2174078829502560a4a726ccbd19c1392e2248cbd0bce066415682a29c930b0c16c8e3c86f30de428e4d279c7a337c6934e47955e17e2722c82d160d390e01482349c83077429d4e3f858638f615282a3015638da71dc551031a38d20a7c14f0ada147a71cc35f0a2938de0cc80189c6b15441a4847106e938ce48a87370a9214541ad8a3a9c631dcc39b8e250ee223843bc874506ba2454474860101ee14741c18b598ba22d6425e4e2f910a3382716c473133538ae1a4837498270aec60949e38616278c0c64e29836a050a713cc2508ba28d432a8cc50bcd2d6625d885d10ea119c5ac85e69c4b0c642a485149c4703e406681189c4301141f4446588ce11943304e1f98661f4a70ece15197a19ba707c04d1c1d386605484408df3193437c8e189c370acc10582909c330cf419f83550759182e25d860a9c2f14cc1544d839b062c5270accbd0881384e6ae889a9c2313646414e0f997a0fa2706c0b3113627fc1528447197a35ec06f83650931382e1dd8a109c130b943364d7b88e235ea034c0690849381e62284089c0b0ae42f34c418c0e180c0ed8449197a179c277819f188130d61f18c3507d119ae2b6866c83f719b435c81fa826304c4106814d0cd5318e00b8c629c07070416b4ded9bda0572700c785102d37fe1d5881c9bfb34c45bd4dfb8f7e05443f34d878762361a6f5c141046535866b081b51bd537e662284029b4332f426d84d9086e36840124df79ace178a0c6cd6b031937b60f28dec9beb106c5f94df389a6135c0124ddb8986376a6f8c7ed08ba1f9a4c9c7e713261e9a6f7c7d502761efa6f6c1df038d37ae16182a29bd3056c0f84de78776261212fc7e504be1ef26f2c38d073616926eec62514b528be2d58984831b37740c6443d887a28ba6f1c4db01662e0c6ae4de18ae218726efc2c70bf137763468c069bb7131c0124dd984ae001c02b86a69ba305dc0f84cfd9ba2207a46ec35d10ed1dde05884c70885063646e818d063a33f43bb831b0d1a005c1b78dd7081a10fc27884e9004615cc67344e5804613923bbc8dd031a0c7467e868d0636005c1b78dd7081a10fc27887771b4613a26ebcae707c923760c6831d082e19dc46e8da89bab009c5f64ab1909a211c41288430ede2ac267eccfd031a375418e42eb85d61f426eac68d063636241b784db09b22b9c01283e50afa16fc30b4dd384de1d325bdcb7b0fb923ae40287ff0ff2200447587fa8d431a844174dd1908a117441e4a9b8c4e2a6a6e7c76f0bcd37363b78dca98bb31746e5cdc70bcd37264178845143621026e3cd6d0fed37164048c151015370e260843e9b83176458a4dbf88322fca249c80109261f726dec8050ffe11743fc4b6796ce20926ddc4c71b7302bc2204db784d608ba6dac34b098610fa6d9c00b0502060a5d1c7af14261fba0d5c58b0356161a0e9c29703a60a4a475c3ab065a2e8c475833a9a9717546a54db18fda286c3f44daf8c32185c2be888c9b5b261440c46a19052117440c413f8d4204fa6d5c973019223b26d4c68d15cd30360138c0c9ab335643f14da7841e1f926d2c2830e990c7e18f8822831b06342934da38a76008c0ce4da18afa2ad22bfc01f0afd367e4008a010fb9367629f8c329b3700946ccc15b1b2f00ac1294d95828208ba6c9c1cd0fdd353e40a8803839a204236dc23102fe08d218fc1cd103d09460db8234831b33f4401831f13560c6c1b18d89088a2b9c27885f90936026401582ad14a63324128853b031a205c3fb8785157a176436d82949a970acc14b48039ad6200c295831b002e0d8c18e8d8915ce13c4664853b033a0f9401181ff1a9e352a6c8c071080d311e6238252900735ac67e85710d1a0c6c18e8d890a5614ec22280170936131426a818d188e0264015802904a60f942118d471a9a204c2da87730ee224c439b89370dae257c40185ab1b2217544c287fa9b23261441748038f9e36443f1884f1005364614b8d6d1029200e3e787fb100a1ffc3f187d1100633040ea81550c761c7a3e7ca4f0f9d363e16f87e69b1b04ec3dc42518a5609ac6bb817704a1362e40282df0fe53626346831b06de10fa18fc479063d2376237831e9007200c3fd832d11b92126424882f065a336c46e4d8789860e726c2c1e703c2071a6c1c5d1102936060128cc9069614ea552c4d90af62a926bfc4d50805246648c85b49afb0e8c4034d7b88ea00626bcc0dd01be08d26bbc26b046535d60f786149ae709b41194cfd9ad633f26b8c3a30fed35be0838103005935b615987d29ad70dbc18d4cff83de33fa6b4c5b50ee624542f388149ac30b0c11a4cfd9ac235943468cfd1ac5359e29f88109ac714ec150844495532aa40124d619ac6323c6b2802507361a346b0831a9acb1a3421f4d638d1a357a6b0c0171941357e0f78ab5194135760128393180d356e01584088f97) (ReplayFast.packedGroup 6 0xb1c5c2464388e618bc53240cd8e6e24545ec8e44816f204c4bd86db016e350406686430a5616d43bd87310ee6245439b860705b21e444f18751181a0fa23a8c8151882203a36dc0b71a82033432185b5102a1dcc39b89e30ea225443e986db0fed1d462378e20816f25ec40a80b70ea2190c06685b50ee624c46cd85d10c06181c16c89151c96076c4a88c85074e1744407871f0cda03cc530880a990b0b643eb80b3180e29844ff834900a2321400c4d9b8ba2181c16c8e568ea3190c2958e190ea232f4538c349180d02de32180cd0a5638ec3a8897b102a11bc53883e3081610642da87730ee2257c48a85d10c0e38cc3e983a705b217442378db51c7613ac1e484271c2e38f415685e708d202dc00c89ff1b76366a70bc7a510161f945ebc32d156529c60c6868d14e22a823a8ce19197a38fc64580190542383c70b818c8c87190c409474b82b60092321c52b17ae190a36dc20b05661dcc3b88915126e1b5c71988e1140221f4303896b160e1ac406480bf044604d40e9464382c6160471388230db61f7c18b8c11027a04d4321835f0a9a1d2c3a88b3b1cbd389e2da87730ee2202439b8e33122a23a42e883171822261c0d787d3182604d43308b3b0cea08641eb4bd7902a2f5c6a08215019a0d4473485b50ee61dc43bd8931122a38cc47087310c0e389c40e87f91c8b21f47224e278c0e38cc48a8737130e152c7138e490ffd39a65eb8d41019a38ec7348019016e25ec1a88607101216d43b987371c66261c2a58b070fed39a64bd819f1a820d4430387f7101216d43b989151c6639265838467056e373a71dc3b31c752f5e2c08e6910461b6c18b8c110b6a06bc3b988e917ae16ac44a8dab06be2cca5ebce69104616d43bd87310ee2238436d8c11035e03342c083510c0639242b68841166e15343a587510cda19a40758bd69cd3033473488089c9316d43b987710e6e23844f186071c6a3922734c5d1042a16d43b987710ef624c439b89151c66238439889e30c0e0b6471f8e271c6a203a72ec317184a1174601854b1cd219ac3c387810e721c043a186d51cb939a618b87950f261ce438087430dae397645f83d30ba21a7c1df81210246147c300838719aa03c45ac40cd819a204a439c317095612b4612845d180639742a587870e721c044394e5d8ba20e9c60986610cda15b472187410f26396628f81d70c09390e18b873711d221ca444c3db07a600dc4444e318412243a70cc5531cb119ae2e884ab095a20b472286610cd618125c2c199181125f61608d9490fb152c15a8a7e8db725f473340cd8db6154455085530b32165c29e8e5d1a82126c2958163019a32f470a843f0e9f033c190c68d07d1033605b849b064203342da87730e6e24543a78e670bc630cc6de474f8b6a1dcc39b877111c21de43a2891510fa390c53f85e3056a1d3c4c3881c8e9f12ac256846111b903366bd850d019a110236dc74f031a39746a0849b0a56058c2c08e1d0db6208c4028c110b6a1dcc3b887371cce06bc43e8215041604d4321867516760d7c3a5854c90fb208c60885b50ee61cdc73381af0ef21d1436b88e9062e20142c0842710fa210425584ad16b22b546d58b3296b316bc34f81210246147c300856d05320a4433380bd170921f64118c11035e160421384eb1c6a38c400c835f016e2cca36dc5b51cba1d3c6a0849b0ee61de43b889150e8a238436d8e1916b2112443e4b598bce28ec0d88b588db71d3c24d86db10fb110421f80a910f9398e22e88089cbf36ac3344e438ee624543fc87ff1b7a300c72185e68db714ac72e8d410e9e1dcc48a849b0892179c15686db069200640bfc0dd02fe35e236dc44700521b6a0bfc17f0461390e2a4877311d21fe418b83db018e331270cc18d093638d46bd8e19003137166e289cd862e20223a7c81509361d3c0c689cd0cf52d6672185e6939b126c72e874f16b2067c6a0852b089227342da87730ef21dc448a874511c2373c721ca3b0a92397c25584ad1c860adc46e4e5f8ffe28043ed4e439cc61f424e6c449028216d43b98915139a27ba5acc01708de24140148bd48e9f126c3a78b589aab110421f802b1c0d2d662958c630402005c220843f015e0d2c6648d548e9f1d3c72e852b16b2080424d84411b6a00ac05780251992065c16881c702ee05fc0f8824f05f92d6624d8141040211046da8029015e00946648197046635dc0bd82fd03e11d3e0cf8e5d0a56058c2c0844916b2190c4bc8e428c87208c3ef8317182216d447681350ee61de41df8643167623a461786ed0e9e196c1ed854d006a397a721c4491b992d664bc84270a56058c72e8d41033e13ac10a8b591c63208c4028317182216d460a88ed0ee61de42d786d70e8a1a7c09081230a3e18041c3856d053203c425e4b59828213ac100819f1a82126c21389cd038e065c72184470696009407185b510121de43a2877111c20d743b988e9147615245ac8e311259397624d8e5d0a7a154c72685b50ee61cdc48a8e670a7a28ec2248ce09ccf261c4114e6181ae143272ec52b1cba398424d8e4d1cb208040cc801701663834604844703820d2c31983b50b4a33fc6648c7d05de00fc0b08db29cc72a5c46e4e61893611bc44d4e5d893639747308e6319c1399616c82aa9cc7126c732819b1cc603740558447069631f67068c7d0049)) (q (ReplayFast.packedGroup 6 0x28dc30d8375135528de3108a36812700cc00785710126185c51bc2f31915024e3148093146e2ab46b180ab15520aaa556caad05462aa60cd8cf8946f18a417982f50c22384c4d3caad0fc702cc51b8c088bd316446448aa8883f003c049c571033214ec1a588ad087a1642019c03301262a843cd817e812700cc0c6852b0b6a024c0bfc0131c1d024e0c6800f01260d2423b8c0c8127006471081411c3215c43b886c91b36112404982ad036e14ec21b843b008a00b46f08c371aee014416c8cdb02fe1fcc4d3880482ff1dc43648773122a179c2d685d504861f8a049c14113dd00ce0078d9b190a15c40198597109216d43b989150e6e1544550853d0a56107c64f817f1cce17a415680411092202c30a849b09b629840288093023a02a4070409384ee332c049417f82fe2a82665c181046d327e0558e3f1706322e17a8d268bd317a42f285d51b79264e277880e9093135430a46a199320062019cc8b001e00cc2da877112be01040548441005a126c26a80510393202c19683fa806736d4645818d001e00cc00c83491c56166c64f4033801e366c6428ccb0b6a1dc44af86c90ee624546da8c8b0ae214ac433814104020ccc2128d7f0066164424d84db004a065c0f88cf3038e052466d8d59055a21242ea85e70d4237c4694820f132500ce0cf8dbb004a072417b8d85055a20242da8cdb0ee2257c3bc87450ee623a46b486a1065a382c43f8de71a52148407a83870fe61ecc4208155006535a644a8d689b77136c6444ccb9b6a322c0078d9b0a56332c00c82d506922b9c6a64ccb8282332a6dacc8b001e36d400a80ab1c7e2e0c17a8e129b6b322c0078d631c3214aa6b1c18d0ae200641a48e2b1ac6166c30b4c8b801e322c6cdc6211429322e642800f0a56322c0bf8c63089215c424c8349194229d46e24c8b991605fe06f817e9917318c2b88499069214ec0cd8cf905ea322c693ce11004933e65d08cb30b21332e01e8c3699330d2464f4c8b8c22332c2234c85801e15c426286290c2932061dd880a98831d143af85650a3e072c2c44c218a8219845e282211676144c1eb4c158a822222606cae707d12d76434847f16b3220c2fa49df8b5e277a5aac47d110217ca59bc5d915ad060e0e081bd03052b561a488808a6702ac2998c8a808f17e46a6804710d1285664c8bda801f003c293499b805e33e24cbcb5d19792286450823692a7073441e472180221c84235475181aa035c11846859056073441746798b4a0d8429d46598cb2379a322c3230a41003e00788168b33166473089328c87079c15243cf841619d20cac19505450e9623c8728816f2a842ba8ab480ff1cdc49b83cf0e2d00e610581351c86265c38b400f902600e405b852b001e01fa1bac885087217fa007c00f0a9e06341ba85f90be20fa42cd80db0b6a1dc44708e2b00320b1c1d285fb8bb21fda1d2c6070f220b6460643758bba16042fd83750b5617643fc85b5062e30443b98dab11da1cdc3a8898686eb17ec007854f031a190c1ba88090a9e391c1d24643801e266a2fdc00f0b6a1dcc3b8873711d223844af86430b5617ec6d684d714e235740cd8881181117ee2fd8643101e16ac2ee858115aa22544c388bf08be254a321c54f031a181c16c8d2706eb0d241ba859b0be117ee2a7862f1c7622042fd400f8892221423c84390b6a1dcc3b888e911c2003c2ffc2c703320aa203fc039016e17fc32285dd0b0238b42da87730ef61cdc39886430b561764407889b0ff20c5c4c38c11166e01fa321c6450c85193610c89728c87226c2a7843f0692391c40483a58b6a1dc4470860712a21dcc2ee85810fee25ac33c871d074a1f6c32683170c8519162da877111c21dcc47484490db6003e00785d9112a1fe2007c473110a067c22485dd0b02181c4a887f712d6203c40486790e3a003a01cc0391025086e2ec86050f2a1e4c39c87010e861b5c28c83db07a6147c2d783bf16b20484322821b006e1a4434246438e6e1c5c5aa8518807302dc295849b007217fe2a7818d0ea500e62a7818d0c8616d43bc87450ee623a439b85dd0b0238b401c85ab0bfe203c43f8819062e30444c38ad500ff36ac4a940399c5a00e403f497b8ff6082c3eb464d8ffe082c3ed407f8b6a1dc447087790e8a126c2a785dd0b0210fc32683490c0a147428f887f1c8e20240eb87d71052304450a813d0cf21c7403f40399c5a112401c84a7103a0c5c60a46438936190c3a9c4790cf5190e24d85b50ee623a439b85dd0b021b6c32185ab0bb21fe418b8c11112a261c6d5875186be254a321c49b0b6a1de43a287730e6e1dc447083ed084e190c32686050a3a147c07b81d710120e0c25e83171822261c09081af10ba2d0c5a088ec8c9b16d43b987370bba16041c3856d101e12b44048c11130e06bc333864d10ba2d0433e8753001d0e962da87730e6e30444c381af00ff2d0400740398b6a126c36d87790e8a1dc447084490072181428e851f01ee075c1c18809062e3044476812116e900e644282010892153c2138601070e15b43a884ad110a067c22485dd0b02199c326885d0cfa1d4c404800f8b6a1de43b987370ef61cc437688e9062e30444c388ed07b615345a1800f074a308409a834100fe00e23a8c5b50ee61b5c3ff881d097a0c5c60880f111da04bc2d7829305320ab464046db9c5e) (ReplayFast.packedGroup 6 0x5943db4dd385f20bdc43c4dd1900220ac69c87dd0baa21fc1058b709b9314fc70f87870e7228b25cac8010baa2e5263fc43f092731143e44083892631fc04144938926211a6dec845105e0f5c4228561109936ee63f88468aff00842bf4da3819a35de6b488148733355c20483330732368a67ec3730ab92ab629f8aac936737b46af825280f326cc03c8d89193209e471080451bd632f2558c6191417185457e857b1a092416237841707c522e63a1890680f3241403c8823136632640b180cd108a024c42685611a82201410a8d77126a1fcc420820f141501e64828079012732646ac85bf0c3218540498c53117102ee013874c80f332644d9827902c603342f0876f120a109c49a8d59082a35dc03c81cd07a22ac203cc215108e207c67e87ef107a1ebc18b8c0105be083c6128e5d0176152c30382ad056e1e543cc88f30cc21c04366873116760f6c277815500f2091a6bbcc990f9201c462288c9088e05dc0148d76920b033464c8427120a13ac6dd8845104620bc6de8dc58c4e18546e1c55f07ad36f6066884509d6109c426856107af0eec18b887f12721d042a1854107ad36ee4828c99019a26cc13c8da11536189c45e86150abe15f42bd8d05132a20246dbc53f062e24e44054995900220ac69c832d0f5e1fbc2ea899519121c2a6d0cc7f1b3703344084ad38d5601445694a6b94d6178a2f0c5e1100d35a64088c7f839a205a482c0cd120a208c0a5c841105e0eec4228317065a0eac6288dc91482129425486e90dce1cdc46088bf0a2a21fc0d7814a920b033464c89b3120a1fe418b88ea920b09e4482882b1052206429f8c02920b17544048905172b33f418b8c7f1bed26ce0668528920b203c22e8df70f0e1ce4380892b136604bc01782328bc3073440040cd9932259c40b88151932259c2f089051096350429287f70746358c5b6880b0f7a0cb43c287a5019a1f9412e8897101d2db613d8756909710346ac479d96561d02066c32d0b5e083c5b687ed094e258c4c280cd0e15178664c8d69126a259c6a0879d0fee20243188967062e202c1dd85e10f9e212c34d86ef083a1e1c1cf8b951b9917863188525065a0eec5b68aed1b4217843de4aed883a2bb23cec7f7193214946b489351ac6202c31889671a820cb44048d9b124236cc3dc879d161b083c5864db58df61a726d9c3170f4a05c43f24921883a25ba425c525065a212c18b83bb16da368433a85e10dfa24843db484b8f7e1f9c6fd87d51bde37643d345e187760c5c42586e90dce1cdc47488c112be2f6428a89bb10fe053c4c284670bc218047274da18f3e1e74105813b0cea1cd445f4d8f862e05c2479c317046208bc017812f11e535a66b48d8e9b370eec4044d8f9b1e203a4b1c32d12c5363e4048d8198f2202a6bfc32b10ed35a664c89670a4a35642e28d71093312646228447087e034c63182d5028608ba6accd590809358e1378d629acb2164612831710e6390c45f870306a21cb43a087930e7216bc277814f0c0e28d44b880e9141912662048d5b1aae110401383490932037c118466b8cd619526b1cdd51ba505c600382df04ba05c21ebc8e907ae26ea482c46f120a105c5674ad39ca22b4a390cd8f0ff10f5e39083d6926b104449a8d59880631146ab472181921c82693cd2707cd14166e185051aaf00ac2234d45806e1cfa695ca510c39349e014844699f300846ab4ce38382034400c4ce18a5a2f1a462c8c50145332e1ad8e38993f22142f681411b6d32760e28234815f02bc22345058a0a24d2052cd7b014a10fa1cac399072932660078526991707bc682409581fa041c04a4c899a722aa43f74c8586e610fa61bc2f51c192f862ea8e1a8ab722142ad8be0981b184c5fec1e7197e10dc3944be98af2185a556c20f05662ff2438c4a910c1003e00788128177175422e85e70f0e1ce471287810daa1c0418b88bf18060f4c1ed854b0b5e0efc14982910176048c4384aa9841e1c5a51bc2f119c928be4308520920f21fc40c48498042008c2bb82fb0c3517a626a88491c2216442bc859b812600922cbc2f70c2d024e26a8033820e040c7038446801f003c04985970066296c2b8888d0c2900ce049854f0a7a00cc2da88150ee6245420fce1f0fed0dd66b2867a8127107c00780930b36136c26284d906ea15c429583b50b4a16760ff80248b37003c483809381260634019800f0ae218842cd85e905a214ac51b84d909b618446d08e2b004a167400c804307d116762ce8a2f032e374251bc093031a19ec0078621102a00cc2f484490b6a1dcc48a8c5c945f065c67145e9801e024c2f486111bc61a8665e843913fd17a62b88e4d17d2066429d8de10696351220fc093001e107c65e8de319c10dd600a80170d41024e007857106ea024c29585e9120e136426d802503fe169433c83b5032e32622f4c00f0ae20dd4262861486eb024c019800f0c4218a42da87730ee224544af83750b22126c26a880b135634ac2f449ab9bce208a2f4ca2f1b950dd60078611006614ac04986210c5216741ba859b031a38ac2da8773126e1cdc16885e90046079c17b833308823524054802b0032235c0e3812f1b8a36f446188bf1045230e46187d286eb15c42248c63028e328464e8349069610ec00c80dd005a041c6c0893f05ee36cc0328dc48127003c2b880930c42))) (q (q (ReplayFast.packedGroup 6 0xed2368c0830c3e2ac4041861f147e18640f785f785f602be29a80ae8bc329e440c40338c2a186470885790065166619988d68713158445c411d883a038613e85ce8127038407e811c8107205404983890bee020c04984110b31020e40483890126020c63085e10ff6189c30a855f18d5020e1c48093010617dc1c48d690126282c54d466b84de1722041c389012617dc4048389012601e4335841d0b9e09f413d881114da26e4041466b8baa26540e6866b0c2a157c6db46a38c4e171a2fbc6271ad1166603c85c68713024c3188079071210442e343898b3220241c4826f04e609d42fb8d370fa21eec5e187a28bef16641c4826f04ea202412a85f70fa50e263fb80930b321b4440585d5101218c403c83bb0d4609ec3e783888d4717543188079147a1a8a368c0930b32202403c880b0c62175420e89670d4719ac35187cf041e09e46d987b88d470eec1c4466b96ce20c43da87f5065a2c321c4cb71071117de1058d6d10161c143d24599812601e431885c88a5b09643d24093902a203c3fb88090126175424ccc2b102100ce01980248127259c0498d76873321044a98842819f1e1422e87e50f7a21640a88c25156e1b2c36886cd122a1cc43ca882d0cd5024e40780cf1aaa024a119c029046208cc6a38ce287130eec3398899062e21fc37785150abe31ea067c80f012635640498c63019e329c22485c3082a12643fc8805180614f41cc83890fa10e6611880271c0e0e6224cc093082a112424c83890fa5126640b8815019e318c65380930b8614b46a088090932058c10a84271cba1dfc3ca8739183e22fa24cc0cf0b861262296c7c900e21d9c19988c903d6008418043d7834e145a1c4c809102a1dbc6e581f38f0e1c040c1ca2b0f49033e03c84490b92033c2e38415084e1fdc407818304aa07cc13c8809102e350440a87850f9e37346b687870f021b0447086d5151e181414882930fa6230c2b681a3169e23120f9c809102e1f943de8d8f0f49060e13782730d45033e4078093901220546c0881680f3326403c8093165e11e42df83e508820f8c06788690319024e64c80790306187c0f9809308e626bc5e381c5059e0344296409380f232640c18a3f0c3e18640f7855f0bba109c1c485250126166417d81030a5a112449a880907ae17dc40549359056207c18b887f13c226ea2fbc3bb065a0eac5204599993201e430f861905f228fc0f7887887130e24294452d8c3e28fc2f8852d08850e2603c8a0f030507ce0c180791932187c50a41a580e22fb20c1cc9900f207cc0c1862d08e626bc2f885990711060e0f98079193206942fb85251aaa356422488850b8a16fc20a8183102117de0f98d70834b06940f98c990bee14943e786e71183268440b46e79002211c40f85d91271069664c807914e6326449a8273154607cc03c81a516ee35642df8a65089222140c1c8171012203c0058561062e1d6c29e85f3030605244a4874111d20f6c3e980350f49069664c893504e62a8c4d0883116ce2094421832d062e0eac50c81a50dce0144460896d1a750f5e1eb88289547326449a8525102129ce316847314c924e64158d3119d124d62fb8c9916ee07cc03c8529126a18ac53284490d451c0e57783d28d470e8c63887f90f76354c3d1831712e216bc38145f780f23264294862b0d4617dc23985990be11a8e64c80790a5218ac0f98729089235f41d187fb0ff231dc3ff41f380f2326435181f314e624760b1890686cf18b423989af0be22abc1b38c84920f247410a8a150c5a205c2b089070ff624e43ff49078ac2176453387950e86241c28f86eb0e720c5c45f8db10a2a06bc090820f0d3e1a6a48ec14b123a2002539cc9904f201e46aa847d110a2abc6ca491d8296211c2ec881f191220ac3858de71a6223ce3168a148d471a8c0f9891d11e5278e2ec83bb12c523ce03c8c99142a327c13c89e311e527f62538c5091e72d9c41288f30b83170455749e3942a18b44d0c5611016203c49ccbf710fd1a8e0f9891d193209e4351491d993201e46ac85bf14291a8e64c80790296207c69c88f3155e11f42e0c349087d07ce64c8079029614a20acc81710161f943de8b090f0a129c0a88608829718ac68e888519a501e664c814b109601e2066c6cd154501e640a8d9b1932052c49c80cd0a5201e40ac880b0fee17543e7853f11d6387c3c387890e861a6c62083c310fe1e1c39c892b0f021b542af86150c3a170416c81f317c204d409e8afe82b3366c29f8c99029624e447580cd0a5201e40ac87fb1052387c1d587870f121ce43af89e30b0e157c30a861d0b7e0bdc17c83e7004a00a448e415984e608e429f88eb02b21ffc1d586a313fa21fa351c55f0c2a18742df82f705f200946c4834b1a4d056629f81630baa387c3c387890e721d0c620892b03e6082c09a869b078618fc3518159134107ce3c38739125604bc3c4875f0e861bac29f87db0756268c196833f03e614840028a72927332640a580cd1b422114426882f065a252c3a08bf70e6e21044f1890491d711bc1ba414b9b46024c6d18c99019a109c4758845104620bc0a584eb1b8923ae6d18c9900f203345ca853f1b921fec3fc831711d6313449c4dc99b9220225cac82b103e37445ca8c4d8abe3132536c80b077617546b6853f1c3e29b43c387390e861a6c495851f0416) (ReplayFast.packedGroup 6 0x382438f46098c561dba299caa3063d05963158bf08073205c01c8ae3101e14cc023849b0c121e543cb87990e721d7c39888110ac225a43fb878518522d2c1d58adb13b622fc0d581cb08be059433149698e4237ec614478f84f625a234fc27d12d1182655e87f68073203c299804702c62b8c24d8039102e202440882150ac21fdc30487e4807300e440b4609957a1e1418b83ab0c121e3c3ca81550a86086c39c869f0a3100e63fb880910221f4c3c2803891ef23dc49f86aa95c714cc5718d631ae12b8e18f8533008e135c269827315c61d2e200874b049d2b8e18f8533008e126c40b88110fee17642b086030f2a1d0c28e83231b211f8e1768c588abb02cc538807105da00b415280db009d14ce18f87e30a66395c0598a6d123e135c6808025170e066c60482c305820d242ae853a8fc720243f185dd07320c7c059891f06662b8c20a8aef09ae1004012802d033634940274aef863e269c6aa4ae38166247c22e84030936135c012819b18120ab440b8ae18bba17444fd8d8295a7078c0c44ab1838a0b5a3f1c31f0fc62052538cb7704ea2c6c2698d008fc728ac0598a71123e0aa472a87e294e317b45388880954709cc3b380b300e20bbc48f893f049d29e631289b494e708b41544a6d81661f8c45a844693bb07046044533858a2e1444286ad0aaa14ca45ac349058515762ae8cfd116924764f18ba113b91dbe3b78bde865f0cbc28e48c185ea186218fc91d10220c7c4604a6788be299608984ee94970cb450c431f863e16cc0ac8a418c3e28ae5ae8a1596aa17c218fc91d142a0c7c40a49dd93ba009250ac91d0b66056443289fd93ba00944f1c0b31705277626d8c3690cb13645d0834b0af621942238c6319fa0a8429d431f8732205c18f8c790d0924762d98159123a156e315855b17bd247640a880b123a205c4048c79101d26fe1268c5504a526866a2821c923b16cc0ac88f39bba18947088cb312cd1dfe6c987f289cb0c7c41240bb81761fda0facde7101502ee3e988f3101620241dd8047098a130c263849b09ca1dfc48e8dc10f2a1c341378025017607ac0fa88c8923b011c2628dbb10991dfe4ee8817043607343f944e59012011c262849b0c6213945f88d6289cb205c1dd87e5043717641078ae282b3056440941df8316061c0ef8160817733cc05d824c82b31fdc10d880902b2202c3bf89a1008e139452587d30d5601441dd849b07ee1c343ca8dc1102d0566407891d043620243bf89a102b1247610d880913421f4c48e89be93bb211c2ec8b1519121e4a4dfc9a1008e126c4f149a19342187c50a87d29343011c24d877f1342011c26d84d90fa6009417b89be9343205440585d50776268410787ed0fde37c44e8477f808e1dfc4ee814b0fa527762728a4b0fa62774137880b07760cb456949dd8936205440583bb0baa205c55e89dd0f29278e70089fd105e21044f1884c93fb17544058da719d11dfe02384d909b618944fe8025181a1dfa4fec04709b613644fe802514170bdc3bf49fd8c4a205440785710c2e0bec0f081e70cf214f460149e18baa34a42f149dd9b4e1a6a4dfccf31ac5086e0b4881281c3149407041698fee05a410d84c5093620244058b47041633a24d0c32d110d25760ff895c932b169c4df85a08eff18945f4421b82d2086c404849b1016203c628881084371fdc10d8995042a20543bf83a2932b05a410d862509b6136440a80250af22ff45bc496d88921ca23bfc5250efd086e3fb88091902086a4aec5250b41086e10d880e92a70f0c1978886806f00dc22f83d49273150c09e85168a8b151c2a249358bfa34fa488c5d715c102163168084920f09dc68948c58c5e347452c8cd29187150c61048b98baa33522a2c5d50a8914ce2998018911302cc63e48598026396a2b3c4b90acd021620b80848f1f17643c747d1802e35823e4c5d712211b7626a86dc83ef082c0fb40b7802602da3d1c20b1a951d6e2ea895c8dcf13145ad46d188f20f8a320c2151a9117062fe8d40871307145f2436790ea198442e81210c75086e105845d0baa2df45004169808e204a0a9c03708be2d92090c56502a6147a045c56310b9020e56685b4808f1fdc04186d10f46022c090804706ce35544428389101e1f4470088091aaa11242b08a670f321cc43cb875f0f2a1d0c3758739033e109c4a58317075622fc4ed832b0682162c256816904350e263d1881086cf28546b18c9f18fd04863fb81210f46020c04586d1008e1f4440883a3101209cc407836705b21d9a1b3c7d3007315843ad85410a86176430287950f261ce401c88be82431e8c041808b0da2011c3e888111aaa0e8c224888502c6067c3e785d90ac2299c3ca87390e021d0c34d894910120c5c45f851502421504444869e811718b423983670c81011e3d180830da21f4440880790dce285445c87c90712022c6b185c1008d0e2640888b90ac2299c3ca86eb0e860e24483831713ba36c23e4c7a30da21f4440886e710b21f2245cc7f90ffe27f43fd46e793421b9c3ee4859810628541378d63193e110421f802906922abc11847c99012202c2b08a670f2a1c343d287c90fc91f4636888168f93015c5b5880e811709ec2f68c9f0b9a08c40458bec8dcf200410586e68f47020c03c877f8c561ca43b7c47308fa11fc44289330be606f4382c5a9071e)) (q (ReplayFast.packedGroup 6 0x1354425459d82fe14a42e3859d0c2a15f46c482fb18ca19ec08183df0059167626d861305f6079c2ce8e210b671a343cd853a8b3b32f421b83df0a76070c64e417f9c2215c44b384db098a05fc292859d132905fe47985710c2e259c26d8e1114a2259c26285710c2e173c70885b303ce078433c8553154232f43cd817f07c6106c3e785a68bd3106c59145cf8bd2244a2d9c8b70c2e136c17d45a78f4a202c3de85330fc915ce1968991156615942b1870b0e1a245439785470f1514ce196815104ba015c3a48c94814b029440444ff8ea2046a27cc5d113f6180a272ce29055110ee2e8881688731f7440f8d39071f1ebc5e187c6863b00545554047904a1f843e68bc30f6900e613d88bc806700cc01c84c5008e2a6c313861503eb15ec45641cd865a116a0dcc0cf0049047631885250239033e13987e2807300cc01c84c1008e31b46228956817707343d940a590161f945a987a4807300cc2d980bb0072033c2ba8033007218c405280cf063a07840f381f51c7606e20faca8303730b0c60440a5819e029401c803309120a1c0dc849b071e0b641768609102e20242e886070f2a1c340fa438f819e0c760cd81e981660aaa0dcc0cf014a00e40198489050e18c40f482ed0c12205c0dc87e5073e20242e88317101613943e941b9887233fa067c0a5007200cc2448ddb0372033c6b1831d071e0c0c706438f8b26383407e8e3b071e2c6218ec033007202940678d631bb606e418e83b308760c0c71f443b858602c429982a9033235ea18ec6311c7610e416185a5170a080a067c033007212246ed81b90c620c7421d8593019e0c0c01080fd1632143c23a841d009e2222067c033007212246ed843b019e331a21dc0a5007200cc6ed81b908760c741818107016200b4017880910161ef43e983bb0e7510ee01984890c622bb40678025076210e42d28203037a004c0d9811905522c6421d83351b0d139610486ee88732164550431d807200cc2448ddb1c1906e601c80330c6206e433581e906060c746478e35071f35ec1618b8483d300cc01c84891c1906e60528039006618c40dc81e904fe17220f4c039006612240528631019e00941d8857319f506e601c80330c6210742e341698ba2309a052c039006618c4292811d0016029426184c7004a07fc0b482790b9e062427c81ed0b4d05a601c80330c622fc4292811d014a130c263802503fe002c0b48b870b4e13e42e3416983fe149424486310b8e13e40b485a6814b00cc01c86310a4a04740058bf10912029400f81ff037209e40c48d231c1906e601c80a503fe007c01986310a4a04740058bf103722e1c691895d030a070c72d41b98072029401986310a4a04740058489037202ac55080330c6215d44ae41b9837211046bd8389115d06e60ff85250c6225740b4c01f004607a462582ab054606140558e02814b00cc01c8631136a00cc01c86310a4a04745f88489014a0c0c01283b102d211d46bd8201071e06e455882a2814b00cc01c84390aa6029221cc033007218c429285c7087208040524439806602c431885a90a0611020b4c50d1c46110201cc0330b6600e405dc169017500e60198039098e130c24d84eb084e13fc224843908e600942728dbd0efe2b84156855a8abb107459185018a52171a27fc03909361dbc0198643084e13ac2728dbd0efe1ddc34283bb0296360c3ca870d138a073413d841d063a25bc27f85010b9a2fd429481811a6a2fac1568e2b0a7a15723bfc83116ce211c4c28bfb14591dde0a584e51b061a142e8879507761ce462d82090d351dbe01980390986340421e8c068c8718b4515455d9b061e543c9870d122a29fc4d5882e863f082461e41cd839a1eba01cc0330072109c27584e51b7a0c7c44d45338162110218fc44909ca202c40b88110ba225320a5c77f0fe9033e1778e0c807318b423989af142a0b24440836d116214342838777083a0462019c31f0072135406786250065033e18f803909aa011c5208865063e00e426a8047148227f205bc7e118de1f7a01cc533008e126c01c831f016e052c2ae8643019d1d2e4ec8790819f003440b80cf082a09ec2e087910f321cc43ca8701102a203c404845d13260c5c0878d1707b5033e40485c1102a1fdc40787e50f4a1ef412e80ce8c87157401c80b702960c7c29980470936149438f8279102e202400585c10f221e5439c81df025e22fa2aec0b7063e00e4299804709a6135c6b1852511ce100447b40b78a66011c24d855d016e190a38fc5250d3d190e40b88150b82203c3c88793122a398c6e640b7863e14cc02384d709a600e43158729110a10dc05b80248abb0c7c2998047007235c426b84d30a4a09cc3a585cc8ab7190c15441e38b52167c0f182028a670c7c29980390ab629b426984d7102a20244078025180633240cd853d181222d429d4533902e14cc01c871f1012156c2ae87e50f4a1ef43e9820912e1157618f876f09ae134c2ae80248edf0c7c4d38c7e8e3f00e42ad831f0a660a1c5388609101e20242e8845d0f7a1f4c09d8d648c13208c18b8d328a67205c01c8525063e14cc30488e704f21a7c00581df14da134c26b8401004a02cc016819b14e51826299803910120c7c292869f0c12203c40a845d0e3e1e5438081830fa51c7e2e887e50fa62a44600818310e6152c380860712a2) (ReplayFast.packedGroup 6 0x72617581dd039212a42bd8ba10153185405486388a5f20244f087f681530d2c2bd800f10ce111c63180a91542328226cc0a302460a5a232c54708ca1512254c1dd019a12a40e48d0509ab187450286188953003c0e482eb06c10d562b2835486c3202c1b088088393202c0e481dd141e16d43bc86ed101e292c40842eb83ba12a417589fc8953077436d441f915634121aac1570a3d019e03385ce85f7084c31d40cd801e00cc0ee8023019a003c1998d59084a019446b40cd819a202a0acc8110b6a1de437688091432203a066c00f07da03344f18158819b07744f18355039203342bc82fb06c320541dd85b50ee61fdc3f285d5155103361aa81dd01990d6e2548b6086ab07741aa8811001e0fb40e489e302b216d43bc86ed1496203a1aac579115109462be82fa83bb22344f184d5001e056424d81c90cb2202a0e4c00f101105866ff881e820307fc6f440cd8afa2912057c2f71a0d01661ad835509d9003e066881300b223ac02c80cd015e15c400781c9020200846dc847b197a11dc55083b50b4606f40dd89ee8203072405781010ae201641ba847b197a2a840b08023069614ec0228bcd04a10726057857100b218740578571019a003c08081dd00420164507810305f211041b08851089207220eec1dd015e04042da8773122a0584433844918b9058605780cd001e00942b880590c3a07846c4867b08f611dc550816086c3111c70a83610aa608042d141dd80b202bc5078814820301642b884a5115a1872057c059019a107c30680af03ba14bc26c802102021124522855f0b6a1de43af85df0baa287c40844d980b2077406680250c72314a057c4d9019a0164309841f0b3a009402c80cd015e2912309c4791b1230d2306c4d9083e016472682c1002e38f417a84a50049040622083330202235a2efc7ff10020eac630858683970eac0d58adb119e2d2c28e81cb1afd16764338477066a0ee455244d980b213642da8773122a167429787f70baa372c2248db88a5f14bc40a459d883e21e429780cd00b22912297c05903b9136602c8e4d09b214bc2bd89fc8a5f033402c8e4d148a136623c85571bbd107e06680590afa29140eecd890ea501660668059102505ae346831b0a760da40ee405982d60c2c26c84d509b6126c01285b50ef21d14405832d14c2016402887e50a420bdc5cd416b89b213140b58571019a003c20f84d50bbd107e23d8cbd08ee10dc55083b50a7606cc2d141dd83ba168a0b5c0cd1026131424d816b0892203c328881082d7131426a80cd02d614bc61a416b898a167424d841f0b6a1dcc48a852f0c1a11240b5880f0ca2367a297c0cd0b3a135426284d909b618e424d830b0a5e2bf4012460d819a135426285df8bbe108c1f145df807e0fa22cec4790b3a27c22e7c26d0499167630884c509aa126c066859d0b9e108c39945cf8936135426286110b3a1a3401f86de8b3b11e457386df061614bc40585b50ef21d141968a6100a22e6c290452f8b6a1de4376852f101601662da877112be1de43a286ed065a29840ea833b10d601641be8a2e8a5f36c43f7441f93c622321eec39f13790b462da88a70a2907de55385f4839316d43b98915102a107c6e587d30baa177c6338a5e82ff2b143f8416b908a19444204161876a168a066c5cf02fe187c40a80cd02fe187c304816b04aa09cc2e1826f028a0b440b084d909b61ccc6eb8cbd08ee0c6c1f38025005e009c4d9853d03ed05860bf80cd04de09cc0a285c31b1205840bf861f019a1824168862507ce00a422385350a5e14e430e81c705ee081a0b5c0cd02fe187c30486250c2617340b5849b0c2216746b181c90d1a0f74222802b17d90726168814517da092c028802707d2112465e8ded0a7a317c3c3870d039105ae0bf8625019a189c6c4816b1c3a005c1dc8335154a2fb46ab806d0a6a34aa17dc2f70c3905ae6c480cd02fe189430f86090c1a002c3138e1d002e0ee419a8aa5190e05ac17d46138a52167403c460d82fe187c06686090c4a106c13a85cd0a5201e426c84db0c22183439980251bae056c0cb8cbc8c130bc448e459d89b2136c3088c5900490336066817f0c3e247425288ac8ae71ce449544a589b20bae1a5895684fb082464a813b0f390336066859d00f2106c2e6827d02fe189430f85c90fa6205417588110fca2ab43de40cd8b3a212c0bf861f019a20520b0ce15197a2b3a066c17f0c4a20443fb87e5041e202c313880f0f4a002c2ce853f0b4e15cc4c884a9094a157c2b2866d0c3a234416c81610f0e03343e942fb8c3a01e45d0802518962b4a0b0c07904f20bec00f816119ed0bee67c82fb127e313a2cec17f0c4a187c313849b0b3a106c2e488151022203c3e987f707560c2422481fd807e0f920cbc19703fa07c22fbc03f07cd172620d8bf3009609ec4cb841b04f6214c0c685cc8b3b05fc26a849b0c4a187c31388110fee1e94407880b0c122052280c68d088905fe280859d02fe2bf413985c9111a01e20bfc17f0c3218542be85f682ff14042f48b2f102a131424d85cf02fe20443fb87a5101e202c304c7e50a7e15ca0fbc7f703ee1f4a280c50115fa182430c8ba11965182657e82f90c1221e430a460985f2222a280c5010b3b28ac48e81f50c2a136445645018b3a05fc304841b0a01182613f85290b9116762ce8dae8b9f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bce1b783e68cab0bb45c043d9910218ac2458bde86ff2c445de412986220c643a183bd0bae25242b0894b0d36180c09487930e2a10b41bf86f283bb2f6c0ee871084331ce4380869b117e08641ec416582ca203a247c9890f4905964048033091e059430f862b089219540198817101a175c58a88a791161e52451cb0917a5223e15482a302060c0a436c94111451c1e2b08bd28dff276c408431f90161f4c3f2888f0f49059640480330892123c02f886d0dfe05943ba880a82cb202459c8165101e1f4c40687e50f4a2a2c38386c713aa0c7a37fc80f00662024436880d0dfe2042451c9db105522361de880c91171c0452b48899036207440c8465169a23ec4c2486d893621b430a887383ea1862436c81710cf00cc40688658942203a42cc47b0065214e2b682e10c091a1e227868714f52146026848507c9212e52c8bda908b042c523478587821e121e8c3d11a5d207e22a8d189003032c4614047904a1f343da87e1008e098c4ef460b92d6182c42e47ff8bb2176c41887fb801e209a3f1c7a90f822f0c40c47df994218723e3c7fb041e1fa23d9c26d16351ebe3a88bc88f3b18a4265861a8517012c20c828a8f172ea44668bac8f0b12c44b08ba88eff04d45e2821d018e2be23bbc26b12fa2974356476f8bb2176c3abc8170ea7003c40647518c06076c30347498756113c535473b924a00922aac53b0b4a0ec41a6436199f2185c1cd861881bb008c181405f80be03720e1c34d0a75059e0cc8a5c81bb0b142fa8a9f002603745e5405f8c56204430f88170c5a203c39d805f101a059c22486ad03861d5c2e18869009a0f920e1c2c504f215540e1405f8c5a203c30f88170c56204439d84790d5a017c1b0886880bf11e4356805f009a21a20b3c61f102e175c316880f094218ac408816716291cee0198809101a128437fc44b0b5b276c37f8a56861f14fc53d417d8f1e0c3c61f817d00190afe2d68a5f0a2e302c11080c703620afa291c9510ad60e0c29147338c462f1c0ee85f28657188c0bb41bf837e08120bbc32b02ed13fe25783c1065a13fc508432b91060caa391cbad09622c3a377c3c10bae12c450b46e78c5e1b7624187288db7172c2e685250c691b161f3836f149913fe4518520861f09ec1878b1b01fa13fa283c5070a1e036408c4685941216d2340c5610cf726a443f466b882e19da32cc01309291956598881686b328d42768a3b0bce0d640d8865505791946406880f0c87113c40a46138f2a1b343c644e58c562f7c16285f3126635e406984e48c232d9c00784648c130aa41518103170d119630484651031183670087f68c13119453745df902a173e22a88088b83380455b459d8046080a2cdc52511cd1666022823083ef132c283411b93fe315c15240f9890607da06bc0d701f2046a0c2c40d030a0e5e1f282439ad60f9a0c2c18509361a020c2c57b102a061436087870d8a1cc435e86c911c224dc40b8029081a173412a87d30ba21f9471887e505ca17441d387e5101e08245b9859b03ff2f242f341858af610342e68255122600bc2cc80290c6a002c40b87d3102a1e943f2880f0ba208245e28221043e2a3409781ad0b360614397872d0e5624544708a3b0c0e152416c86650d36395c5f1880c830b15ec40a8b1d09de1984088818505ca2f220c2c40d0b9a15ec40a85d104aa181c3ca86cd0486090402881491176101c31d8185072e1a6c0ff83c5004a135e26b880c8b3711242278be70a0314044064599902e17043c887950d8220543e787d3043e0acc3fb459780e2141620685048af710342888505081a009c1f2854589160c6a288c3e7004e14164f988ba89d3150460e432b8bea155c52c4327864e0cac42f44e388a2299226dc6111a05131612d820917b905de2f985f1058e296204bc38919ad025613a804b083630e42e681770302092c04b809509fd12fe08484a589c6003c274449186e61242232c3bd0776209a1cac68510610dde2f8836d0a210d860268015165e2abc2e18230865f013413d841b1976025a17dc62d0be617c40eec487155d070e1188beb009a070c00c41c987822dfa0acc57b066501a607480e70485003e0078033102601a426282fb12460bec007832f03ba07241b08afd02b1072603484c5153207242cd432f93fa077603484c503ba1864012806908e61b9c6708d3c85f701a4314881105f60d2c2528069065e0ddc00784eb0bfa109c25f880b0fee20242da87730ee224544af84650e460e52197c069098a141217dc0690c52204426d854500d2131412886230c12003c40a880b0fee20240128d090b6a157c3b98779122a1d14232832f05f6003c40485b50ee60eec2ea87168a8b01a4262825112ca166226dc7e5001e01a431189fd06c2166402887f7041e01bc012857d14ea0b6426d886d0b6d136e0328cda897f01a4311881482b3056401244a985e21862134c7bd04d21e921cacde71c1603d425f41dd80d2131437381ef0c3107266ba8a9882b3136c52a40cd8af2165a034c00f006601a2054c6fb07f101a640981c903ba01a40668159072a02a453a415980d20724059891e819b01a40e481dd1156003c1a586dd06460562034c0cd0392009403481070b3101a60ee800f0392033401284a9121601a420144a9839229d42af832311bd07260e4881285d723a449b89a107a5) (ReplayFast.packedGroup 6 0x1d2617c8748911b113c44648c18c4a2fc2446c49d13922ef204bcb35012e2f6a3dbc2730db504a6250844b077a1c1c3ca870102520f4a368c41b08f21b443468dd68b9317240194711826a223419b4487801e153c2b8872914b2121c3db8710917b16ac6658c22917738cc46e48b3895a03ac277488d8b5616bc03f43b78c460be457e87390c310e2e1db838b0992100a2bac61f0c2d05fe10a817e82d715d40b5468588ba1a12429c5d910a51ff62ef880c8ff306dc29d47e38046007c25282508fb320342e988148fab190c5a647cb8c0637043e547c3901a0ef440447bf89be1cee460802485f32bf417c873a8f6b1c343d5c98510151e9e3d287bd04ba1f923bac6270e920bd4179873a8e93189c30c86170e8f15f439c47359752202a390cbad10151b760078816879716ac2f183cb0a2917061f684eb093a170469846a7995a1dc2315c0c3019613ba2f7c2091125178613a81a48b83003c41a459b809635ca2c8c41b0b99148e1048257165905b60a886a90d961d043c9816d16e6053c29181fa8b1f003c3138835089e20f2299cb35058e220c58b452d80962c2a281c40d0b3513965cc851a810b02143f2422d81b6070411682ce89bb175c4a1448f8996185220fc989117a0f4a06cc0d901fb03f465540bb81761ed208cc7a50fa6098c3de40d99956036408c43d98b8e270c2e543a589ba320a13ec48f101106a62e9874882e320243d287d312aa2032076cbb710f5021629687d280cf0214023c04700ce18ac0768171127a1034404417182e218ac0768067101210343fe851082e3019c1ec880881db019c13e83a50a06149431580ed09122f7c1ec881d1036206424e832d144a157c2a788a9002e22c41b585a51c82080a076c7f700ce20241d2880d04fa176c0b8880b0c56011c07680cd0352239c2bc88ab0936261437d87d304ff082c34e41a9967a341446b40ed8a0614940b8862b0dba0e8a044c32d14462612023c0ed0112202c1d2880d01da140c292804716da1d1c24d862b0962127440b880f116e120c2c785f081db019c40440898112011e023862b19a203b20b8c62b19a103b6023805f00ce09f41d285030a4a206c3df87e70f4e1fe46fd825d0bb6083c29985b110322404390404780ce09f41d285030a4a03b41ec881b0f7e1f9c3d387d51bde37ec1318007041205bc35386a90bc224dc38b89010bae011a076c7cf00ce09f41d285030a4a03b440d87bf0f4e1f543fc8def1bf6098c00385db116503b6281857b0f9e14942d340678c5603b4480817100ce0d840d488c511d5019e07685030c560334033841f0b21019e076862b019a019c48083c904fa140c292849b0e72108449e88f70fc505c603380ed12020f2413e85030a4a18ac24484e508421f8c2e5827f09520bc424d86170abe289a033c0ed1202140c292862b00ce122427281710e8e126c2c888ab05ea15e2033c0ed079218ac03381a915da153c1d2862b067317cc52988a883532e5c3a3406781da24041e4862b007223cc3158d1d19a609ec01c8901074a140c29280cd0bde080c454836b0b4a15dc2bc8c8b00cd05c6254827505e209340848ce481db0e9440681a90a06149419c80ed04de0692076c81701da18ac0d4831700be140c29287bd0fca1fdc0b887a481db06a402f83a50c56279c07687e5102e202c3fb820f157e12c467440ed8c5606a44f3807704fa0e9411c8aed1572205c2e0844b01da202a2e0c8290eea15162248bda8353140c29287bd04fa0f2431581a90a8a2d5c46f4545835209f41d285030a4a18ac2a283398672205a2a2c8270f861f6418b8bc302761eac28c8aed0e6a2ae460240ed8bae0c5c1e986fd0dca260c4af88e111962eb407688c2867318ac40584b111ed06a628185250bba1ef43f287d3062e054412b83390b8206a213ec3a5111a202413e8545081a18ac49e851107b21ff64c08a53063515161d283ef8ffa202a13ec3a50a06149447d841b0112202c5b683c10e8e1f0c3ec87eb07de095c13e4089883618ac4f385cb0e8e126c45d808907ca15141f348fb8a0614941d288fb0af6202a47dc5af07821f0c3d585330fd51eee3f483c10fd51c8639088248f6f06dc0de85548e8f140c2928747120217743db87d30f7a1f940a882570b821fdc0d483d913991ede3e985030a4a0ce636787450ca61b2c39b87bd0fca054464a813b04ae05bc19c85188e8f202c3f285030a4a0e9447d83d90e8e0cb464a87c30f761edc1e085db03991d1e3fe87470df6261247dc62b1012202c47bc96d0ee90e9631583a5006523ce1b088eb8af2239e2b888d087b318ac1ec89808fc71f8c3eb45038a9e140a46fc7a50fa62f0c40448d796f21ce45d348d18c2e042c30a4579804a12942bc88b6919b1e945e187bc918f042c30b45a984f208c2281c62b0be217cc06f85c7118e00640de85a90a061c12463c62b01be005c243848b06d6078c0b289b5059d0366655801501b231ca461c7510e1122f618b87a6892317d424885f290970bec42581c50e2122d66298afd14920092457c49d13a122a62f88b130be51ce626787389003129c02889448e73134401240a981521a7235ac417118d144e4c68773126e23a401a82670a86144c4b986b50b5e2002289c03504ce2f14289822501962c121bcc56306f2161a06ec02101b916c610785b1156d)) (q (ReplayFast.packedGroup 6 0x73e0258c39028233ba0c8c00d065d026e0d381cf03f21ae4169866d068a026c2518430831b126c1ba40a380ae0964364895f185a281c5eb8a3310e1022e19385208077063440b81f7122a1754159811d0bce30cc01d86d7126e082c04580bf0f620a4c3d1825504ce190416c81230f4a2c6c0c8880a8117245461985d50566179c1af803b035e1b5c105864b0d221c5c10f82e301161364051421f922a175415985e700761b5c5f0875b024610ac051c03b122a30cc0d785d50566179c1af86690d6e192c34886d70416074c051801b01de087a0c8c1af0dae17540e987170d6e0f0c324408b8076245461981af0baa0acc2f3835f0322022a0cec071005900ee49b820b0566088c48a85d50bce0324521811d033a0f34131803b04ce204a131c9150baa0acc2f38c3306be19f41d3864a832324542ea82b30bce1b5c10581910e2d087e0d18be0831b24540c6873e83ef0474409418d831a06762ea8ad6831b24542ea82b30bce11240c68629001e1b5c2ee820b0ffa20341e0842b10160a4c265840b121a0b640fb850b0f3a0ec407d88fe832310ac5f181230f45063600789150baa0acc2ee818d106614b42f3418d922a0acc14388d5101d05ae29286b4823b047448a85d50566177440b86dd0bce00e4328411d8e8e05ac39d8631082e24dc2ea82b304161c5c08e87bd0ec6098c12b8b010fc904763188417042a149408e8bf112260214405821f078200bc33b880c82d7203c48a82b3050e235440689151866175415985e7089214f43a3873b126e082c1438191044600bc1f48a4d031a0c6c346816b1b12005c351839b033a16ca0c8c9151866175415985e7074e0d7c54b828711aa1b5c10581350cd2192c35b869103a6028c00d82e303222f82309c2590c261df23a3c9150e7f3674408473b806624542ee87fd140117362e683e504aa29f2392c3050e2d1c1e22c891a892f005c00984968def30fc5cf8b1a8dd316d43b988e911da00dc58242b18562074a351c4f1094a10fa34ec5b511b21632109c2130ce9198e4748c15185d117e22f873e8c872d642f8463d81b600b2313c46f0162131c22041c183821d62282c0b3088a2b5428240a590161c94052461b8d86180a2d3c0331071161e52e82c703320aa401483e68ae70c3c2b987868b072cbc019455d9a020a8a2a2c01706e6078a02ac05510bd090e41487ed10661f6c2a287ac822f09d42c840f9881a090c526408f882e18b42e5848301f2045c03383eb011e22022a2c3c104b208245fc4089906a0224415452d8c862032197c27b08360cbc29640898782022221ec89b016619542228b03004a323c21e45058a0a156c220844507260092282c0b1113911b6014811a839f161c2c681a7039e198a1f7c49d094e1d5a1d6c3c101050df638389d712910dde4528224867b113c702433b8c2a185c17984de85f71ce439d4279804e14120f7c411080e009c0bbc31b07cd036606c862d0ab903f6316817681b300e46bb408b88b2199203dc565011500e601c8747007201ec313861903de259c43c802101f900e6313848f0676189c03d80d9127a0ddc3f9800f0fd60bec3f480390f42172c13c87b9000e1eec351833d0fee13ac29486150b020cb424d888707ea2894109870b0e1e1cdc3768bd9133a0cfc31f837d0dee0eb21bbc6271096036219dc0d90c4e01ec2e58279127a00e419e87f7041e169a06cc7d30c4e01ec351833b06ee0cf4007846d0a4a157406c84cb07de1fdc3b787e50f4a1a7437d8a131015036630d8cf901b111b6313807b0b960954351833b06ee0cf4007852908da003c313833d101a01ec1e0880b0996100c424833288db14a402388150eca1fdc33a86bd0ec61ef21bbc627067a0cec3e7433d8c2e18541798738811f023c1bb42fb8bb61dd43fb407b8eea1fdc2fe8411082e184420e807b10321ea43ff82fb0fae00d601a831711ea09fa17dc41100f61dd419d87c70fee1ffc20b8819001e209c2fe8611067a20bc17d853d08d90cf63e387f70ffe1154449433b8c4e1d2203dc6270e92104420b800f00f6011c19e88e906761f9c3f587f3062e207a19dc411082e01ec2fe861112160cea19ec5fd0c221c2c19dc9670936261203dc00f0822107420b85fd0c221dd43fb89010c4e13ac48e8985093601ec107833b0e2e1d942ed86151b86206a19dc7750fee003c3138411082e10742fe8611120224744c2849b0e8226e443f407b8fce1fac3d08317065a176c1fc85450dd21d0419d833d10fe01ec2c1863c8a8b0c5c39b88e90e2e28b468c87cf0a8a1fca48ec4170e161c3c39b86ed0e8a242c3f38317065a21fc19d85830a29242e38587750fee17f420884170c22003c1078af50e2d240664d87ef1202083c6da4901974620aa259c3c1096601541fb47bf88aa2b6238fc4cd1509076629081d90a39140e1368af2874b18946ee83a50f7d0ece00a83b306de03fa0c2c5250a061c7c0c2468b841204ec291816c8c57127422787730ee21dec48a895f0e62179c0d8871507820fdc31584ef0e2e10bc0738661051e1a2a47dc45915291b3e49386ce91ef18a452d87390c2923ce25d8c1691d71ce430d48e391c61f22473c9510ad62e2246fc5b5122e304a42ac41310a9096e12d820916e523762b588d291af1cdc48a87171256085c2f248c381e6181a457c44b115d) (ReplayFast.packedGroup 6 0x1a2a06cc06f082e00e440b85dd177e353a052c0a50c622bb420b838709021214652831b154206641f3802905560aa417781bd19921552052c46f120a36a4335406f901201061e48033101a115403785dd008200e42d38df7079200cc4068455077a2b7c3c3406f80820294208806f080e1014264833280df036402080390c620294208893d079200cc40689210bba169c40b802b01f601bc0118333004e100c11a849b055a2e4c3c088e106ea181c070c19b1cc901be208863101c20ec403740fb8c62104449e8921005626d40af85cb120600cc01c82271c52050c15480130376125c17e80ff0b260ec40f8806f80de0092052c04101b218c44da8d630149038607084cd0a1e03ec20240e1804a132428340a5808200e406c8631079200cc40684551242205c18b8d190dfa257c05240d98fa60b4c07e80e1008218c45f880d9101a0ef446640fd8082039601c8d6881b303840208aed0c620362070c3c9008200e440b81b30c6203841ec841101ca18b2070c041036618c42c087d30bba0f2401c85a7102e10740708033101a0ef422a80fd0bce1e1c18b8218836701043e980d90792204401985dd0792010401c8817101a088c22a81f282e318c41ec40e58fa61e9422a880b13161f92020c0e5101e0104007880d0ba61262085c62506c2231c2bc4041871e0394198862502e2259c2b88617021615e40d985531542154402086a319f106ce4b3838d072618942b8861714f214ec6f281b304050e3e072833114f218940b8800f101a0e944f387f70ae21e9c30b82d9071e1ef42e983bd02a216c21c7c1710fc90cc6198838f02e20394007880d101e174c1de845d11161e1c18785ef0fdd0cc60728331071e05c420083a5149d1006072800f101a174c1de880f08ba19d437e8a56871f0cc40b880e5001e20342e983bd101e11741c787dd074a1f3c449438f8ba60ef422e830f0a7e15cc3c3878918d22ffc09287430ebe31041888319000618fc1bc86f510ba128c1a286868467095c11943319016203c072800f101a2ef43df870a846708244a9845b0e2e19cc33a870306621aa4385874111321bf418c835b006e1c9a0b8c171079a0394007880d0ba60ef4407845d14ae1bf438086e50f0e10bc187881109521fdc119828f112508ce0078b91101905c6072800f09b608cc1c788c10c4a12a449e817087ab15cc408438f81ca003c40685d30932203a119c4db01ca1dd431282331ac61f4c072800f101a0ef433e853f071d08ce07287750b86189426d800b0b7e003c40685d3077a203c22e83c90bba100417882f71bee33dc3c382490e02107c1ea87d3005e08cc01644018eea170c072824d049601cc200815b19ea00920b8c11902e11dd645a80e48cfb0394007880d0ba60ef4407845d0792107c38087871451136e072841500d609d45ab85e109b62c9a0b8c3c90bba05c2254c6250cfa12a2316c033101905b625088e10dca181c3a88c3b085e03bc17440e5901e0394169880c81cb05b440b85dd0792169c22e83bd0942295c37e88e90e021b943968787085e13bc51d85e701ca06c43d7416d85a605b440642d3879200ca0b6c45d114d03f615c87e50f7a082412b813b0e2e05b206ac6ef1051019e06a811e806b205407e881505a618b40ee87750fa61e9401c88170fee176403387c3006a20223bac04701b1062621e84f110b232f46648aa1033202cc29d8655069600920a3c2730312061c0a388c90db20b64400450b8412142c4484769881a09e43b4836f0a211da601c800f06361cfa11ec3230a3902a60548741047a14823b2c76915411d661388063049d1d26417882b072a0c3c3fd4189830e06ec0c447478276082412b821d11ca24dc2a5816c84f309e4526473f881a2f9c3b484948e77328c30246cb83c2265233ec2f1141628dc08489be8c2b12a44b38afd0c2a19f430c45c18046007c252425d84ba2242044c5c101111ae624d844315711ad620b8631127919f66e9867c8d470b0c5e546a18ff2328233ec57f060119de0258a5d0bda18f232cc4b30cd9194631180968c93005c32c463d84ee3442313c2f11b2e251a2d2c04507c906566c281948b3b12940128d750c310ed60f187050b3a0ed22d0c24d04a6160e135815c8a6b0b0c2ad4469819611a2278c0b109e2110423c86271c2a003c2c186330332098c0de8389088e14d464c85a11aed160e05884f1088211e470a800f13fe066413182ad0c4e0b64224881705fe20542e885e70f0223841e6860689e3042c08486a109e202c415289ff069218f400c4523836a277221ac43508622f8c22886648393113c0e487d289b3106c26c87ac8a17148c36541c98412072226cc209089e072217dc72f05f507261e089110e2e1a6c173870b0e5a1e4c0e482fa8997205c55c8b150f2a1c3423287aa890f058c5bd8561090d06be18b88bf0a2a06bc09f448782a2328c301442b8e86147a1e6c80f07de202a1d9c74310fd080e2d28cff04050e1e1c383e285f315c457e82f911d50e6e6528afa870f0ecc18d437591c22b0440b435f841e218c3be82df16e60e1c57543278eca179a17dc751146a24ea14cc291053202f44e040cd819a137a169c62d0b050ace40c844b1051098e00f80210aba223a12cc6f50689088e3fe853f1475087e317848683f318a447b8a5b0aee0bea0fbc44915f5))) (q (q (ReplayFast.packedGroup 6 0xbbc17682748137034c02781b90bba02340d483e3013614441b5836505de0bb4270833504e906a62ee808d0372034c18e804f0352103420d84e1066a002c0f183e9005211b432a82a905de009429c853706f9078e027801706d60d941ef8375005a0e1c13985c50b86078a1c3cbed049a2fc429289cf0542165429d4375805601b432a8275999205be1ce802481a7013c2ee81a9011a205c40685d706ea0f3418d876b070e106c005816f07d2125406980df005a0a9402882d90f16181c13a882882df013c021802700322fb40cc82010a4a05bc0c54387809e1dac13985c50b861c141da81bd0c92066433782a886eb165c02741a9809e17740468817101a175c29e8551154206a43c088e106ea1e6c39f4375902e0f3430380a705b214c415541b9809e02340228d6301f216a4270833505860dd403681b919920d1c1bec3af07390dd6355829d853a00b213ac7950e1a2e94405424b8f0e1c3439041a994f6203a0c2c80d0bae0dd2046c817011a18c4401408d809e105c49e8089814a1f4a027c06f009e06141c38047011a177401a805f006620342ba881715720acc0d48089049609d42b0843881131c6401981490ac202220d4c80d0566175c3918051049a094c13a814906fa10e20c2c04f011a06140ae838704a614dc0d443878bba00d40238033101a0b64178881715720acc1968784825304a46d6418585da06121bac72310150b2637f880e856720ac4148819056616b2124c44b101d06fe250894281ab14c405382a8809f035402f808d0bba00d42f0803306b206942e180710be622a416488b1009e00b414e829f04a62e7429d40d58bba00d401980d5037e17ac1c484910a6228c20dfc6430b860d6206ac1a5011b09cc067806f0bba011c02f803502ca190c06a85bf011a1a7c0058205106e17e400981bf139d08161638bcf139d023603785dd006a059418a80331572190c06a85bf102e017c02380cf04e610841ba808d19ee092466f8205139d035603785dd006a059418a88090066205c0238273101a0d6455c837500a20e1c06a883c870f177401a8047101a0e1c16c824b02920e3c044882a871f112c26e43878896175c49a878b10d90dd613989b7049a052416c8c2910210d660388d1f1b210cf62328dac80df01bc40a43318f2a0ecc4054327808e204218ac61f0c850bf62dc813505f90c363e4881685fb1dc433a877111c20f1431f881705f712843e486030ad625ac3fb42f9858e066410081c685e707642b7851c85c3012c6a642d38bf2059e0b382a281cb15c431080e50c2d089e18b85b50756304416887730ef204ec09e81350dda198c1a0851316821972111c53907260e446ad82a884331d74675819b09bd080e3bc87450ac221fa0ffc66d17561be20fdc03f008a0a120f9c62905f107c65b4886083db11744bc8326839316d43b9891511d21cdc34289b107960ab409788a08383239c45d41bb8ad204da0d9c7390c7106a601582aa830b07b46cb865482e72e9c4558c8682df00a40e082a882bf11e4282414f9262028c17d414d835621d20a1c52103b21a9208ec30d0a2903f62e8872f0f0e1e541ac40fb9bca22aa072c2f505e600942bb854f11560e4c29d829b0be503662be84de81471dec398877111c222ca04dc46d07ca0f9c1b7849501a6227a024c0411012029410a8049081a0f34405832d0146205c2e8809b0fee0e8c08e870b0f260fec3c8860700a209cc16c824c8137028c05280d9101a205c2e8804110120124206880b065a0f3420d87a5013603ec5eb80e481f71e9410a87130e1a1b4c3ca895103121f94042820916e62a044a9886081b3028c40b85d1014a01044048049081a202c1e6841b0f4a203c10a83c1177a22340e4896316de1c2c3868111023a1e543a882e8814701044048049081a02941e6809b001e20342e980d88093026c020880901461ef4024800f101a174c31285cb04aa259c2b8849b0c2e0b6406c88b50a161f9206cc00f101a202c1e0832d08b6221c3f2820b09521fda024c0a30f7a029440785dd102e1744024880d0a5a128406c880b07822ef444689630e161c3c38680e9122a1d14397833d0bce053c5e440d98146010440480d90b2e1f92024c0a3014a205c02487f70136010440480d901cb06243f240d9902e17443de809b0b02010440487470572095c34540a38136010440480a5101e08542ee8525147a2d8c40b87b70f4a02142e887e504120364224846108c609e41e6880b065a028c5eb8a81112e1af4386815705ce17343ca82b91715036604d8525147a02942ee87b70fca08244078041101214945b187a5102e174410a8085030a0f34405867b065a028c2b688970f021cac17383a703fd026e052880f0bba20444018817001e203429685d307aa0c3c29f8bff02761e243c0875f0dca0eac0d489a3062a0c342b28563013502962ee8039102e353c06c806f082e18c45f88b010f7a001c07284170c62172c12a813b0072205c2e8886f014a20343fb811d04161d8c35487410d7a05bc46e814f0daa19d40a6809f0eb50396072863117e21ef420b8b01000e172c12a813b0b0200e440b854b014a1fdc08e82e105c61aa43a0817311ba07ea072c63117e21ef420b85cb04aa27ac39e86c70ec602943fb40d98072205c03784170ba21f9406c87bd04ae03942c087470572) (ReplayFast.packedGroup 6 0x23458a406580ca023a046c08d0f29023e20a8d20811b1c0401987c304fa1f4a045c61f067607d406c8618810b126c042808b102d0216021886680eb010c019804f101900ae0218033101a00ac027c249101100ae04680430066011c406802b02ca190c30f88170bae2c543cc8731059100ae0468043006601d402f802b0fa6011c027861f0be60ab4042408d808600cc24d8ab9011728fc30f8872810b2024023846510221f94104831f00ee202c40787bd0466054412b88e511de1db40a9854305d61cb4561407591060354434404f901a205c2eb84ca808701d4021855f009e00ac04580a7005202cc056853710f60a8c042808d011e32943e880a4811b112415688171572023424584f9102902364408494810b010c04580ad10f6205c664808500be353a042c099011600a41f2800b00ea02cc02180ad10f6105c55c83e90616203440b85d7009e14dc151802b1992157c3f28cb9010a14cc2e185bf0c36077c3ca84871bfa1bac3e28a1b0f81021640b85d7010a2052045c043009e27a2042c39501161c8a03ac043009e01d405389e880eb010c02780750032046401489e880eb013c0cc8075011a293203ac04f13fe013c54e82c70582066400b8043005607a4056849510f60292021c04f022e0a940a280750b4a0f8c18d831d009e051404c808500ea09e419a83e5004e010c1f1831b06d2045c29c81070336023c2ba84e1023e0e74086802480eb013c0a28117010a00ac29c8107101a1f94206841700ea011c02f8575102e1ae42eb8b150fa61e5410480d30d3501d6027811700ea0574016408b8ba6105c02b84d90f3d01d620b840d079a013c0428107101a00ac0a2809900a201d408480e30c3a205c40a85d300561f9440583c107ee06143c5870f042208fc1728745011505160278117054a0ab40428107101a066422480df14ba329400c88150ba605140b8802d0232014425f861d102e092c2f34185878236d41fb4171810a013c0cc8a5d022e05720a2c04f010a066452e8117054a037c00c802b004205140aec045023505160a2802c822f02140158107101a06643f280a700520a7c00c8bcb0232057452e8ca5022d05760158029010a0664053801902320a7c5e58531020e20343f283e50bf2105c08bc815079a174c40587d307820732083c19b033213c47268cbd1ab9021602781e9009e0214046c02905550216046808506e60d9429d4085809e0234153804f00321f440158cdf011a125401c80a4809f00ac02782a1020602cc01480a701360234042811710d2122c06e81c2810b013c15080290056040c04d808d014e02cc04280dd007212541a38caf0a7502362d983e8810b00ac02782a1016600a405381030136021440a88ad1ad10216550853b010a0d345e8836507d1021606e8393116d013e046804f05b2041c29c82a902ba05c4156880d00561f94023808f0a66045c44085ed102e0d8c04c85d7126a0fa40428795005e1f4c3608c1a82bb041c29c82a902e214cc44085ed06c62f9a083c08d020e045c0b4410782ba00ac06e81710bfe29740c28025020e00b40218869106e0a6c29d418583ce156c441853a82e302340b4c81502bf01243e940a5902a105c05280b702e2026434785f682bb023402782d90056157c29b809b05520bfc17a8107005a15fc1568817007e011c40a815d082e05c20aec80d0bae090c2278168828b046403a841b0de6026208cc40d0d8902360158045005a041c046809b0232066414d8bca82330aa429d8caf0585026e43d8b86811b14e415482c306ca0d8c1f4404f8056003c2788303009e079c15482c3069220ea027c15f102a13c400782d9005603741818b87009e110404c808d082e02940b880b6811b13c413c84a4809f003c40b815f102a1744224846f197a156c15683890bce2ad43c0843711c2181c1e6840d1bf100ae027802b001e205c21e84790312353a015c80d023220542e9808d09520bc404d8273049a0144027803900e200ac031806d004e0f341558947001621ec37182ad0c2e05741f483e5061616fc0c5812f028a163c29f84e4828b174c0a2415d855a20342e98449028b179c3c3870d158e202a08cc08d022e013a04dc08d009e026c08bc61f0a65026e04d808d05e200e43248119019e1b64355802b022e0aaa08cc2f10eba251c0158253022f07940ae40cf81be0b5a04dc04f011a0c5417880391ac611b452683e90fc60c6c0ae831d0c4d026620d81fc811b023440a8047006a203440b85d7009e026c2068ab90a66033c22485ed14ba066466f82a905b2026449a87930e2a10bc069c3c11015033e027808d102a033c41b85f9008623c2067c04f013610340468815006a0cd429985bf0b86106c00584e1102e22040678bed00a200ac0368027030a195401283e90abe0d1c1b4839c819f017c02380cf0409026e027809b011a205401a880d102e175c069848b0636161a069c04f019e15ec02383e507c6010c0138837137e26dc16c829b029224d42d987950abe10aa04dc08d102a00d4027805f008e203440b85d7028a14a408b811901360d6452e83e5005e00a402180270caa20dc4df82ad05b224d43ca86c10fa6272c3de409b858e155c0cc81c7032a081a046c5dd102e353c04685dd009e06e4069831d01361a341b4859709c20cd40d482a3054a066c01589be8353)) (q (ReplayFast.packedGroup 6 0xc8c5d78a2e810b16d44988a3480370f3448c85b50ee624c46788a35003501e62a4862a80eb017c407401b8a923312003c58100be003c407852d0fee2054019801b0fca01d43e180790b6e246c4fc8779055a371c15b82b50a92194c28188750f4a011435d8231046a09ac09787bd000e021a03ac7f7101e003c40685fd00ea202403c85b7123627e43b987790ee20adc15a85490e2a1c5c3a282130cc20a3c3aa863b08660c1c1a182f280f3095448c82ad0b32371a03ac5b511da07b4041877306320c44146828f05121b5c45c401b8fee00cc007880d0bfa083c04180330fee083c03783ed101e14b440a83c5041e08e448c85b5056e0ad43b987790ee224543a286c914f6152433088750cfe1d5431d81550dc214841c2856f05b6006c549824719b20172037c3ad1015017e0018571001e20340f98629091e087c01981f910261fdc3f2880b041e0f04410832d00bd0196357863b03462eba02fc7170151015e0018cdb102501463b9804984121c5a023c44f101d010e001881280731dc44af8ac6806b000c30b81b30c3900ce3ec800f08762052015c19b05da0402006cb8d06de0b8461c8907058632a2001c047102200e41d580331016010c3d2800d0fca015c0018035079a1f4c01587f70c26205c007880d00ca01445d2870f0e1a0d843af872f0b3a276c46884490abe17c429e89a4808700cc40580471022000c3e9800d0fca00e401587f70086205c4ba87930076205402488090da21bbc4064049801a1f9401c8033101600ac3fb80350086205c4ba87990e62011c40880030fa61e4c1d583cd09e629a436b87950e1a183403b87cf00920eec1d4835b129e2b7450682af031e0a42021c00f101a00cc4058043000600d4028861f0bd201d4404804f0a7a1bc2028c0390066011c40883ab006a0f3400187d300561fdc40a852d06110126015876f0fed010e028800302d200343f2802b0fee003c40685db000600cc01a87cf0c3e0d842ce88d10abe202c3de83c10c9d00ce01587f700be00cc40685db000600343e7803510121f0c0278892801b010c01c83c900662034225802b0fee176c006800300de06fc024881680df011c408404380862024006857b0ed1010e0218273001a01e44044043800600d401587f7074600340018048801b0034404880b001a00cc4068039008e22bc408400d80061f4c023881100561fdc01c800d001e203440583c10bb62ef437d827e801b011c01587f7102e00342ec806f101a11e40c6804280df00ac3fb88170bb2011c01c84a10085019601587f7001e203430f83131029014601587f7006a000c1d14047808e003640a815f000700ac3fb80030fca083c0068033101a176c01c8af1001a2022001c00d011e09bc0068003006a014403785cb116a1082028c033101a00d402780390066203440b84a100561fdc2ed8809114e1f2a006c00d008a03e2006c039001a011c04b861f00561fdc40b85d900a2010c193405189362aec6c480450dbd010e2b083310f95003602f8051001a01946b1804280cb2054007880d101600d41e68039089e0dfc408400d902a00e4007880d089e00d41e6802b0fee175453c800c80a3017c0288817011226d46a74051806a021431a8065101600ac3fb88150baa021440b8035079a18d4001808900a21e543a1870d0a4a002c01c87a517ae0cb43f28a39028d014601587910c0e202c16c832d0d561b64028814914460fea044c815006a0f3401587f70baa000c6b18817005618343d3874b0111021601c8035001e2034312805f1022202c1e687d507821ed43974041808a0e5a006cdf70f0e1c343b0880a800700d4015827b0006010419785910836012c323861f001a060411b8d4702ed01be30f806e808300ac3fb8003001e20342ed8039006a01bc023861f1022279c5ed846508920104042849b07de185418b87c70e050216001806f0c3e2f6c224803513ce003c0238811101a00e41bf82b280832b44444400380561fdc40b85d9006a00e404285c9101a128404687e50f221e543c987970e1a1d0c38a875f0082011c408809504360f141de81610ac20d54370835103562d2c04f800304b2022a04ac5e90cee37d2020c039102e172440684a104f600d440a86db0082105420d833c811b1724406803502fa0254232808d011f011c037408d806a00e440b84a100561fdc2ec88110f960acc3ca870d025102166b18085102a01045b68808810b00ac306808d0fee205c2ec80350072011c0c88811126a00cc3cc880d15721cc40428968811b1e3c0328528811710d42268430810b112c4ed4079806a15ec20686da80eb00d4015833880931f4c02488150c3e22d2032c047102a010402f88088073203c01ac0350082202401587f70072205c20b80750c6205ac2e385cb04aa021435a827b0fca183403280890d9a1e5455e849b00f21b0a044c02b0fee1f9410788910f1a2d444054085811200d203ac039102e200c01a406582d600ac3fb80350baa00e440b8411041e0b7c4878279122a11242408dcd16da07bc191802b0fee083c3d287bd02a21b3c12e405f881a09e407c83e10a21010e01c802b12ce18942b8810b18a6185c20684df03ce07842d987650cf100ae0158043006900ae0158815008701040218808805702140218033101a00ac04588170bae01d402f804700ca) (ReplayFast.packedGroup 6 0x8c4117804d00320504134418b801601e40c541c782ca00e412a804507d21a340388059049e056c04240398086015c0e3828b120e0f3412a81cd03ce078c40b880b039200e43a941e783ce015c0e3890704aa073440b87e50fee1d4c11d876f00dd079e02b81c7120e0a2c12a81cd0086078e2fe81e18c1a0f340ecc7f70bb234b20e6c2c515e507262da8042838f097c02141c58ac6234a0e1c1bf005205f40bb836309ed06fe1f283e909f60d8c02c41bd893601640bb81bb82ca1d3c41b41b98be217d40e2805914c605da02ec8610ce231d4341805c82af0b942b681570e75069605982a882a3180c1ee84ec829b02ac0be4137816605da082c14d02a20062001c0031ba902be03880af19d9040e059817c81fb128407e40e9858a2fbc4948029046208d41358e28810b135c09b802480e7041405a403d805205f2011cbe30cc9007e17b8cf3003e008c3a9857d00e2069412981e517de14ec0c2801506ca02d42fc82290059004e26f8753116a00f40228071005a16842048103190e0bc43078391016a004c3ef403d916a00f443d860f176e01cc2c1824c807b0edc26f861d190e33ac0388409080a0e4404286a10fbe03a401e863c82e70eac4ad842909e9033631080cd02e506de1e089c680c3018401240f5987e07ac3d940a58fa6001406a8ac504ce1e940dc80050fa6099c3d281b701aa213c05281bb0b0213ac2da87790ee21bb43a288e112be001c40b80f50b56239c0ec81ff0976230c53040f5930a284446580f503b21c220dbc7d304ce1e9406a8005036e06ee191832d10aa202a0dbc7d304ce1e9456280d5000a06dc0dcc107101506de3e9800501aa213c13381b9102216d43bc8745036e271c24d82510406205a0dcc8110f4a06ec40585b50ef21dc43a2895f036e271c50881b9097212bc3ab41b990fe03d42b28708836f0f0428e87530ac2205a0d9c15d0353051402c41958ede0f3a0c8c80b10120eec041418f841a1dfa0c6c32d0d4d062621384e6830b109c1a640b5884e02d20c0c42709c105f6222880c82ef110440640b3816620320b8c477101905ae23d880c82d311fc40640ab81562032058c0b11019059623c880c82c311f4406415f898e20320aec4c31019054e260880c82a311d4406414f88e620320a6c4711019051e237880c828b0d2c406413789a62032094c3491019047e2ee8033152d04662ee80330bcd045e2ee803310b504562e9862a821f0e2c1dc410b8bb2182a07dcc87196103a613686f681cf0dac2a2400f8ad23542002c005001e039c405400f901e16d43b8895f0ef21d145de887f001e20342b586dc81cf1f4c13387a5101e2b1406a8cb501f60b64085400f81ce1f4c40785b50ee2257c47087790e8a099c06a8239065a29845de8985101a16ac00781d9102e230c384400593da039c00287d3101e16d43b888e104ce1e9456280d504720954087881502e6205c07487f701f22a3c16c805b1636202a074c80f0b6a1dc4470854f0ef61cc44af8239050e045427684ef074203a4406889b110a148c17c40e993ee1f242b680e905d104564078449113620345de8357009d043e07380050fa6203c2da877111c21dcc13385dd007600cc3fb8007102e053c224889b0a59039e3e985b50ef21d1413387a501aa095424d83cd00d610241918a39049d00163e9880f0b6a1de437682670f4a035440880e700d6001424d8b29081220241918a1880b310fc406400581aa1f4c13387a51022039c035880f075616d43bd87310ef21bb4562825512b6276c087844900b20c8c622833f000a274c048840f07fe00a40278443101901663e9880f102216d43bd873112b62b140b182670ef21d7c37689db018a016407480e70f4a035408580fa80b30eac08a86950d2e197c00486570682283402c85650299039e40785b50ef61cc43bc874510160f34530887f14d2256c2b2856301ce2832085cac501aa056c035840909be37cc2da881711c62032084c4471019016e2da832d0ee2257c435805b0ad615b45724107826e15a40ad80fa82032ec420440fb80d609c412740f98bb2181a072c07104a5037e02688f08007000c0fd40d580063522069c0031b49030e0018a868153000c26a40a580062d2204fc003050502660018284812b000c31b408f80060a02046c0030c6502260018638810f000c21140858006109203cc0030a4d01d6001852a80bf0f8c18585148037003c1358071008a00b4126823102063432003c0030036001c409401b8a9e26b431087290036153c0728571001e037c16781bd036e03ec4bf8cbe8037153c31080e50ae234742f98bdb155e185c1b28ca0800f003c40685810066001c03a88150a5a006c10a805f010a202c03785b51232085c03c89b0810b15c4675821909be0ab40158ac51235017e001800f101a17f43f286410412246c4fc85b705760ae42a487730ef21dc433086650e2e1d14364875517c605543708521070a2a4c2b7401b80ea017c0038571001e14b440a82870066203400d8085143a0862042c00f101a00cc14388150a5a006c3e987e5010a27e412a805704be0724404800d801a3452042c00f101a00cc14388150a5a006c3e985490a9624642da82ad057a1dcc3bc877b018e030c042873711d21d14398849b093e128c5c784f50c3a20241cf88ad008a088c11a839d025e)))) (q (q (q (ReplayFast.packedGroup 6 0xb4c15688810bda0d3c407802700e2094c126809902f605e40a885a308a20e7c1b484f307d203ac01787d3178a0ddc09e864b0cc21a4433680a10702022a013c0050fa61e942dc877b0e621dcc39b84e30fca08244848d1b027a0c2c59985148043002c432801b802a002c0b2807309ae02140b28533033602540f4854f0252333a00ac817008600542a780270bae00840058013000a1f4c2dc87730ee21dec49b88e112be1cc400d80df03b618044078b1f00520bf410e8221055a031c2fc844914ba23f4051819f10ed00a62d7898512f5009e0b28021002a002c009854f0bf2294c18d83e907c600fc04340218042205c021816514ba0b1c0058013000a23e406f82d902cd008600a800b0026153c2fc88810086007c0c080050b721dc44af802110862ef44184021800a16e43b888e1003e175c06f801b05b2157c01083e507d2021c34683690b66066c14f8335005a0e740304021807e021c0338029004e0f8c086868d06d216cc0cd833502dd007e0948102802b002c0098817002a007c0b280430bae001447c801b01be18043e5401f802a002c04a8013166a17c4529886901b62f5200ac00b012a14ca005c00b076e1b9c00a8c49007e002c00a8c4908161c7c6488021003e120c1f1810f0a12126c0218013102e175c05285b70ee223843e54021989200a4241840b07c6043c28486550ad1005602188170042202c00a85b500b61dc200ac483002600f402a8a5310d217c418d83e909ee005202ac0db01a214041f4403d89062cd401e868d0376015201ec03d00b213ec1f24021804202462da8771102e202c02dc95f1831008629984830042016c41b400b8086120c0058bc70a7a303c43480db13320b42047c5db0fed01e60a9808e801701e4005408f8d26016203cc48300cb10640fe400b8dce010c24180651892102c017800b0026023c06a8d430ee624dc04882ad197201e40ef87d302fe08941048d8c81230f8c3cd85f880cb004c032881701aa16e43b888e11146202a032c01301aa16e43b888e10906019401088170bf61e4424d807382ee0164014832080cb004c06a85b90ee2238424185f5106e016c40b85fb037a1e4202dc14d01561a3402ac4f702ed00862418881038622c4553866f02f9007e2418c4902a600560148176802700540218013155e122c00f804b0b7a1dcc39b80210b3604bc53b83e88043010c00a8013155e122c00f80211a16345414585bd0ef61cc43b8895f0d921de43af87730e2a1d4c03b834f058a1fdc4058811101e0f343f283c117760eac4c7895b041e01a41948a0d15ba2a4c0d5402180262abc2458043003e345403b82c5002a205c3fb880b0b7a1dc44708021101e0f34547897500b500860098aaf091636fc00fc01300ca007c3a980210026019400f80550ea6010c00a880f101616e43b8895f17790156557848b059a188c399837106da03fc27e850d099e134407d802707d1007e0328013003e0154010c2cd058a0114038802100590156032801f00aa004c55782cb058a1564245812900b201c426b808503d2357c623401f803e004c0ba8aae80ab062c00fc6e700260b140218015003e16f43b888e112be01cc40b87a510221fdc3b7880b0ace0fcc1e08bad1512084c192805480e701cc009406580262abc04b80911a161d4c16282ad008600542de877b0e62019440787a510221f943fb876f041e0b74041809d022605ca04ec3ab0b7a1de43a2875f0ee61cdc1a7809d039601ec2c283d710e902761a7869d0b16150c43a807a80cb16f43b886c90ef21d7c3b986d70e6e1d4c1a787e51022203c3fb876f07562adc10782910526049c0e8809d00ca198427481a10b19025e32880918122004c1628043012e205c3068d430ee223843e4880e812f004c55782c50c1a122c021812900b2126c0ec88168123004c0398aaf09160b140218015012218342de877111c21cd440b4073955e122c094803d09160fa40df837119ad00e646d851a80372f4c30184a11051004e021801501ae006c68584830916004c01c85bd0ef61cc40b284491022202c5a6880e8027006c06b8a5d0aae120c0398013030d01ce02280d701a6297200dc0d714ba025c24581650906010c00a80950036140c03980390c1a16f43b888e101be205a039ccdf0332098c06e818503d1006e04b80d70906025452e848d02ca01140e3801b046a06d4038802d039a008603980b50812008419941cd84c6157411181e8838f120c0c3c0870081006e06b8483012e02540b28043002a006c30685b90ee22384186880e81a708d40a080d2821f0da408740df8f922ea4414401f808a3122009c01f0025035e2fc80df106d024620585a480730c6c5c6401b94ba386402280d2802b07340c3848b0122035c12a80390ece010c048826900720054178801a802b02440e681e703c600e412a804304d200540e3804500e21d9c0168d6f016907a66648cbe83cf010c0488269039a122c0c3801500720b143bb85f5126602520f1c091030e07340bac48b01af021c2d24091830e00e412a859b0096140c0f18063005a035c04881750eb1078e02582550e99062e04a8096830f120c6df81e3058a120c0218187025e08b41f4830b1815061e12a8039008609a40f186e7001601e40c5818702b62f3a0f1c483039a005441b41cd808600e412a8aaf0a06) (ReplayFast.packedGroup 6 0x1cdc46f8e250cc22cec0418b050c9a302a01ec5b50f7e1dca01bc005102900ce0028032805f083c2ec885301060efc02e4017810a005a013c44902ed006e25982e8802f06a40bb80b1004900563f780490fb9002e2af851f029203b2002c043002e006c00a800b0ea6202400285b90ee623a4574880e8037010c00a83b7002e005405286230ea617f400585bb0ef21d1419587cf011e006c66e848f0136157c11e8844803716ec3088acc802f010c00a875300360ef457b8015002e1d4c005804e802f005431181dc802b010c00b801500162024649880e802f010c00a800b006e00fc4048817101e1fdc2ec85b50ee223845478853002e00143e9820b00c1005e005803f0fee16d43bc8745102e17643b888e111ce202411c801704aa016c16c8027005e1d9c405402785b218047294017804e00fc3fb8817002a203c00585b50ee2238454788530ef21d142ec88e710ba1dec398877311d2202411c805b05b20154301802f0abe202c01487a500e2299c126825304d605243de852100a20c8c5a18409007a005a02ac2d9079a180402a405b8016005401f87f70b6a1de43a288170bb234b424d83cd005201c406140178a9e391c0948017007e016c67381e5197d016e7238129002e339c07285c080ab233c0a480e4807f02cc01f8161003d00fe32a8881054a0aa41778199004a00640a28169029900de40b8015001600fc00285b90ee2238436480370c1a1f3c404880f0fca1f4c3fb8241032a17645478c3b198500de0058015007e00142dc87710d9223843b9893711d21cdc01385810bba0a1c404880f0fca1f4c1048cc100aa0b9417380610b560afc45e8037026a016a030c5b90ee223843b98c3b0e222dd404140558412330414385810bba015412085ab057e22f40aa803700b72ccc374845f0a290156303849b026e05a40b08019110206640d2403f804e0054005803f1012183440787e50fee16d410785d902ae34b404187710956129c25683bf0d92330c02e8cd9188501460998c10807f153c05982c50d5a0aa40b481611c6d00f6224816902c20f4c00c819f160900a601480f5010900c61df87730e6e04e445f402f91c21d444af83bb11e6217401882e8805330fc03581490c8a1022013c043002a02540058809101e20446498027044e1f4a013cbdb02d2058464b40158086205c00a80270036231424485fb0fee1f4c05285bb04161dcc03f873711d224dc3888b37027a04ec5a783bb167619843de880b1996041c0c14027808600540058027118a0354014802f104a1fd43f083bd0412122440385db10ad00be00a80270052175c462800b10121f9426287d2805318bc0a781530371009e00a88c501aa16e40138817002a2314005860d0ee223842fd80290fa62ea440c87e9077a0142014c62f029e1ca2013c48900290086058815f02ed006e0058808802b010c40b800b101220442da877111c21de43af877311d21cdc27585dd062e008401380150fee0fcc1718b090c0600f4014801b077a12d46d5866d005e2c1a014c7f705c616d43b888e107e61de43a28028807b16d43b888e107e60c5c3bc875f0ee623a41dd856713762f4c0858dab0cda1c6c23584e90d3100c64af83bb03aa084c31f4015804e0b642ee84eb0016202440880210b6a1dc447087790e8a1bb41438031047203a40528b090c06005407b82e903ae2522018c0270bba13ac00588091022008418b85b50ee223843bc87450ebe1dcc47487370fca0b941738b090c0621fc014801b077a12d46d5866d0cc200be2748589034e2d7a014c4eb038a12f2013c5dd09d6002c4048811004216d43b888e1004d00862da877311d21cdc2eb8020804f2c243024021917a16ac18b8895130e36ac23585430d7d006e1de8452802b28841bd83831919004e60c88288017010c009800b000a006c00a87d30ea60f2401487f7101e1dbc10585b700de1dcc3bc877b019a1cdc49b86d7164a1c5c3a28731102233040b98021038a00bc090818f0222009a017c20b17c6343c35982b10cc900a6009800b000a006c00a87d30ea60f243e787f7101e1f943b785b70ee61de43b8877b0e6e24dc59287170e8a1b243988cc1000e20441aa81730042071403480270ce2063c5f1401b808600546668013001600142db87730e6e1dec39887790e8a006c3e98753101e20441d581c5127200bc01087a500521f941aa803110ea2174251811112b500c62288b3e805f103c0fe848b063617da014c2f100e20934129809902b602bc26f815919d5009e338836717c600c45e2401b8036010a010c541133d006e00580150ea6202c1e681b6802b205c02180150bae006c009800b0bba0014432880f0fa61fdc0e4820b0ee61dc43bd8737126e23843988b1f0f960bec2c082fd0e3a33042a689b0802b010c009800b000a005400d85b90ee223840b280730042126c04287f70ede07641d18a2105b2056c2af81970f96153c2fc8055059d0086021801b02ca01cc24d860d03b1006e40b80430016006c2eb801500260014010840f004e14cc2db877111c2181c0fe82d90bda059a013c40f0bae126c25084b5096e2c9c3ed87ed0b6e08240ab87730ee22cac33a8671026a2f8a010c0130016001429980950a9e160400d85d7050e00542ee85b90ee61dc43bd89370e2a238439880210ea2181c30182d90abe)) (q (ReplayFast.packedGroup 6 0x3a01fc03d101100360068008804703340114033922e03da008c03700b200cc008803f0ea501660088753006616dc3b98915016a116422b844900b2019404087f70a8e19843b987a50e6e1d4c02f877112be1de43a2875f0a7e0de462086591015017e205805e810300cc4084059806e00cc00887530f060162037c05500b9016602380b480ab1dc44af8773122a2ef4072403f8b6e1dcc48a803b8b9e02d2019c007002100c607d80fc8023004401b400b8012051c0058129008a2f52008c817002216dc3b987790ee21cdc48a874511c201cc01887f7101601ec027801d101100c600485b70ee223843bc874501aa0d743b98737122a01cc3bd86890dae00443fb80f3101601ec42e804f0d620adc0678449019202fc062880f1b7e1e9404080310b5e0fc4057803b024e1482018c95f0dae025c071812b159600fc28e860107e9007623382b70231004640b803100221fdc1f685b70ee61de43b889150e8a238443e806f01e601643f24011806200cc1f6801100aa0074042808b09d6083c2db87730ee2025c1de805985be083c47086c90efa035c04d80a1097900c601b8817010600cc3fb806f101216dc3b98e330162016422480cf0f7a0adc0188af6816300242db877311d209ac02c8317182211241ed812f1336033a041c037006616e43b987790ee21d1447089150a5e205c2a587f701e6203a019c033006d01ae0048141194a169202fc1170a7e112402f40338fee00cc0378816806701ac07f401d80220154041808b0162083c01985b70ee61dc436b88e10d921f2404d8a8f18861e3400e866701d207c435b869101be036c0d18c0a81ff03fc01b40fd889e03f207fc7f7102e203c2da87730ef21dc448a874511c221f407940fb842a002207cc089015103de53d802308aa207205cc1990209008601081b3004901ee25d82e301f1014e0aa86e1048a014c03d40a581da2e9405c89768013010c0528008804f009c15b84591b9d03ce48a882d151e013a077c2ef178101660a9849300b103660b5801880130024021406b881601aa054cc53067622b406c80a8806700cc0ab40ed80662562075c033032100d60198d2c800b001401a40e980660d7a051c03301450396002874881c700cc10940e1806627e206fc0330e49036e019829881af00cc5a240d58066239a069c0051951034601989188177001405d40cf8066246a066c0050bbd031e00283948153001405440c3800a052a05bc005073102d60198df6816300146c540af8066074a055c0051a8d02860198b72813b00cc5d9409b806624b204cc0330ce9025e0198716812b00cc216408f8066181a046c0050119022e00287f2811300140444085800a208a041c00510810156002884c807f00cc14a403b80660a5a015c00505a9008e01985e2802b00cc2f24011800a2012005c14700b100260028815001200ac00887d3007e0f2400580231079002e01987d30ea616dc3b9891511f61cdc039803b0ee21b243bc8745089e023c53d830f1b3e179c3328669022a0ab435b882b001600543f785af17c604d40aa86e1048204b40ed81928017002c10c402b800e00460028d770012205c3e98005102a16dc3b888e10ef21d143b989150e6e01cc015804f002201544054011802200ae2db8773122a047c4074011901e00cc00285b70ee6245439b80731c66004437a86690d6e1dc436488e10ef21d14027825b0cc200ec02488e70e2a12b451086070fee1f942af82d901de064c042808301161ef4059802b054a27fc0678016810b001401d87f70fca0214059811b0339023e019854908c227e2045c033078a113c1a28430810f05c400f40858066113c0b64083827604c428c83050c7501fe0428079828a0422004c03f079213ac3e98009006e008c408405185e236645c140158066005429f88d68013001c00284eb007e0f2401b8009016e008c4018846804700cc2db8773122a0e9c39b853f022e235c49585e5199604d4065802308d1002601b8009007e205c01985b70ee223843b98051028e1f4c01d87f7004202cc0bb849b02ba181c070802480a300cc2db877111c21de43a288e70ee61cdc48a807312be1b2403787d30fee014447d880b1176038c12d8cc90fca00ac00740738066152c2f281ad0a2d01be01985b70ee223843bc87450ee6009c15b8706804f00cc48a887d11ce38cc45d8b071771002640b80370fa6200c2db87730ee21b2447087790e8a00fc00487bd006600142058915074e00ec39b813b0a320c2c3fb8027009e096c3f2800f05da11b41f340098b0213ac004880a80a30f04028406b828e01e200dc01b175101a6003881080cf12c4501406182d6005a01fc03f0085017629f883c807f00fc404405b800a35da01fc7d3006e029401f404f8066070201fc033007e16e2024c0330ada3962013c03311f60aec0a9891b0166009a004c0330b6a1de43a2877111c20d744738773122a0e9c376832d00920f0c29085af00aa22ec33686f91642013c32d82670011015601984bb1a5a03cc530405180660cdc1ae8915074e38cc01d8715096223ec5d4866111762b2431d830707f9013e01982bb123603243f84049806616d43bc87450ee223841ae88e70ee624541d3895f126e020c19b88f304122b2c45d83f902861c2409d8265176900fe3b98711006616d43b98915074e) (ReplayFast.packedGroup 5 0x2dc34080c6803f0034025807b0026000402a804f004e021a006c035000201bc02782ad0026003402e80d10892113c00f4081802635a203ec0130ea635a203dc013011200040548d688027001c009400993de002203cc599001101de6188008808b0114004406f8a060022032c0fb027d017e07d82bc80b3386400440559a9a0022027c2c30011013602680088097012c0044041845e0022014c22b001100861358008803b09b4004400d801200341704013806e0104014801d002600fc12f8001009e008406740418026106401dc04100110076014801d006a00fa010c2ad016600ec010404f809e0002010c0210011013e0048449004302cc010403b81720aa2009c033007e002401480350b6a012c046807500261f343fa818d106203045c680e70635004e004802900ea00cc01a825f0b6a1dc44af808d0002004c06782ad186238a4151888f0c1203743654013801211242278d15002500d6004804b04da1d32019c011003b007440b4029806e00a4019803d0012073c4044033805200fc004827715e60ab402380d0805300dc0008029005f002470c80b3020a00860be8021025214d2014c0290023000405980110552156c152892f0a720422014c009000200bc2da87730ef223a43a2801d00520f4200ec0010166195400e402f8012140c04382c2803b004400080b3054a0b641778035004a126c03c40118012000415682c301a2112400f4001806e00740008009006e007400882550b6a1dcc48a80b50892166402280ab17a9008e4bc8022800316d43b98915000200ec3a9402b806616d2013c5b50ee2257c3b987370ef21d1403780550fda20a408e84fe803b001c000400d855a0032000c00100b500362da89170029002e061826101750006008800b0c1a205c000800d003a1fdc3f2820f01d500760048057039e097a006c1e1102d0006008800d04be015c01b8001001f073c004400d87da00dc0068809002233643fb880f0fca16d422e80350ee2028c25588e10d9200ba006c01100ae003412f400b802203fc0058269102e003c405801d002216d43b888e1013a257c134807704721fdc404885300f61c24705401d8012140c2cd80d300c9003e00480f50f66104c38f8300801700dc40b800b0003058c07d85b50ee223843bc87450ee61b5c48a87370fee202445f8bd910fa007446e804f035e2c1c0008123006a03c445c400b81fe205c00585b50ee61de43b889150e8a238401387f6801700240088255001e073c2da877111c21de437684eb0b0200443fb880b0f4a214c03d809d065a1be403e800b09362982007c009039e102c428806b045e00ac1008cb702b6))) (q (q (ReplayFast.packedGroup 4 0x400c800d001e007400580e1089216dc3b987370792007c22780b70a2a102c4f2401f87da058c48a801501961cdc28b80731996019432583c7024a025a007c019001a000400e800f1a86015c3b9873701c2113c224851506160f8c205880e803314fc03480188037001c07c40199022006400d8091001a000400e8056803700642db87790ee21d14470895f003e003440b87a51016019c0068001050e205c3d2880b13ea012400d401f8032000402c8001003a16dc3b888e10ef21d144988773102e1f944fa854b003e22ec22c80cf055a00c4407840b073601ac02080290011007e25b82e7011d0076010807100f20934022829c80332044009c001001a00bc02c80870166013c00c82a5009a05ac049400f80b2021c059804f0032156c030400d806e00340078013000201f4040801d019a007a00ec01d05e2018c126400d801a1064025800f002600d400f825f089216dc1f587730616245400a82ad00ee04bc01c400f80260034007802300f9004e0098d66803f097c070400d801a01f403d80130b6a00ac3b987710ef6017448a871512be1cc402a400d802601ec006801f04be16e43b880270ef61cc44af87730e2a2454407805580260004143844f01ca29ec07680a5023212741e080bd0d2206c404a83530c95009e3a988171022) (ReplayFast.packedGroup 3 0x2cc02782a91c520022001c003081600ea001c001001600140018047000a003404f8269019e0ab403c4003811a00040058071000600b405380ad1542332403a859f02020e340c4400b810e02cc027855b0552005c0cc80d8800b002c3a9803d000a2022005c00b012200ca005c005007e00040598011004203bc32a807f00490016007800b0032058c0008007000a00346a187730e6e015c3b887790e8a24543a980e108b2115c364800d0a2e01cc0328875024a02641e087e50f52014c4154005800e00841788051049a0014036887a801f016c00580910025002e00c800b0002003400e801b00ae01140fb80e08017)) (q (ReplayFast.packedGroup 1 0x1d4c002800d0b6a1dcc39b891504d2001c070801508ae116400082870f7a20fc02f40079ace001c001c05b000600fc0194003800200140018091010e) (ReplayFast.packedGroup 0 0x2180370006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471392 : (runProg 6 (evenMask 217) (s2471392,get4 s2471392 0) p2471392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h64 h96 h100 h105 h113 h117 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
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
  have u49 := (R u113 Z2488 113)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u36 := (R (R (R Z4090 u32 32) u96 96) u100 100)
  have u114 := (R u121 (R u117 (R u113 Z2519 113) 117) 121)
  have u115 := (R u121 (R u117 (R u113 Z2525 113) 117) 121)
  have u97 := (R u121 (R u117 (R u113 Z2531 113) 117) 121)
  have u81 := (R u121 (R u117 (R u113 Z2532 113) 117) 121)
  have u50 := (R (R (R Z4095 u32 32) u96 96) u114 114)
  have u51 := (R (R (R Z4096 u32 32) u96 96) u115 115)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z368 73)
  have u52 := (R u51 (R u50 (R u36 Z2650 36) 50) 51)
  have good : Claims4 f s2471392 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4086,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1202,Z2203,Z3231⟩,⟨(R Z550 u44 44),(R Z1424 u96 96),Z2366,Z3424⟩,⟨(R u71 Z723 71),(R Z1584 u96 96),Z2471,Z3710⟩,⟨Z993,(R u7 Z1974 7),Z2859,Z3873⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4120,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1293 u58 58),(R Z2271 u100 100),Z3292⟩,⟨(R (R Z601 u5 5) u9 9),Z1468,Z2385,Z3491⟩,⟨(R u1 Z795 1),(R (R (R Z1745 u66 66) u100 100) u114 114),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3749⟩,⟨(R u6 Z1060 6),(R u36 Z2016 36),Z2907,Z4017⟩⟩,⟨⟨⟨(R u73 Z453 73),Z4145,(R u73 Z453 73),(R u73 Z453 73)⟩,(R Z1344 u59 59),(R (R Z2325 u105 105) u125 125),Z3320⟩,⟨(R u6 Z644 6),Z1512,Z2409,Z3566⟩,⟨Z882,(R (R (R u36 Z1825 36) u44 44) u52 52),(R u50 Z2765 50),Z3786⟩,⟨(R u70 Z1100 70),(R u57 Z2076 57),Z3096,Z4038⟩⟩,⟨⟨(R u73 Z501 73),Z1385,Z2343,Z3372⟩,⟨Z682,Z1549,Z2429,Z3610⟩,⟨(R (R (R Z950 u67 67) u81 81) u115 115),(R u70 Z1935 70),(R u51 Z2811 51),Z3830⟩,⟨(R u71 Z1144 71),Z2161,Z3178,Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z4091 u32 32) u96 96),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u57 Z1220 57),(R (R Z2222 u105 105) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨Z556,Z1429,Z2371,Z3437⟩,⟨(R u71 Z730 71),(R u1 Z1655 1),Z2483,Z3716⟩,⟨Z1002,(R u71 Z1988 71),(R (R Z2881 u52 52) u64 64),Z3877⟩⟩,⟨⟨⟨(R u73 (R u65 Z399 65) 73),Z4124,(R u73 (R u65 Z399 65) 73),(R u73 (R u65 Z399 65) 73)⟩,Z1307,Z2277,Z3298⟩,⟨(R u73 Z613 73),(R (R Z1479 u89 89) u125 125),Z2389,Z3509⟩,⟨(R u1 Z806 1),(R u36 Z1751 36),(R (R (R Z2696 u100 100) u114 114) u115 115),Z3757⟩,⟨(R u6 Z1071 6),Z2025,Z2911,Z4022⟩⟩,⟨⟨⟨Z460,Z4165,Z460,Z460⟩,Z1365,Z2329,Z3325⟩,⟨(R u6 Z651 6),Z1517,Z2413,Z3572⟩,⟨Z898,(R u117 Z1886 117),(R u50 Z2770 50),Z3792⟩,⟨Z1110,Z2117,(R (R Z3100 u122 122) u123 123),Z4045⟩⟩,⟨⟨Z507,Z1395,Z2351,Z3378⟩,⟨(R u7 Z694 7),(R Z1555 u32 32),Z2433,Z3653⟩,⟨Z963,(R u70 Z1944 70),Z2815,Z3839⟩,⟨(R u71 Z1152 71),(R (R Z2168 u105 105) u122 122),(R (R Z3184 u58 58) u64 64),Z4067⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4098 u32 32) u96 96),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1231 57),Z2255,Z3247⟩,⟨Z574,Z1450,Z2377,Z3446⟩,⟨Z746,(R u50 Z1701 50),Z2487,Z3722⟩,⟨(R (R Z1027 u5 5) u53 53),(R u71 Z1997 71),Z2890,Z3881⟩⟩,⟨⟨⟨Z433,Z4131,Z433,Z433⟩,(R (R Z1318 u89 89) u122 122),Z2300,Z3307⟩,⟨Z622,Z1487,Z2394,Z3519⟩,⟨Z847,(R u51 Z1763 51),(R u117 (R u113 Z2733 113) 117),Z3762⟩,⟨(R u6 Z1077 6),Z2045,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z4029⟩⟩,⟨⟨Z474,(R Z1373 u123 123),Z2333,Z3333⟩,⟨(R u70 Z667 70),(R Z1529 u96 96),Z2418,Z3578⟩,⟨(R u51 Z907 51),(R u6 Z1909 6),(R u117 Z2782 117),Z3816⟩,⟨(R u7 Z1122 7),Z2135,(R u57 Z3106 57),Z4049⟩⟩,⟨⟨(R u73 Z516 73),Z1409,Z2357,Z3385⟩,⟨(R u7 Z701 7),Z1573,(R Z2459 u64 64),Z3661⟩,⟨(R Z976 u52 52),(R u70 Z1950 70),(R u117 Z2834 117),Z3858⟩,⟨Z1158,Z2185,(R (R Z3205 u122 122) u125 125),Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4113,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1277,Z2262,(R (R Z3260 u123 123) u125 125)⟩,⟨Z580,Z1454,Z2381,Z3472⟩,⟨(R (R Z786 u72 72) u96 96),(R u50 Z1710 50),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3737⟩,⟨(R u117 Z1039 117),(R u71 Z2003 71),Z2897,Z3885⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u9 9),Z4138,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1322,Z2306,(R Z3316 u96 96)⟩,⟨(R u6 Z635 6),Z1499,Z2399,Z3545⟩,⟨(R u50 Z858 50),(R u36 Z1803 36),(R u117 (R u113 Z2745 113) 117),Z3778⟩,⟨(R u70 Z1093 70),(R (R Z2063 u72 72) u100 100),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4033⟩⟩,⟨⟨Z493,Z1378,Z2339,Z3341⟩,⟨(R u70 Z674 70),Z1534,Z2422,Z3593⟩,⟨(R Z919 u3 3),(R u6 Z1921 6),Z2793,Z3826⟩,⟨(R u7 Z1129 7),(R Z2142 u58 58),(R u57 Z3118 57),Z4054⟩⟩,⟨⟨Z528,Z1416,Z2361,Z3413⟩,⟨(R u71 Z714 71),Z1579,Z2466,Z3696⟩,⟨Z982,(R u7 Z1965 7),Z2841,Z3862⟩,⟨(R (R Z1184 u8 8) u32 32),(R (R Z2194 u44 44) u59 59),(R (R Z3209 u122 122) u125 125),Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z4087,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,(R (R Z1210 u72 72) u96 96),(R (R Z2217 u105 105) u123 123),(R (R Z3232 u59 59) u64 64)⟩,⟨(R Z551 u44 44),(R Z1426 u96 96),Z2367,Z3425⟩,⟨(R u71 Z726 71),(R Z1585 u96 96),Z2472,Z3712⟩,⟨Z998,(R u7 Z1976 7),Z2862,Z3874⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4121,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1294 u58 58),(R Z2274 u100 100),Z3293⟩,⟨(R (R Z602 u5 5) u9 9),(R (R Z1476 u89 89) u125 125),Z2386,Z3500⟩,⟨(R u1 Z798 1),Z1746,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3750⟩,⟨(R u6 Z1063 6),Z2019,Z2908,Z4018⟩⟩,⟨⟨⟨(R u73 Z454 73),Z4146,(R u73 Z454 73),(R u73 Z454 73)⟩,(R Z1345 u59 59),(R Z2326 u125 125),Z3321⟩,⟨(R u6 Z647 6),Z1513,Z2410,Z3568⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),Z1863,(R u50 Z2766 50),Z3787⟩,⟨(R u70 Z1102 70),(R u57 Z2078 57),Z3097,Z4039⟩⟩,⟨⟨(R u73 Z503 73),Z1389,Z2345,Z3373⟩,⟨Z686,Z1550,Z2430,Z3613⟩,⟨Z951,(R u70 Z1938 70),(R u51 Z2812 51),Z3833⟩,⟨(R u71 Z1146 71),(R (R Z2164 u105 105) u122 122),(R (R Z3179 u58 58) u64 64),Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R Z4092 u32 32) u96 96),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u57 Z1223 57),Z2250,(R Z3237 u59 59)⟩,⟨Z557,Z1431,Z2372,Z3441⟩,⟨(R u71 Z732 71),Z1693,Z2484,Z3718⟩,⟨Z1003,(R u71 Z1991 71),(R (R Z2884 u52 52) u64 64),Z3878⟩⟩,⟨⟨⟨(R u73 (R u65 Z405 65) 73),Z4128,(R u73 (R u65 Z405 65) 73),(R u73 (R u65 Z405 65) 73)⟩,Z1309,Z2283,Z3301⟩,⟨Z616,(R (R Z1480 u89 89) u125 125),Z2390,Z3512⟩,⟨(R u1 Z809 1),(R u51 (R u36 Z1752 36) 51),(R (R (R Z2697 u100 100) u114 114) u115 115),Z3758⟩,⟨(R u6 Z1073 6),(R u36 Z2028 36),(R u57 Z2924 57),Z4023⟩⟩,⟨⟨⟨Z463,Z4166,Z463,Z463⟩,(R (R Z1370 u89 89) u123 123),Z2330,Z3327⟩,⟨(R u6 Z653 6),Z1525,Z2414,Z3574⟩,⟨Z900,(R u117 Z1892 117),(R u50 Z2771 50),Z3810⟩,⟨(R u7 Z1116 7),Z2122,(R (R Z3101 u122 122) u123 123),Z4046⟩⟩,⟨⟨Z510,Z1403,Z2353,Z3380⟩,⟨(R u7 Z695 7),(R Z1558 u32 32),Z2435,Z3654⟩,⟨Z968,(R u70 Z1946 70),(R u51 Z2823 51),Z3840⟩,⟨(R u71 Z1153 71),(R Z2169 u122 122),Z3198,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R Z4099 u32 32) u96 96),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1234 57),Z2256,Z3257⟩,⟨Z577,Z1451,Z2378,Z3469⟩,⟨Z752,(R u36 Z1704 36),(R u50 Z2560 50),Z3724⟩,⟨(R (R Z1028 u5 5) u53 53),(R u71 Z1999 71),Z2891,Z3882⟩⟩,⟨⟨⟨Z434,Z4132,Z434,Z434⟩,(R (R Z1319 u89 89) u122 122),Z2301,(R Z3313 u96 96)⟩,⟨(R u73 Z625 73),Z1488,Z2395,Z3521⟩,⟨(R u50 Z849 50),(R (R (R (R Z1795 u67 67) u97 97) u100 100) u115 115),(R u117 Z2736 117),Z3763⟩,⟨(R u70 Z1086 70),Z2051,Z3052,Z4030⟩⟩,⟨⟨Z480,(R (R Z1374 u89 89) u123 123),Z2334,Z3335⟩,⟨(R u70 Z668 70),(R Z1530 u96 96),Z2419,Z3579⟩,⟨(R u51 Z911 51),(R u6 Z1915 6),(R u117 Z2783 117),Z3817⟩,⟨(R u7 Z1124 7),(R (R Z2138 u44 44) u58 58),(R u57 Z3111 57),(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨Z519,Z1410,Z2358,Z3386⟩,⟨(R u7 Z703 7),Z1575,(R (R Z2460 u44 44) u64 64),Z3665⟩,⟨(R Z977 u52 52),(R u70 Z1951 70),(R u117 Z2835 117),Z3859⟩,⟨Z1163,Z2188,(R (R Z3206 u122 122) u125 125),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z4114,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1286,Z2265,(R Z3261 u125 125)⟩,⟨Z584,Z1456,Z2382,Z3477⟩,⟨(R (R Z789 u72 72) u96 96),(R (R (R (R Z1742 u66 66) u97 97) u100 100) u114 114),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3739⟩,⟨(R u117 Z1045 117),(R u71 Z2004 71),Z2902,Z3886⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u9 9),Z4139,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1325,Z2311,Z3317⟩,⟨(R u6 Z638 6),Z1500,Z2401,Z3546⟩,⟨(R u50 Z860 50),(R (R (R u36 Z1820 36) u44 44) u52 52),(R (R u117 Z2750 117) u125 125),Z3780⟩,⟨(R u70 Z1095 70),(R u57 Z2067 57),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4034⟩⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z1379,Z2340,Z3351⟩,⟨(R u70 Z676 70),Z1545,Z2424,Z3596⟩,⟨Z929,(R u6 Z1923 6),Z2794,Z3827⟩,⟨(R u7 Z1130 7),(R (R Z2143 u44 44) u58 58),(R u57 Z3124 57),Z4055⟩⟩,⟨⟨Z529,Z1417,Z2362,Z3415⟩,⟨(R u71 Z717 71),(R Z1581 u96 96),Z2467,Z3703⟩,⟨Z986,(R u7 Z1967 7),(R u117 Z2846 117),Z3863⟩,⟨(R (R Z1187 u8 8) u32 32),(R (R Z2195 u44 44) u59 59),(R Z3210 u122 122),Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4088,Z141,Z141⟩,(R (R Z1213 u72 72) u96 96),(R (R Z2219 u105 105) u123 123),(R (R Z3233 u59 59) u64 64)⟩,⟨(R Z552 u44 44),(R Z1427 u96 96),Z2368,Z3427⟩,⟨(R u71 Z727 71),(R u1 Z1649 1),Z2473,Z3713⟩,⟨Z1000,(R u7 Z1977 7),Z2863,Z3875⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4122,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1295 u58 58),(R Z2275 u100 100),Z3295⟩,⟨Z610,(R (R Z1477 u89 89) u125 125),Z2387,Z3505⟩,⟨(R u1 Z800 1),(R u36 Z1748 36),Z2691,Z3754⟩,⟨(R u6 Z1067 6),(R u36 Z2022 36),Z2909,(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u73 Z457 73),Z4163,(R u73 Z457 73),(R u73 Z457 73)⟩,(R Z1346 u59 59),(R (R Z2327 u105 105) u125 125),Z3323⟩,⟨(R u6 Z648 6),Z1514,Z2411,Z3569⟩,⟨(R (R (R Z895 u66 66) u81 81) u114 114),(R (R Z1875 u5 5) u53 53),Z2767,Z3789⟩,⟨(R u70 Z1103 70),(R u57 Z2081 57),Z3098,Z4040⟩⟩,⟨⟨(R u73 Z504 73),Z1390,Z2346,Z3375⟩,⟨(R u7 Z688 7),Z1552,Z2431,Z3620⟩,⟨Z952,(R u70 Z1940 70),(R u51 Z2813 51),Z3835⟩,⟨(R u71 Z1148 71),(R (R Z2166 u105 105) u122 122),(R (R Z3180 u58 58) u64 64),(R (R Z4064 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R Z4093 u32 32) u96 96),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u57 Z1225 57),Z2252,Z3245⟩,⟨Z562,Z1433,Z2374,Z3443⟩,⟨Z735,(R u50 (R u36 Z1696 36) 50),Z2485,Z3719⟩,⟨Z1004,(R u71 Z1993 71),(R (R Z2885 u52 52) u64 64),Z3879⟩⟩,⟨⟨⟨(R (R (R u73 Z417 73) u89 89) u105 105),Z4129,(R (R (R u73 Z417 73) u89 89) u105 105),(R (R (R u73 Z417 73) u89 89) u105 105)⟩,Z1312,Z2297,Z3302⟩,⟨(R u73 Z618 73),Z1481,Z2392,Z3515⟩,⟨(R Z814 u49 49),(R u51 (R u36 Z1754 36) 51),(R u117 Z2729 117),Z3759⟩,⟨(R u6 Z1074 6),(R Z2035 u8 8),(R u57 Z2925 57),Z4024⟩⟩,⟨⟨⟨Z466,Z4167,Z466,Z466⟩,(R (R Z1371 u89 89) u123 123),Z2331,Z3328⟩,⟨(R u70 Z661 70),Z1526,Z2415,Z3575⟩,⟨(R u51 Z902 51),(R (R Z1900 u69 69) u97 97),(R Z2777 u53 53),Z3811⟩,⟨(R u7 Z1118 7),Z2124,(R (R Z3102 u122 122) u123 123),Z4047⟩⟩,⟨⟨(R u73 Z512 73),Z1404,Z2354,Z3382⟩,⟨(R u7 Z697 7),Z1571,(R (R Z2456 u44 44) u64 64),Z3656⟩,⟨(R Z973 u52 52),(R u70 Z1947 70),(R u51 Z2824 51),Z3841⟩,⟨(R u71 Z1155 71),Z2170,Z3200,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),(R (R Z4100 u32 32) u96 96),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1269,Z2259,(R (R Z3258 u123 123) u125 125)⟩,⟨Z578,Z1452,Z2379,Z3470⟩,⟨(R (R Z760 u8 8) u32 32),(R u50 (R u36 Z1705 36) 50),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3733⟩,⟨Z1032,(R u71 Z2000 71),Z2894,Z3883⟩⟩,⟨⟨⟨Z437,Z4136,Z437,Z437⟩,(R (R Z1320 u89 89) u122 122),Z2302,(R Z3314 u96 96)⟩,⟨(R Z630 u69 69),Z1490,Z2396,Z3522⟩,⟨(R u50 Z854 50),(R (R (R (R Z1796 u67 67) u97 97) u100 100) u115 115),(R u117 (R u113 Z2738 113) 117),Z3775⟩,⟨(R u70 Z1089 70),(R (R Z2059 u72 72) u100 100),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4031⟩⟩,⟨⟨Z481,Z1375,Z2335,Z3337⟩,⟨(R u70 Z670 70),(R Z1531 u96 96),Z2420,Z3589⟩,⟨(R u51 Z913 51),(R u6 Z1918 6),(R u117 Z2787 117),Z3818⟩,⟨(R u7 Z1126 7),(R (R Z2140 u44 44) u58 58),(R u57 Z3112 57),Z4052⟩⟩,⟨⟨(R Z525 u67 67),Z1411,Z2359,Z3388⟩,⟨(R u7 Z704 7),Z1576,(R (R Z2461 u44 44) u64 64),Z3670⟩,⟨Z980,Z1952,(R u117 Z2836 117),Z3860⟩,⟨Z1170,(R (R Z2191 u44 44) u59 59),(R (R Z3207 u122 122) u125 125),Z4076⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4115,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1291 u58 58),Z2268,(R (R Z3263 u123 123) u125 125)⟩,⟨Z590,Z1457,Z2383,Z3479⟩,⟨(R (R Z790 u72 72) u96 96),(R (R (R (R Z1743 u66 66) u97 97) u100 100) u114 114),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3743⟩,⟨(R (R Z1051 u69 69) u81 81),Z2005,Z2903,Z4015⟩⟩,⟨⟨⟨(R u73 Z450 73),Z4143,(R u73 Z450 73),(R u73 Z450 73)⟩,Z1330,Z2317,Z3318⟩,⟨(R u6 Z641 6),(R Z1502 u32 32),Z2404,Z3563⟩,⟨(R u50 Z863 50),(R (R (R u36 Z1823 36) u44 44) u52 52),Z2753,Z3783⟩,⟨(R u70 Z1097 70),(R u57 Z2070 57),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨(R (R Z496 u3 3) u9 9),Z1383,Z2341,Z3352⟩,⟨(R u70 Z677 70),Z1546,Z2425,Z3598⟩,⟨(R (R (R Z947 u67 67) u81 81) u115 115),(R u6 Z1924 6),(R Z2805 u114 114),Z3828⟩,⟨(R u71 Z1139 71),Z2154,Z3158,Z4059⟩⟩,⟨⟨Z535,Z1421,Z2363,Z3417⟩,⟨(R u71 Z720 71),(R Z1582 u96 96),Z2468,Z3707⟩,⟨Z987,(R u7 Z1968 7),(R u117 Z2847 117),Z3866⟩,⟨Z1190,(R Z2196 u59 59),Z3211,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u36 Z161 36),Z4089,(R u36 Z161 36),(R u36 Z161 36)⟩,(R (R Z1214 u72 72) u96 96),(R (R Z2220 u105 105) u123 123),(R (R Z3234 u59 59) u64 64)⟩,⟨(R Z553 u44 44),Z1428,Z2369,Z3433⟩,⟨(R u71 Z729 71),(R u1 Z1653 1),Z2482,Z3715⟩,⟨Z1001,(R u7 Z1978 7),(R (R Z2880 u52 52) u64 64),Z3876⟩⟩,⟨⟨⟨(R u73 (R u65 Z396 65) 73),Z4123,(R u73 (R u65 Z396 65) 73),(R u73 (R u65 Z396 65) 73)⟩,Z1306,Z2276,Z3296⟩,⟨(R u73 Z612 73),(R Z1478 u125 125),Z2388,Z3508⟩,⟨(R u1 Z804 1),(R u51 (R u36 Z1749 36) 51),(R (R (R Z2694 u100 100) u114 114) u115 115),Z3756⟩,⟨(R u6 Z1069 6),(R u36 Z2023 36),Z2910,Z4021⟩⟩,⟨⟨⟨Z459,Z4164,Z459,Z459⟩,(R Z1348 u59 59),(R (R Z2328 u105 105) u125 125),Z3324⟩,⟨(R u6 Z650 6),Z1516,Z2412,Z3570⟩,⟨(R (R (R Z896 u66 66) u81 81) u114 114),(R u117 Z1881 117),Z2768,Z3791⟩,⟨Z1105,(R Z2086 u9 9),(R (R Z3099 u122 122) u123 123),Z4044⟩⟩,⟨⟨Z506,Z1391,Z2348,Z3376⟩,⟨(R u7 Z691 7),Z1553,Z2432,Z3652⟩,⟨Z962,(R u70 Z1941 70),Z2814,Z3837⟩,⟨(R u71 Z1150 71),(R (R Z2167 u105 105) u122 122),(R (R Z3181 u58 58) u64 64),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R (R Z4094 u32 32) u96 96),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 Z1229 57),Z2253,Z3246⟩,⟨Z565,Z1434,Z2376,Z3445⟩,⟨Z739,Z1698,Z2486,Z3721⟩,⟨Z1006,(R u71 Z1994 71),Z2886,Z3880⟩⟩,⟨⟨⟨Z421,Z4130,Z421,Z421⟩,(R (R Z1317 u89 89) u122 122),Z2299,Z3304⟩,⟨(R u73 Z619 73),Z1486,Z2393,Z3517⟩,⟨Z845,(R u51 Z1760 51),(R u117 (R u113 Z2732 113) 117),Z3760⟩,⟨(R u6 Z1076 6),Z2040,(R u57 Z2928 57),Z4028⟩⟩,⟨⟨(R Z473 u66 66),(R (R Z1372 u89 89) u123 123),Z2332,Z3331⟩,⟨(R u70 Z664 70),(R Z1528 u96 96),Z2416,Z3577⟩,⟨(R u51 Z905 51),Z1905,(R u117 Z2781 117),Z3813⟩,⟨(R u7 Z1120 7),Z2126,(R Z3104 u122 122),Z4048⟩⟩,⟨⟨(R u73 Z513 73),Z1405,Z2356,Z3384⟩,⟨(R u7 Z700 7),Z1572,(R (R Z2458 u44 44) u64 64),Z3658⟩,⟨(R Z975 u52 52),(R u70 Z1949 70),(R Z2830 u53 53),Z3854⟩,⟨(R u71 Z1156 71),Z2181,Z3204,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),(R (R Z4101 u32 32) u96 96),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1274,Z2261,(R (R Z3259 u123 123) u125 125)⟩,⟨Z579,Z1453,Z2380,Z3471⟩,⟨(R (R Z763 u8 8) u32 32),(R u50 (R u36 Z1707 36) 50),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3735⟩,⟨(R u117 Z1034 117),(R u71 Z2002 71),Z2896,Z3884⟩⟩,⟨⟨⟨Z440,Z4137,Z440,Z440⟩,(R Z1321 u122 122),Z2304,(R Z3315 u96 96)⟩,⟨Z633,Z1491,Z2398,Z3524⟩,⟨Z856,(R u36 Z1800 36),(R u117 (R u113 Z2739 113) 117),Z3776⟩,⟨(R u70 Z1091 70),(R (R Z2060 u72 72) u100 100),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4032⟩⟩,⟨⟨Z484,Z1377,Z2337,Z3339⟩,⟨(R u70 Z673 70),(R Z1533 u96 96),Z2421,Z3591⟩,⟨(R u51 Z916 51),(R u6 Z1920 6),(R u117 Z2788 117),Z3823⟩,⟨(R u7 Z1127 7),(R (R Z2141 u44 44) u58 58),(R u57 Z3117 57),Z4053⟩⟩,⟨⟨Z527,Z1415,Z2360,Z3390⟩,⟨(R u7 Z706 7),Z1578,Z2464,Z3690⟩,⟨Z981,Z1958,Z2840,Z3861⟩,⟨Z1176,(R (R Z2193 u44 44) u59 59),(R Z3208 u125 125),(R (R Z4077 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z4119,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1292 u58 58),(R Z2270 u100 100),Z3291⟩,⟨Z596,Z1462,Z2384,Z3488⟩,⟨(R (R Z791 u72 72) u96 96),(R (R (R Z1744 u66 66) u97 97) u114 114),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3746⟩,⟨Z1057,Z2011,Z2906,Z4016⟩⟩,⟨⟨⟨(R u73 Z451 73),Z4144,(R u73 Z451 73),(R u73 Z451 73)⟩,Z1333,(R (R Z2323 u105 105) u125 125),Z3319⟩,⟨(R u6 Z642 6),(R Z1505 u32 32),Z2406,Z3564⟩,⟨(R Z866 u2 2),(R (R (R u36 Z1824 36) u44 44) u52 52),(R u50 Z2764 50),Z3784⟩,⟨(R u70 Z1099 70),(R u57 Z2072 57),Z3095,Z4037⟩⟩,⟨⟨(R (R Z500 u3 3) u9 9),Z1384,Z2342,Z3353⟩,⟨(R u70 Z679 70),Z1547,Z2427,Z3602⟩,⟨(R (R (R Z948 u67 67) u81 81) u115 115),(R u6 Z1925 6),Z2806,Z3829⟩,⟨(R u71 Z1142 71),Z2156,Z3167,Z4061⟩⟩,⟨⟨Z538,(R Z1422 u96 96),Z2365,Z3422⟩,⟨(R u71 Z721 71),(R Z1583 u96 96),Z2469,Z3708⟩,⟨Z992,(R u7 Z1971 7),(R Z2857 u115 115),Z3868⟩,⟨Z1196,Z2201,Z3225,Z4082⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471392 ok2471392)
