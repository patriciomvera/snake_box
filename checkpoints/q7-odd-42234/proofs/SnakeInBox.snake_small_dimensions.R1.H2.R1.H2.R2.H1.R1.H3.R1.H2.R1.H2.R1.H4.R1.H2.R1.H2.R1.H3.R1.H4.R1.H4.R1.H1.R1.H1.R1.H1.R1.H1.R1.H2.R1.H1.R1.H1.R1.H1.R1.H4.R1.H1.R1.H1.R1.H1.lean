import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2474025 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3162383) (lf 548869) (lf 548869)) (node (lf 125905424130211) (lf 1736721) (lf 125905424130211) (lf 125905424130211)) (lf 68723570810925) (lf 6376087639)) (node (node (lf 927837191354318982) (lf 3359035) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 128655343566906) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595545776) (lf 1062975421309026468)) (node (node (lf 1253401) (lf 3359079) (lf 1253401) (lf 1253401)) (lf 106114751783085) (lf 12175328519692063694914) (lf 68726792478765)) (node (node (lf 2214846487) (lf 1089608) (lf 2214846487) (lf 2214846487)) (lf 8120639529) (lf 12470404365078690807826) (lf 3080313))) (node (node (node (lf 565253) (lf 3408153) (lf 565253) (lf 565253)) (node (lf 56628003282983) (lf 16912449553) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472877) (lf 17248805081)) (node (node (lf 5570224147) (lf 3195205) (lf 5570224147) (lf 5570224147)) (node (lf 7315234853) (lf 14630469704) (lf 7315234853) (lf 7315234853)) (lf 1017924579749298371) (lf 135805726941383)) (node (node (lf 119309428007061) (lf 3408241) (lf 119309428007061) (lf 119309428007061)) (lf 12148170915) (lf 6241755211) (lf 1135037413930598604)) (node (node (lf 14966579351) (lf 16644087928) (lf 14966579351) (lf 14966579351)) (lf 136901614280873) (lf 1540282755446259734) (lf 1153058409375531192))) (node (node (node (lf 79791760533807327459983364) (lf 3227941) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663433) (lf 98967321215016) (lf 26940786663433) (lf 26940786663433)) (lf 4362592303) (lf 6778806307)) (node (node (lf 10182836931262867980292) (lf 3293515) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4228259887) (lf 125358687682646) (lf 4228259887) (lf 4228259887)) (lf 1026937276964839556) (lf 136355080077480)) (node (node (lf 120407194837147) (lf 3449251) (lf 120407194837147) (lf 120407194837147)) (lf 103915996995749) (lf 1695823) (lf 7449960495)) (node (node (lf 7084274890716363292816) (lf 589831) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11584834534455803985946) (lf 136903762043033) (lf 901182))) (node (node (node (lf 1679533) (lf 3309867) (lf 1679533) (lf 1679533)) (node (lf 128104984289417) (lf 14228553780) (lf 128104984289417) (lf 128104984289417)) (lf 11806208975238779568160) (lf 1876069)) (node (node (lf 1237015) (lf 3195229) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 138553766936676) (lf 16040452263) (lf 16040452263)) (lf 1035941177349128326) (lf 131407411765419)) (node (node (lf 2214830101) (lf 1089543) (lf 2214830101) (lf 2214830101)) (lf 3422871575) (lf 14966972615) (lf 13577312605488510795824)) (node (node (lf 15235080355) (lf 16643981319) (lf 15235080355) (lf 15235080355)) (lf 855786745484361882) (lf 12765570287955624935450) (lf 3318163)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293455) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692598437) (lf 14630469649) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187765) (lf 6376054863)) (node (node (lf 401425) (lf 3178813) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 12885491776) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602263833815416992) (lf 1612349146651181126)) (node (node (lf 18143619751945) (lf 3506535) (lf 18143619751945) (lf 18143619751945)) (lf 864788446912544912) (lf 129206375243971) (lf 68727060930637)) (node (node (lf 4228112411) (lf 14362386518) (lf 4228112411) (lf 4228112411)) (lf 66524816023605) (lf 14497259668) (lf 25233924152))) (node (node (node (lf 1613957) (lf 3522841) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 102264782405656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7084401006900703232156) (lf 14564335777)) (node (node (lf 10403094675) (lf 3211591) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 917576) (lf 12684992683) (lf 12684992683)) (lf 55530505150531) (lf 9076870068535266394278)) (node (node (lf 7969822190145161576596) (lf 3506545) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 837768498751226002) (lf 7315529805) (lf 9298226494919463764140)) (node (node (lf 35736342749209) (lf 1105937) (lf 35736342749209) (lf 35736342749209)) (lf 136902151184537) (lf 135804250415303) (lf 208915598770236))) (node (node (node (lf 368657) (lf 3227943) (lf 368657) (lf 368657)) (node (lf 10920724715757726105608) (lf 14228455464) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 4228341791) (lf 7181459523)) (node (node (lf 99516339626131) (lf 3211601) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 136353804124246) (lf 7449468971) (lf 7449468971)) (lf 47834058006599) (lf 61030076801067)) (node (node (lf 102815008776339) (lf 3187075) (lf 102815008776339) (lf 102815008776339)) (lf 101716973625493) (lf 7449747535) (lf 131407411994831)) (node (node (lf 3422855203) (lf 14362001415) (lf 3422855203) (lf 3422855203)) (lf 105016045559963) (lf 16711884953) (lf 7382745150))) (node (node (node (lf 647185) (lf 3375413) (lf 647185) (lf 647185)) (node (lf 8560118005452542083208) (lf 126455917625396) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691421857) (lf 1603340847750594596)) (node (node (lf 47830836387863) (lf 3277151) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737416622121) (lf 138553901154406) (lf 35737416622121) (lf 35737416622121)) (lf 40136939708425) (lf 1071986469458493610)) (node (node (lf 6241361941) (lf 1187973) (lf 6241361941) (lf 6241361941)) (lf 1396146674166186006) (lf 1712209) (lf 811059)) (node (node (lf 1351717) (lf 10200743953) (lf 1351717) (lf 1351717)) (lf 35738222026781) (lf 14899962058) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 3424531) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 15435874321) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 103916399665325) (lf 14967070927)) (node (node (lf 1450129) (lf 3309885) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 125357211287616) (lf 3288703019) (lf 3288703019)) (lf 5570601027) (lf 13208364209366475784230)) (node (node (lf 10330428900450345582600) (lf 3441003) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3959857203) (lf 129207314800843) (lf 110016382146554406048989228)) (node (node (lf 6375858207) (lf 15301910628) (lf 6375858207) (lf 6375858207)) (lf 35737953443865) (lf 1761367) (lf 141303956185305))) (node (node (node (lf 319495) (lf 3277083) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 117657945423896) (lf 127005338427555) (lf 127005338427555)) (lf 9298010295745849426076) (lf 140752388292768)) (node (node (lf 12013756563) (lf 3408201) (lf 12013756563) (lf 12013756563)) (node (lf 15906250925) (lf 14631469146) (lf 15906250925) (lf 15906250925)) (lf 117111747289283) (lf 9076870067985174806694)) (node (node (lf 1269787) (lf 3424627) (lf 1269787) (lf 1269787)) (lf 33538930286613) (lf 100344827939109294114947140) (lf 7584211051)) (node (node (lf 106113677910173) (lf 11274616839) (lf 106113677910173) (lf 106113677910173)) (lf 1116998273120764056) (lf 1108007568621101206) (lf 17181941996))) (node (node (node (lf 630813) (lf 3424553) (lf 630813) (lf 630813)) (node (lf 101716168335525) (lf 126455112319016) (lf 101716168335525) (lf 101716168335525)) (lf 106115691405471) (lf 15772459235)) (node (node (lf 117108525703317) (lf 3408215) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 128657491050586) (lf 11879702699) (lf 11879702699)) (lf 56630687948871) (lf 13355929156955920744490)) (node (node (lf 837756402579759250) (lf 3416479) (lf 837756402579759250) (lf 837756402579759250)) (lf 828761849185206420) (lf 7449862223) (lf 131407344681134)) (node (node (lf 6644097059) (lf 15301640199) (lf 6644097059) (lf 6644097059)) (lf 105015911276715) (lf 52233044189259) (lf 17249018049))) (node (node (node (lf 1433745) (lf 3506485) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 138550545711156) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744801) (lf 130307497681093)) (node (node (lf 84023517438318590189256710) (lf 3228003) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695672361) (lf 16643981424) (lf 62125695672361) (lf 62125695672361)) (lf 12101424440460528091144) (lf 62129722712165)) (node (node (lf 10537361557) (lf 11275378728) (lf 10537361557) (lf 10537361557)) (lf 4362543157) (lf 12396716465226540220432) (lf 2023603)) (node (node (lf 29140078370853) (lf 12080021521) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860085) (lf 122060489179290) (lf 3178761)))) (node (node (node (node (lf 1089541) (lf 3227925) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 917521) (lf 1368103) (lf 1368103)) (lf 139100906021021) (lf 122610245099727)) (node (node (lf 1812111379) (lf 3440961) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 136352327729216) (lf 3288703013) (lf 3288703013)) (lf 13624713411) (lf 131407277777063)) (node (node (lf 88520954912905) (lf 3285391) (lf 88520954912905) (lf 88520954912905)) (lf 417827) (lf 1053962173398221003) (lf 139104127639757)) (node (node (lf 10671579287) (lf 15704563818) (lf 10671579287) (lf 10671579287)) (lf 106115288703145) (lf 52232641372183) (lf 1153058410315186392))) (node (node (node (lf 1368199) (lf 3277089) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 128653061865496) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 4362592315) (lf 1859683)) (node (node (lf 29138736029715) (lf 3539273) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 1736816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 954875284410613892) (lf 136904835899561)) (node (node (lf 50031738707987) (lf 3252619) (lf 50031738707987) (lf 50031738707987)) (lf 11363464594523139899412) (lf 14027432133) (lf 7584211023)) (node (node (lf 106113677893785) (lf 12482723847) (lf 106113677893785) (lf 106113677893785)) (lf 34638710399019) (lf 136903762043093) (lf 16980476092))) (node (node (node (lf 1417361) (lf 3162411) (lf 1417361) (lf 1417361)) (node (lf 128105521160359) (lf 138549740404776) (lf 128105521160359) (lf 128105521160359)) (lf 35738356260913) (lf 15504007363)) (node (node (lf 7822122132367603810436) (lf 3539287) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 126459138850916) (lf 11745452199) (lf 11745452199)) (lf 127007486173379) (lf 130307900334283)) (node (node (lf 2214830107) (lf 3539325) (lf 2214830107) (lf 2214830107)) (lf 4228325399) (lf 16040730831) (lf 62129856716849)) (node (node (lf 12013838499) (lf 15704342535) (lf 12013838499) (lf 12013838499)) (lf 855787295844221098) (lf 52232909905995) (lf 3195139))) (node (node (node (lf 1695879) (lf 3424567) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 117660227125306) (lf 129204361732267) (lf 129204361732267)) (lf 141300197728417) (lf 130307497435301)) (node (node (lf 711652314142883974) (lf 3424613) (lf 711652314142883974) (lf 711652314142883974)) (lf 91882494582086001678942224) (lf 1663051) (lf 68726792478821)) (node (node (lf 12684861589) (lf 12483338298) (lf 12684861589) (lf 12684861589)) (lf 4362543145) (lf 5839151171) (lf 16712130775)) (node (node (lf 88253503491431971867082756) (lf 12885426193) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738221977629) (lf 1567320846287716380) (lf 3244301))))) (node (node (node (node (node (lf 286739) (lf 3211535) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 1736849) (lf 125905692565667) (lf 125905692565667)) (lf 68723570810909) (lf 52232909938719)) (node (node (lf 1187857) (lf 3391803) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 12483166266) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595545760) (lf 1062977070777794724)) (node (node (lf 18143619768341) (lf 3408231) (lf 18143619768341) (lf 18143619768341)) (lf 106114751783081) (lf 120410416455883) (lf 68727060930661)) (node (node (lf 4228128799) (lf 1736709) (lf 4228128799) (lf 4228128799)) (lf 8120639513) (lf 119311307415701) (lf 25233924152))) (node (node (node (lf 1122437) (lf 3424537) (lf 1122437) (lf 1122437)) (node (lf 6912548903) (lf 16912621692) (lf 6912548903) (lf 6912548903)) (lf 139101174472861) (lf 14967054497)) (node (node (lf 5570256915) (lf 3227973) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 15301640264) (lf 7315365933) (lf 7315365933)) (lf 1613893) (lf 131407143297191)) (node (node (lf 119309428072601) (lf 3441009) (lf 119309428072601) (lf 119309428072601)) (lf 12148170899) (lf 7315497035) (lf 1135037413930598572)) (node (node (lf 14966841503) (lf 16912449541) (lf 14966841503) (lf 14966841503)) (lf 136901614280857) (lf 12617996332616565440534) (lf 2072701))) (node (node (node (lf 684626317392527492) (lf 3309861) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786647049) (lf 102265856147496) (lf 26940786647049) (lf 26940786647049)) (lf 4362592287) (lf 7181492323)) (node (node (lf 86321931657363) (lf 3342667) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 126458199326806) (lf 7449485359) (lf 7449485359)) (lf 1630279) (lf 1925227)) (node (node (lf 102814874558611) (lf 3473785) (lf 102814874558611) (lf 102814874558611)) (lf 103915996995733) (lf 5436465227) (lf 7449927759)) (node (node (lf 1335331) (lf 1105992) (lf 1335331) (lf 1335331)) (lf 11584825526706189451290) (lf 16711885013) (lf 770110))) (node (node (node (lf 918828892453732484) (lf 3178801) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 117659824472116) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208975238511067168) (lf 59930162520101)) (node (node (lf 1677910035) (lf 3244381) (lf 1677910035) (lf 1677910035)) (node (lf 16040583343) (lf 128658296356966) (lf 16040583343) (lf 16040583343)) (lf 1035945575395639430) (lf 129207851638955)) (node (node (lf 4093911069) (lf 139269) (lf 4093911069) (lf 4093911069)) (lf 4228177943) (lf 16040714439) (lf 1657386792661942320)) (node (node (lf 12013887651) (lf 16644104312) (lf 12013887651) (lf 12013887651)) (lf 1548349) (lf 12765561280206010400794) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3326223) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 14630920282) (lf 125906229469349) (lf 125906229469349)) (lf 106115557187757) (lf 6376054815)) (node (node (lf 663569) (lf 3195197) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 14228652096) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1597507) (lf 1612349146651181094)) (node (node (lf 10330428900450345598996) (lf 3539303) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 864788446778294416) (lf 129207314784459) (lf 68727060930605)) (node (node (lf 6375596059) (lf 14630469637) (lf 6375596059) (lf 6375596059)) (lf 31339638497305) (lf 118761551593620) (lf 141303956300009))) (node (node (node (lf 1105927) (lf 3162395) (lf 1105927) (lf 1105927)) (node (lf 96218610196643) (lf 105563317338136) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401697964) (lf 17248755873)) (node (node (lf 12013707411) (lf 3227975) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 16643981384) (lf 15906218155) (lf 15906218155)) (lf 55530505183301) (lf 8781695141208057757862)) (node (node (lf 7969822186296669536392) (lf 3539313) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1482805) (lf 6241755205) (lf 1135037413527748780)) (node (node (lf 35736342732825) (lf 1187975) (lf 35736342732825) (lf 35736342732825)) (lf 136901614182553) (lf 122609976533143) (lf 208915598639164))) (node (node (node (lf 630801) (lf 3309863) (lf 630801) (lf 630801)) (node (lf 10920724719606218145800) (lf 117659019165736) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 516143) (lf 7181459491)) (node (node (lf 117108525670547) (lf 3342673) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 138552827412566) (lf 4228243495) (lf 4228243495)) (lf 56630151028807) (lf 13355938164705535475786)) (node (node (lf 120407194820755) (lf 3219847) (lf 120407194820755) (lf 120407194820755)) (lf 103915996881045) (lf 6375989323) (lf 131407411994799)) (node (node (lf 6644080675) (lf 14362402902) (lf 6644080675) (lf 6644080675)) (lf 103916399648939) (lf 1117012018962530456) (lf 17249050873))) (node (node (node (lf 385055) (lf 3391797) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 128654940913716) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744829) (lf 1603336999258325028)) (node (node (lf 5838675991) (lf 3318163) (lf 5838675991) (lf 5838675991)) (node (lf 62125695688745) (lf 15704391786) (lf 62125695688745) (lf 62125695688745)) (lf 44535120437257) (lf 1062978719843958954)) (node (node (lf 6241624093) (lf 10200743941) (lf 6241624093) (lf 6241624093)) (lf 1396149973103722518) (lf 62127843434569) (lf 679987)) (node (node (lf 29139809902627) (lf 10201735192) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311931) (lf 14899962010) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3473683) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 15436226662) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 103916399665309) (lf 14967070879)) (node (node (lf 1712273) (lf 3350935) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 126456722931776) (lf 3020251173) (lf 3020251173)) (lf 6644342851) (lf 128108608643271)) (node (node (lf 88520954929301) (lf 3457387) (lf 88520954929301) (lf 88520954929301)) (lf 3557187619) (lf 129207314768067) (lf 139104127639781)) (node (node (lf 10805829787) (lf 15435874309) (lf 10805829787) (lf 10805829787)) (lf 66524816023593) (lf 52232641470535) (lf 141303956185273))) (node (node (node (lf 581639) (lf 3490077) (lf 581639) (lf 581639)) (node (lf 783718705347707014) (lf 119856968712216) (lf 783718705347707014) (lf 783718705347707014)) (lf 9298023808193998979228) (lf 140752388227232)) (node (node (lf 801725406134829203) (lf 3424585) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12684992677) (lf 15302557796) (lf 12684992677) (lf 12684992677)) (lf 125907840311491) (lf 136904835916005)) (node (node (lf 50029725442067) (lf 3473779) (lf 50029725442067) (lf 50029725442067)) (lf 11363464596172608782372) (lf 14027432139) (lf 62129856929839)) (node (node (lf 106113677910169) (lf 11275395112) (lf 106113677910169) (lf 106113677910169)) (lf 1116994424494424216) (lf 1108004270018969750) (lf 140754468831420))) (node (node (node (lf 630829) (lf 3457321) (lf 630829) (lf 630829)) (node (lf 128104447402149) (lf 128654135607336) (lf 128104447402149) (lf 128104447402149)) (lf 105565935485086) (lf 15369789635)) (node (node (lf 117110136316053) (lf 3424599) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 14630649946) (lf 11879702695) (lf 11879702695)) (lf 98530627489893313900199942) (lf 13355938164155175485482)) (node (node (lf 981871590655615122) (lf 3441021) (lf 981871590655615122) (lf 981871590655615122)) (lf 846776247694688404) (lf 14027448523) (lf 131407076245678)) (node (node (lf 87650737709102135901454371) (lf 15301927012) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105015911276699) (lf 52233044189211) (lf 141304157634752))) (node (node (node (lf 1695889) (lf 3522869) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 105565599039546) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557171361) (lf 130307766132933)) (node (node (lf 118207768879251) (lf 3309923) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446957) (lf 16912449648) (lf 62126769446957) (lf 62126769446957)) (lf 1477220814650114056) (lf 68727060930667)) (node (node (lf 12684861595) (lf 12080021509) (lf 12684861595) (lf 12684861595)) (lf 3825639465) (lf 14027448525) (lf 1859763)) (node (node (lf 55528357437477) (lf 12080783412) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860077) (lf 68725718605901) (lf 3211529)))) (node (node (node (node (lf 73733) (lf 3277077) (lf 73733) (lf 73733)) (node (lf 2751782947) (lf 1187952) (lf 2751782947) (lf 2751782947)) (lf 106115557138605) (lf 122610245099679)) (node (node (lf 3422724115) (lf 3473729) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 138551351017536) (lf 4094042157) (lf 4094042157)) (lf 15235326147) (lf 135805324288199)) (node (node (lf 101715631349909) (lf 3309935) (lf 101715631349909) (lf 101715631349909)) (lf 417811) (lf 1679437) (lf 139104127639725)) (node (node (lf 12819095707) (lf 917509) (lf 12819095707) (lf 12819095707)) (lf 106115288703129) (lf 1540282755446358086) (lf 1153058410315186360))) (node (node (node (lf 1630343) (lf 3522851) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 10201464856) (lf 1384489) (lf 1384489)) (lf 4362592303) (lf 6913040483)) (node (node (lf 29139004465171) (lf 3162443) (lf 29139004465171) (lf 29139004465171)) (node (lf 1433647) (lf 16644735096) (lf 1433647) (lf 1433647)) (lf 1026932878448541828) (lf 136355080093924)) (node (node (lf 10404224882845128286226) (lf 3375481) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464596172608667668) (lf 15906513101) (lf 7584210991)) (node (node (lf 10805813401) (lf 12483354682) (lf 10805813401) (lf 10805813401)) (lf 34638576115755) (lf 119311441764505) (lf 140754468831420))) (node (node (node (lf 1679505) (lf 3195179) (lf 1679505) (lf 1679505)) (node (lf 97318121808009) (lf 102266661453876) (lf 97318121808009) (lf 97318121808009)) (lf 35738221944865) (lf 15504007331)) (node (node (lf 7822230218758660702340) (lf 3359067) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226795) (lf 128658162139236) (lf 12819226795) (lf 12819226795)) (lf 127008023044291) (lf 130307900334251)) (node (node (lf 1946378261) (lf 3383707) (lf 1946378261) (lf 1946378261)) (lf 3825524759) (lf 13893198023) (lf 1657386792662171728)) (node (node (lf 15235063971) (lf 15704580202) (lf 15235063971) (lf 15235063971)) (lf 855787295844221082) (lf 52232909905947) (lf 3219847))) (node (node (node (lf 1433759) (lf 3473719) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 119859250413626) (lf 102815948431523) (lf 102815948431523)) (lf 141300197695649) (lf 1062977070778040516)) (node (node (lf 963853893275631750) (lf 3457381) (lf 963853893275631750) (lf 963853893275631750)) (lf 91882494649641645491191824) (lf 50032947060803) (lf 59930565189709)) (node (node (lf 846764701413228692) (lf 12885426181) (lf 846764701413228692) (lf 846764701413228692)) (lf 4362543129) (lf 5839151123) (lf 16577781975)) (node (node (lf 88255274378863047984037892) (lf 12886089792) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723839311925) (lf 1567320846287601692) (lf 3260685))))) (node (node (node (node (node (lf 548883) (lf 3244303) (lf 548883) (lf 548883)) (node (lf 125906229436579) (lf 14362001425) (lf 125906229436579) (lf 125906229436579)) (lf 95507501207548606221221916) (lf 6376087631)) (node (node (lf 139273) (lf 3440955) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 136351925076026) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595480224) (lf 1892455)) (node (node (lf 13745439023113) (lf 3424615) (lf 13745439023113) (lf 13745439023113)) (lf 106114751766697) (lf 129206509478091) (lf 62129722662989)) (node (node (lf 6375612447) (lf 1736837) (lf 6375612447) (lf 6375612447)) (lf 35737953542185) (lf 14497259716) (lf 25233924152))) (node (node (node (lf 1220741) (lf 3473689) (lf 1220741) (lf 1220741)) (node (lf 6912532515) (lf 92369177608216) (lf 6912532515) (lf 6912532515)) (lf 139100905971885) (lf 17248805025)) (node (node (lf 82814444134824463330082835) (lf 3293509) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 15435874376) (lf 11879686315) (lf 11879686315)) (lf 42336097181763) (lf 135805189808295)) (node (node (lf 6789122479188201341064) (lf 3457393) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824099) (lf 5436448837) (lf 1067481769849749676)) (node (node (lf 8191210140627843104918) (lf 16912523388) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288604825) (lf 122610110881991) (lf 68726792364093))) (node (node (node (lf 756683911430455428) (lf 3162407) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10920724719606218145828) (lf 105564391079976) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 516155) (lf 6913024067)) (node (node (lf 99516071190675) (lf 3457357) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 128657222615126) (lf 3154468903) (lf 3154468903)) (lf 47833655337027) (lf 61030211084331)) (node (node (lf 120407060603027) (lf 3506553) (lf 120407060603027) (lf 120407060603027)) (lf 99517816152213) (lf 5436465223) (lf 7449927727)) (node (node (lf 2617548835) (lf 1736711) (lf 2617548835) (lf 2617548835)) (lf 11584834533905444192282) (lf 14564368537) (lf 7382745150))) (node (node (node (lf 253969) (lf 3211569) (lf 253969) (lf 253969)) (node (lf 8560118009301034123428) (lf 119858847760436) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11806208974138999439392) (lf 59930162274341)) (node (node (lf 47830433718291) (lf 3277149) (lf 47830433718291) (lf 47830433718291)) (node (lf 8781505959783715651750) (lf 15435956326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1035945575865442438) (lf 1071986469458690250)) (node (node (lf 6241394717) (lf 1187845) (lf 6241394717) (lf 6241394717)) (lf 1396149973103820838) (lf 16040845519) (lf 1657386792527724592)) (node (node (lf 15235113123) (lf 16912449543) (lf 15235113123) (lf 15235113123)) (lf 35738222026805) (lf 12765570287405265141786) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 3358995) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 15301640209) (lf 125906229502117) (lf 125906229502117)) (lf 106115557187741) (lf 12913148743045081579550)) (node (node (lf 1187977) (lf 3244349) (lf 1187977) (lf 1187977)) (node (lf 1053944579064430763) (lf 117660629778496) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 4765294659) (lf 1612345298024710182)) (node (node (lf 10330428896601853558792) (lf 3359083) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1466419) (lf 120410416439491) (lf 68726792429645)) (node (node (lf 4228112407) (lf 14630821978) (lf 4228112407) (lf 4228112407)) (lf 66524279119913) (lf 14295793812) (lf 136905775456473))) (node (node (node (lf 73735) (lf 3195163) (lf 73735) (lf 73735)) (node (lf 127004935774371) (lf 10201137176) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808194401697948) (lf 140752388292816)) (node (node (lf 10403111059) (lf 3342663) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 16912449608) (lf 11879686309) (lf 11879686309)) (lf 11953832472922519257092) (lf 9076843046387410583718)) (node (node (lf 7969822190145161576584) (lf 3359091) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661834789) (lf 7315497029) (lf 1957999)) (node (node (lf 10625473221738958618640) (lf 10200743943) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 864792845361676440) (lf 1108007568621101254) (lf 1711436585126035516))) (node (node (node (lf 237573) (lf 3375401) (lf 237573) (lf 237573)) (node (lf 10920724719606218129416) (lf 119858042454056) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 516127) (lf 106993846205060452603936802)) (node (node (lf 117110136283283) (lf 3277139) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 125358956118106) (lf 7449468967) (lf 7449468967)) (lf 56630687899719) (lf 13355938164705535475754)) (node (node (lf 120409073901723) (lf 3375485) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163571364) (lf 6375989319) (lf 131407344877774)) (node (node (lf 2886000675) (lf 14630469639) (lf 2886000675) (lf 2886000675)) (lf 103916399648923) (lf 1794139) (lf 141304224751809))) (node (node (node (lf 9961593105864873607174) (lf 3424565) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 12080513076) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691389089) (lf 1603340847750348836)) (node (node (lf 5838659603) (lf 3342687) (lf 5838659603) (lf 5838659603)) (node (lf 62126769446959) (lf 136355146301546) (lf 62126769446959) (lf 62126769446959)) (lf 1477224663142154308) (lf 1071985919098699946)) (node (node (lf 85837127663781805736280084) (lf 10201636888) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1396149972701069334) (lf 62127843418185) (lf 203416228479026)) (node (node (lf 55528088969251) (lf 11274616849) (lf 55528088969251) (lf 55528088969251)) (lf 33539064504365) (lf 122060489179290) (lf 3547567)))) (node (node (node (node (lf 1597603) (lf 3178773) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 15704342545) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100906021045) (lf 14967038159)) (node (node (lf 1204243) (lf 3375425) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 128655746220096) (lf 4094009387) (lf 4094009387)) (lf 5033746499) (lf 135805726957799)) (node (node (lf 101715094462613) (lf 3309933) (lf 101715094462613) (lf 101715094462613)) (lf 3557187603) (lf 981897982156300482) (lf 130307900350669)) (node (node (lf 10805829783) (lf 15436128358) (lf 10805829783) (lf 10805829783)) (lf 66524816023577) (lf 52232641470487) (lf 141303956054201))) (node (node (node (lf 1122439) (lf 3178785) (lf 1122439) (lf 1122439)) (node (lf 1035920284480454790) (lf 125354526933016) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1564735) (lf 1153043564894748832)) (node (node (lf 1220629) (lf 3457353) (lf 1220629) (lf 1220629)) (node (lf 15906218149) (lf 15436775526) (lf 15906218149) (lf 15906218149)) (lf 125908377182403) (lf 128108608659625)) (node (node (lf 50031738724379) (lf 3506547) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608782356) (lf 13758980293) (lf 7584211047)) (node (node (lf 10805829785) (lf 12080021511) (lf 10805829785) (lf 10805829785)) (lf 1116998273120665752) (lf 1108007568553853078) (lf 17181941948))) (node (node (node (lf 9887797121271134814212) (lf 3506473) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824393) (lf 11275206696) (lf 97318121824393) (lf 97318121824393)) (lf 105015844126878) (lf 15369789603)) (node (node (lf 117110136348821) (lf 3473751) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 136354072559706) (lf 12819243183) (lf 12819243183)) (lf 98531217821735768159698950) (lf 131407546245323)) (node (node (lf 981886983952621714) (lf 3473789) (lf 981886983952621714) (lf 981886983952621714)) (lf 846777897163456660) (lf 14027448519) (lf 62129856946257)) (node (node (lf 11208532131) (lf 15435874311) (lf 11208532131) (lf 11208532131)) (lf 105015911211163) (lf 51133398278219) (lf 3162371))) (node (node (node (lf 1302663) (lf 3359031) (lf 1302663) (lf 1302663)) (node (lf 10994736881380318609451) (lf 12482838586) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197728441) (lf 130307766132901)) (node (node (lf 118208171548823) (lf 3375461) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446953) (lf 138555109113976) (lf 62126769446953) (lf 62126769446953)) (lf 1477224663142154248) (lf 62129722712141)) (node (node (lf 10805813397) (lf 12080685108) (lf 10805813397) (lf 10805813397)) (lf 3825639449) (lf 114912791199888) (lf 16510632114)) (node (node (lf 55528894308389) (lf 12482723857) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860061) (lf 68725718605853) (lf 3178765)))) (node (node (node (node (lf 172037) (lf 3227927) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 16643981329) (lf 56627600613411) (lf 56627600613411)) (lf 106115557138589) (lf 1004422578034032798)) (node (node (lf 5570207763) (lf 3522881) (lf 5570207763) (lf 5570207763)) (node (lf 7315267629) (lf 1736776) (lf 7315267629) (lf 7315267629)) (lf 13624729795) (lf 135805324288167)) (node (node (lf 119307817394325) (lf 3342703) (lf 119307817394325) (lf 119307817394325)) (lf 3959840787) (lf 5436448843) (lf 139104127590605)) (node (node (lf 14966579355) (lf 1089648) (lf 14966579355) (lf 14966579355)) (lf 136902151184565) (lf 1540282755446358038) (lf 1153058410315055288))) (node (node (node (lf 40134926082057) (lf 3178789) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 136349643374616) (lf 26940786663461) (lf 26940786663461)) (lf 4362592287) (lf 7181475939)) (node (node (lf 29139004497941) (lf 3195211) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 16913170556) (lf 3288719403) (lf 3288719403)) (lf 1026937276495052932) (lf 128108541542568)) (node (node (lf 10404368998033204142098) (lf 3408249) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447603) (lf 15906480325) (lf 7449960551)) (node (node (lf 12953329821) (lf 12885426183) (lf 12953329821) (lf 12953329821)) (lf 11584834534455804051498) (lf 16711885015) (lf 7449862207))) (node (node (node (lf 1417373) (lf 3244331) (lf 1417373) (lf 1417373)) (node (lf 128104984289445) (lf 105565196386356) (lf 128104984289445) (lf 128104984289445)) (lf 96716463925156082222497824) (lf 15772442819)) (node (node (lf 7822230220957683957892) (lf 3391835) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 15301738596) (lf 16040452267) (lf 16040452267)) (lf 127008023109831) (lf 130307900137643)) (node (node (lf 4093878299) (lf 57349) (lf 4093878299) (lf 4093878299)) (lf 4228276263) (lf 14966972619) (lf 1657386792662171696)) (node (node (lf 11476983971) (lf 917511) (lf 11476983971) (lf 11476983971)) (lf 855787295844155546) (lf 12765570287955625001034) (lf 3227907))) (node (node (node (lf 1695903) (lf 3506487) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 125356808634426) (lf 129204227498147) (lf 129204227498147)) (lf 141300197630113) (lf 1062977070778040484)) (node (node (lf 963857191877664902) (lf 3506533) (lf 963857191877664902) (lf 963857191877664902)) (lf 91882494649641645356941328) (lf 12175256455500821782594) (lf 59930565189677)) (node (node (lf 1302559) (lf 12885991488) (lf 1302559) (lf 1302559)) (lf 8120705081) (lf 6107586627) (lf 136356019618006)) (node (node (lf 88255274414894044026257412) (lf 589841) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68723839311917) (lf 1826911) (lf 3293453))))) (node (node (node (node (node (lf 548899) (lf 3260687) (lf 548899) (lf 548899)) (node (lf 99517413531813) (lf 14362484822) (lf 99517413531813) (lf 99517413531813)) (lf 95509714830349899919622172) (lf 6376087583)) (node (node (lf 270353) (lf 3522875) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 138550948364346) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933327044768) (lf 56631493189671)) (node (node (lf 18143619768329) (lf 3457383) (lf 18143619768329) (lf 18143619768329)) (lf 797232803100295312) (lf 120410282221763) (lf 62129722662957)) (node (node (lf 2080595991) (lf 14362001413) (lf 2080595991) (lf 2080595991)) (lf 35737953542169) (lf 118761551593620) (lf 25233924152))) (node (node (node (lf 1351813) (lf 3490073) (lf 1351813) (lf 1351813)) (node (lf 6912598055) (lf 98966247473176) (lf 6912598055) (lf 6912598055)) (lf 139100905971869) (lf 17248755921)) (node (node (lf 10134659219) (lf 3342661) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 15704342600) (lf 11611234469) (lf 11611234469)) (lf 55530236715075) (lf 9076870068535266394310)) (node (node (lf 7969714099905612644488) (lf 3482023) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550824083) (lf 6241787981) (lf 1135037413930401964)) (node (node (lf 1318945) (lf 1187847) (lf 1318945) (lf 1318945)) (lf 136902151184553) (lf 135804653084887) (lf 208915598770268))) (node (node (node (lf 237585) (lf 3211559) (lf 237585) (lf 237585)) (node (lf 10920688686960707141640) (lf 11274879016) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 4228341807) (lf 6913024035)) (node (node (lf 117108257235091) (lf 3178833) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 14362214486) (lf 4228243499) (lf 4228243499)) (lf 56629748359235) (lf 59930565173291)) (node (node (lf 120409073885339) (lf 3539321) (lf 120409073885339) (lf 120409073885339)) (lf 103916265447573) (lf 6376005711) (lf 110620845065368920025317422)) (node (node (lf 2885984291) (lf 1736839) (lf 2885984291) (lf 2885984291)) (lf 105016045559979) (lf 136903762026649) (lf 7382745150))) (node (node (node (lf 385041) (lf 3309873) (lf 385041) (lf 385041)) (node (lf 8560081976655523119240) (lf 125356405981236) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691421881) (lf 1603340847750594628)) (node (node (lf 2080579607) (lf 3342685) (lf 2080579607) (lf 2080579607)) (node (lf 1450033) (lf 136354877866086) (lf 1450033) (lf 1450033)) (lf 44535120453701) (lf 1071986469458690218)) (node (node (lf 4093878293) (lf 1089553) (lf 4093878293) (lf 4093878293)) (lf 1396149973103820822) (lf 8781650092566125297862) (lf 811091)) (node (node (lf 8338730055520019054755) (lf 16912539772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738222026797) (lf 122610245001371) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 3391763) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 15302008932) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139101174472891) (lf 14967070935)) (node (node (lf 1319057) (lf 3277117) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 119859653066816) (lf 1417261) (lf 1417261)) (lf 5033730115) (lf 1612349146650951718)) (node (node (lf 10330428900450345598984) (lf 3391851) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 434227) (lf 129206509461699) (lf 68726792429613)) (node (node (lf 6375596055) (lf 15301640197) (lf 6375596055) (lf 6375596055)) (lf 66524279119897) (lf 118761551593620) (lf 136905775456441))) (node (node (node (lf 188423) (lf 3244315) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 14228324376) (lf 127005338443943) (lf 127005338443943)) (lf 9298023808194401632412) (lf 122060287901856)) (node (node (lf 12013723795) (lf 3375433) (lf 12013723795) (lf 12013723795)) (node (lf 12685025453) (lf 14363033686) (lf 12685025453) (lf 12685025453)) (lf 11953940561512599404548) (lf 9076870068535266164902)) (node (node (lf 7969822190145161560200) (lf 3391859) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538930286629) (lf 7315628109) (lf 62129856929895)) (node (node (lf 10625612834976808796176) (lf 10201653272) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1116998273120764072) (lf 999917878962077846) (lf 141304224653501))) (node (node (node (lf 368669) (lf 3408169) (lf 368669) (lf 368669)) (node (lf 97318121824421) (lf 125355600674856) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405487) (lf 15504023779)) (node (node (lf 99516339658901) (lf 3359063) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 126458467762266) (lf 7449600047) (lf 7449600047)) (lf 56630687883331) (lf 13355938164705535279146)) (node (node (lf 120409073868947) (lf 3391869) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571348) (lf 7449731143) (lf 131407344877742)) (node (node (lf 3422871587) (lf 14630838362) (lf 3422871587) (lf 3422871587)) (lf 103916399583387) (lf 52233044189267) (lf 17249050817))) (node (node (node (lf 1302673) (lf 3473717) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 136351522422836) (lf 1400875) (lf 1400875)) (lf 141300197744825) (lf 128108474425541)) (node (node (lf 5838725143) (lf 3514795) (lf 5838725143) (lf 5838725143)) (node (lf 35737416605737) (lf 138554169589866) (lf 35737416605737) (lf 35737416605737)) (lf 12101424440460528091144) (lf 1941613)) (node (node (lf 10805813403) (lf 11274616837) (lf 10805813403) (lf 10805813403)) (lf 1515577) (lf 12396576851988690042896) (lf 2023651)) (node (node (lf 55528894275619) (lf 11275477032) (lf 55528894275619) (lf 55528894275619)) (lf 33539064504349) (lf 14698496154) (lf 3383707)))) (node (node (node (node (lf 873787397950718084) (lf 3195157) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113757855876) (lf 15704662122) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021037) (lf 14967038111)) (node (node (lf 1543675923) (lf 3408193) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 12885819456) (lf 7315234859) (lf 7315234859)) (lf 13356277955) (lf 131407277777095)) (node (node (lf 101715631349911) (lf 3342701) (lf 101715631349911) (lf 101715631349911)) (lf 483379) (lf 1053955576194228418) (lf 130307900350637)) (node (node (lf 14966595743) (lf 15704342533) (lf 14966595743) (lf 14966595743)) (lf 66524279021593) (lf 47834326425623) (lf 136904835801273))) (node (node (node (lf 1237127) (lf 3211553) (lf 1237127) (lf 1237127)) (node (lf 1035923583082487942) (lf 126454038577176) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 4362592315) (lf 140751985574048)) (node (node (lf 15944596496403) (lf 3490121) (lf 15944596496403) (lf 15944596496403)) (node (lf 15906349229) (lf 15705210986) (lf 15906349229) (lf 15906349229)) (lf 125908377247941) (lf 136904835915945)) (node (node (lf 50031738740763) (lf 3539315) (lf 50031738740763) (lf 50031738740763)) (lf 11363446580124630417428) (lf 15906480331) (lf 62129856897071)) (node (node (lf 12953329823) (lf 12080701492) (lf 12953329823) (lf 12953329823)) (lf 1531963) (lf 14564384981) (lf 140754468831420))) (node (node (node (lf 1286289) (lf 3522857) (lf 1286289) (lf 1286289)) (node (lf 128104984289447) (lf 136350717116456) (lf 128104984289447) (lf 128104984289447)) (lf 1581121) (lf 15772475619)) (node (node (lf 6641530511650192507012) (lf 3490135) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 138553095848026) (lf 16040468655) (lf 16040468655)) (lf 118211393151171) (lf 131407546245291)) (node (node (lf 1286173) (lf 3506557) (lf 1286173) (lf 1286173)) (lf 4228325415) (lf 14966989007) (lf 62129856946225)) (node (node (lf 11476967587) (lf 15436144742) (lf 11476967587) (lf 11476967587)) (lf 102816351084699) (lf 51133398278171) (lf 3187075))) (node (node (node (lf 1433735) (lf 3408183) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 14228602938) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728433) (lf 128108474179749)) (node (node (lf 118208171532435) (lf 3391845) (lf 118208171532435) (lf 118208171532435)) (lf 91880723694654925561987088) (lf 1477224663142137864) (lf 62129722712109)) (node (node (lf 12684894365) (lf 12482723845) (lf 12684894365) (lf 12684894365)) (lf 8120639541) (lf 6107619411) (lf 16712130791)) (node (node (lf 55528894341157) (lf 12483436602) (lf 55528894341157) (lf 55528894341157)) (lf 35738221977645) (lf 1567303803656044572) (lf 3195149)))) (node (node (node (node (lf 303109) (lf 3375385) (lf 303109) (lf 303109)) (node (lf 3154452519) (lf 16644186232) (lf 3154452519) (lf 3154452519)) (lf 139101174472885) (lf 14967054545)) (node (node (lf 1812127763) (lf 3547567) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 14362001480) (lf 4094009381) (lf 4094009381)) (lf 15235342531) (lf 128108608413863)) (node (node (lf 119307280490633) (lf 3375473) (lf 119307280490633) (lf 119307280490633)) (lf 12550840499) (lf 5167996997) (lf 139104127590573)) (node (node (lf 12819095703) (lf 16643981317) (lf 12819095703) (lf 12819095703)) (lf 101716973658265) (lf 1540278906820018198) (lf 1121531562716496056))) (node (node (node (lf 79790579942186610048679940) (lf 3195173) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 138548666662936) (lf 22542605918217) (lf 22542605918217)) (lf 532543) (lf 6778806339)) (node (node (lf 10182728842672787832836) (lf 3244363) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3288719399) (lf 119861129461846) (lf 3288719399) (lf 3288719399)) (lf 8412670172895966150788) (lf 136355080093864)) (node (node (lf 102815008792731) (lf 3424633) (lf 102815008792731) (lf 102815008792731)) (lf 101716973740181) (lf 1062963875027697860) (lf 7449960527)) (node (node (lf 12953329817) (lf 12886007872) (lf 12953329817) (lf 12953329817)) (lf 11584834534455804051482) (lf 14564384921) (lf 901214))) (node (node (node (lf 1679517) (lf 3260715) (lf 1679517) (lf 1679517)) (node (lf 128105521160357) (lf 12080185396) (lf 128105521160357) (lf 128105521160357)) (lf 11806208975238779568176) (lf 15772442787)) (node (node (lf 7822230220957885309060) (lf 3178845) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226791) (lf 136354743648356) (lf 12819226791) (lf 12819226791)) (lf 963883583311200390) (lf 131407411962027)) (node (node (lf 6241361947) (lf 1105925) (lf 6241361947) (lf 6241361947)) (lf 4228276247) (lf 16040714443) (lf 13577312605488510795824)) (node (node (lf 12013854883) (lf 1106032) (lf 12013854883) (lf 12013854883)) (lf 846779546229620890) (lf 12765570287955625000986) (lf 3293443))) (node (node (node (lf 1695919) (lf 3522871) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 126456320278586) (lf 129205167038635) (lf 129205167038635)) (lf 7121298999747529801888) (lf 1044961022799544484)) (node (node (lf 963857191810515078) (lf 3539301) (lf 963857191810515078) (lf 963857191810515078)) (lf 97318524526761) (lf 12175328513094859710530) (lf 68726792478797)) (node (node (lf 2214846491) (lf 589829) (lf 2214846491) (lf 2214846491)) (lf 3825541145) (lf 6107586579) (lf 2039929)) (node (node (lf 99517145063587) (lf 1187912) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311901) (lf 52232909938767) (lf 3326221))))))
set_option maxRecDepth 524288 in
private def p2474025 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25744b94c53892e1612627c2190d613136312812c98970134624896a987f30fc026896b0b8a260a61fc04d189a25aa614c72d17ef10fc3e04bc18c7208643544ba387461e7247dc3a30f350d6e4cf88fb17462f045fb87790eee261c4c9835b189e25cc1b9896f0d72314c4c74bf7809a25ac2e4836f0f392f061b7804d189625aa5d1c8fb133e2fdc5e0877713260d645d14be985b208e25e0cbe913360dcc5e0896e97d30dbc5f44bf7933e25cc5fb878b185230fa629c97f0c7613346198c410d192fde4cf8c3f133e23ec1b78be906f225bc5e0899a97d301344b585c90f3d23ee4cf8be9189e25cc026896b003e00745fb8c5d0eee264c187833710d621bc3f287e9109e23ec62c87a11866263c35c8c5312dd3176026896b189e25cc5fb8c5b8b921e725fbc01f003a0ea41d5897b12de0c3c19b886b0fca213c5fb4c598b8e260a5f4c99f189e25cc3e887cb12f6268c4cd843f17d1315e4a8884e98a7007c00d8c5298ab25044694c5384460922628c95b119d313e026896b0b9231366248982989717243d04c29809a25ac1d1843f0b921e7c3bb8c289893034c2c44c1b85ea09325e0c6b90d6e306c4c7899306c618ec39a8bc1186531065b788f4982f305c4c94c1b8d6e2e844c9404d81d6013260bcc33131d222e4a5888a9773190c5c0c4cd0d11258e328877492bb007c00e830f175923b62a38c16809b23b402644ef863e10241a6404d803600745c0899f07061e144a287eb104e04444a187e9116a039c0268963004225740d7883513361f5c4008bb90f821efc225806d0a9a151c2774bb992c6257460d48ed930e03844cd843f0f821cd44c9877b1771202e47687e380da1f8c4054b8181d62e025e5c3f1077d22be480895b115d2f263b986e69703261c5c08bc90b7a0dbc3bc879c97930dec61f4b81930e16f4620898701c22f244bd8bcb06c61de4010801f003616cc3ce897f09860e9c4b78b810491311e2fe8c45887e1f0a621c49709c1310661f8bc9887e2f2261fc7d112f530f618783369793260c4c3877901c22f2261dc14f07c130e620f87b490af1fb442b4c378e861efa428c94110a130d661887aa9867008400f8b9298632c044364c2f8e6a30b631d8688985718ec3464c299746264a613c63b0e6a1a2a612cc09109d308e3a287c089df13bc4bf4c218e6a1efa60fcc111041307616f808098371ce439d806c9833304444b4c178a921efa60ac889080d304e1ce879c982325444354c0f8c1e16c2606c7790b7a1e72605c8b11813254447b484d962e2132603c945180b23bc4134c038ef22d9a44ac87512b62252600c7e7127d20ae4a4882a97ff24fc4a0889897fb068c2294bfb8f8615443e04bf9863e0f6a416c94b10592fde00f801b049a0bd44cd4bf58e062db25f9c5130bdd2fc621a87c297df1ce43df4bed8c021f0a5f4c01f003a0fec19d886b17d221b25f5c73b0f81214e429845f0fd2226a5f4c7e50fce225c4a987c108be1d5c3d44be792862d1c3454be587d61eaa5f1c7e910a52f86258858497bf1c7c0314bdd8d6e2f6e1d3879a97b317f43df4bd7927a2f564a8894e97a71de42de8bd18fa21e625e7c5b90f3d2f362dc879c97971de44c18bc9976e2d9a5e3c8750fde21341244bc5873a1e6a5e1cb1710d12f0647b868b177f1f944814bbd8bfa16c25ddcb7704912e3e5c788529773260c2db85b1176f17f43e14bb586ca2e365c6887497671cb43544bb1969a0cca439c7ed10e52ebe49e8784884310840314bad8f0e24f44a8886b066d2eae3e6879c97531f2c3ce4ba787421e7a5d2c6430e7a1a225d1c99b17431cd43e04b9f8e06263a5cecb6f12752e6e5a7878697331d8c5cbc93f172b25044914b938c7619aa5c8c8b5171f249c4a14b8d8fde2dd25c5c93910912e261de88818fde22025c3c59b0a9e1efa5c2c3111707007c00e833696ef2ddc4294b8189e62dfe45b885496fb1acc3cc48b78fd622da5bdc7130f652de639687c0915724e445545ff8aee17fc268859a96ef1fa44a1878696eb24ec3c34b4d8f0e2d34435485f9062246442f4b7386220fc41994b718c8a15e43b64b6f92b624025b6c63b0cd12dae384870b00a92da625b858306a6107420d806296cf16e42d84b658cfe19f429e84b896b7158c5ad4b638c7a1bc43664b61845a1adc3564b5f8eee1dd25aec63d0df21b2a486c95b12192d6e171808096b3051c0a7814d16b2005c13d828100c6140c0404b59828e0534283850d00c609dc0404b578a6e0aac0314b558a6e17ba5a9c5370f612d461e685ea969f23dc5a6c95112792d2e07780ed16892d2643d8b47924e241a5a2c225044e2c26584800896870ccc5a0c1e90d012cfe1ed81a30bd52cf60a785ea96771fa447d4b3981d60d9a59bc22306c92cd632b877496671a0433d86b9041d2cc620c8b14965f0c941938016965b1b9c37682b70a6e018a595c2df03cd2ca64018b2780aa2c963ed87f696471cbc3454b218faa002258fc65d0a261baa58ec009163701543ea8b1992921fd258bc95b10e92c5638d871900c52c4e18f840907b52c4622287c0961f1c0c586c3fb0f512c2e28684a0961301b43ec894b10052c1e3ed8b05900601b2581c7a716031f9c4a94aff925a256c49d4afd893612643724afb86fa1e1257cc37706fa297257bc025015205c40a8806f00c5) (q (ReplayFast.packedGroup 6 0xcca67bc95b123d33d63a986e499e7034c0974cf196061e0a677c30f066533b637787b299d702d46724ce9819a0d4a673c20b0d7d0ebe1d780d307693396251858a99c707d45b646df8dbe0f82670c5c11745337e63586e499bb30845094cdb8dde199a66cc2230d152efe111876d0d162efc4974879928221e266bc9411209335622287c899a710e43e14cd191ae23bc43e4ccf825a27aa666c4cd13fd330e17a824a9973314449d4cb585ea1d72631c0eb0b392f0e5e183668fd727ac2e28a028faf1f943f58c630fad319e1d0879a98c7285c31e8b9598c619a2594c789169e19a257fc76d15fe1e1a58dc731160310e43e048a59436227639887be8fdf31144fd47ed87061e123f5cb29142d1fa61ca87868fcf1fb444e47e5847e1f5e3ed8a1e8fab10fc1b247ad8e62326237dc0eb13d5151618b8366867b2c0447c423f8fca285c31e88f70a8a27bc0fa89f314061eb411f8347067a27ec20f8a230df23304333433d942e24bc4a7854513de1f6c50f8ca10f5a08fc19e89eb03ea27cc1f1836f0f0e250c3f488b5127e1f9c44c81ed03e623dc31e8cb7144610544fb8cc318ce18f44d38965010606ac4ff803d0df50cf61f1836f0f0e24fc3f3889912761fbc43a81f513e618f465c839b13f60cf41f1836f03d232d420a876b13ee10dc1b2823d08bd08fe3ed8a1f194215144f787ad06de1e1c4a187e9116a24ec3f78875140607d44f9892f03d2285c31e87d513d6034c1cd835313f627fc186831f172a27dc21b836706ca165c11f8cc109e51f563ed8a1f194215144f787ad06de1e1c4a287eb104e24ec3f7887503ea27cc0f6892f03d2285c31e89a712ca33341a9830d172a15e42bd80eb06d2002458d823f0faa043c3eb8161114933363ed8a1f194215144f787ad06de1e1c4a287eb104e02d40758b1a8df7332400487d50fae1fd402a86fb199712ac3334cc9894e13142794cc78af22c8258dc36f021a00f44ff47ad94061f6c50f8ca10b2215144f781f513e607a466389eb072e1e1c49d89450fde1fac43a88270f5a0d341aa830d016a03ac1b4823f02191eb65018ca10fb6287c2a289ef129e285c1f18b1b1992288c37c87ac999307a40fa89f30b22331c4f583970f0e25143f5882712761fbc43a841f082a27ec4fb89ff007a33241a880b501d60432664c30d198b03ac649c43706cd2c6e1f1854513de07d44f98ca114061f6c50f894f125e23dc50b863d198a107c20a89fb13ee0e4c3c389450fd6209c6618b1b1925331e047808d00de26ac0698351024a0c8c07f4b1b83ea27cc251852b0b1a02d40698b1b13d5330e2bd8cc2998b32e450b4b1b872e07d44f981ed03e6269c4b28083083e27ec4ff803d094e044400481ab1635330e18e876c996b048465a8352994332845014cc18946163265fc6ef0f7132f6111868c997721d44ad881e9973288c65bc6f90f5132d620a89f7062e1db25cac30d0ed91f7e5ca88228a8b24bc0f48a170c7a269c4b28091011a020c2a28a130fbe287c35b826704da08641b783a707420eac4fd89f313d607bc0fb830f14361bc465a8cb7140e03ac3b68369092215ec43a80090fde1f5440f89ff0fae2c642558c9c996f16e45014cb591ee199a3efc7df142e23dc6494cb38f5e0f62658c63d0de2199a649c63d0cce2ca63788a1a8fbf151450b87df14352c660d580bd02151f664a587d88fc32ca403647df8f0225143f58827127e1f9c491893b0fde233c43a86650476243c31e89a712ca27fc25584a7140617142db89eb140e0e0c07587df06d21dac187859f1926139c14c87648fbf03ac4d38965010607143ef859f09ce13a43b2875b021a043c14c82c302c208a402a8b1910891f7e4d389650ed615ec1b3800905961f7c11487e11095324e0e48317063607e441e87d70faa2164004848f0d96324c36848a5902a03022a2ca170c7a286c378872f047623dc0f489650cce1f6c50f8781127624fc3f787e71202248c34586890eb61d740e2848d0a4a139c14c854503f2210c3f088a509591f6e2e18a028a8b08ec4b28091011a1e0449d893f0fde1f9c43a890112461a2c344875b0eba0864246852509ce1514131836f19621f6c45084ac99630afc4d3808310062194454806d05ee134c21e80ef195f0c3c1b34cad8da61b3429184fc995727ec654c73d17ed329e05e8334994b24043f7893b0f01328e39e868a994316dc5034c9f87120c441f28332993b1fd402a4c9b8e62286a64cc4350f81325e64587aa96072c0c49f4b07960e1fda64ac38f0f09324e164827099231f0421a83d896431f5c5904c8f886a0f8c2424c8d899a166a645c95319131f9c49f8784990f1e9c642c7e5129d320e1fd87aa9903199c58188f8923701b43a3880911d6246a45dc5f30bea01523e2c4390f8912fe4a488ba885b126429a84be885710b402e842a98ff02bc07c44218846108263ec53b0a7219ea63dcc7b0e3a1ec263dcbdf0f6131e60de863098eb1ec438e871f18e931de327867e98eb018c21187b498e700f40884c71883e0d3a637cc5710d531b62fe8c6b8e5a1efa634c0d30b8a04a2633c43708c131961c4878498c72d3c3c04c61860a09b262fc22b04d130fe61f89828fcb1f9462ec93d0f0131666008780987f01344b585c5187d312e49388b4987f0d6c61f8c4b06ee25ca61fc35b187e) (ReplayFast.packedGroup 6 0x15b45924b2f80aa1ff647587fc8e47234c55d8a9d08ae08ec5008983138a2cbc5578781127a250c49d8951124e256c4a7892f124a241c4678d971c1a1f043df844b0c1201b4400894910c6383c3818ab31b861ad45308ab5061e0ddc2668b710e462d2c6d74e0f8f521d7414d82f69c1b1e046cb894511de209c49d895b119e21d44a18927124a24f44a8894f11ee115c11d8a01138a1cb439d87350e721cc455a806d156e1ad440188070cae2acc4a589190e06238441c87a90f4e0f8c0b581af1c1228bc0df847f05ce095c3b286b10ada130c2fb8e0b8c0215dc2cd4e0981d60e0c08788050b42167427487670ccd37f61f184790f5236946454b2f91a62cbc55d8dfd05ce11f470186b515661c0c703c75d1c0b31644914e0391a62aec11d8a011306271455a86bb0cc2370c53083771b961e0c51789430b7e249c49287630f7e15a4700c5fd0c5d37f64698b2f157608ec4e38a01130636fc1f1840908f229846d2830f0f0624f44a18951124e253c43589070f521eac19983350e061c2c0b48ab316d61ad43fc8ab51272376442081fa965f271c50189850e5a1cd43988ab5156e195c6e08dbf0606095c35884dd09b602045978da707b60a1c0a480169b83280c4c2840d165a0f2c3ba4dbf88fe189431581bf1a8616c2480c6f30f51234e55c8a011bfa2abc4c28a03074e1f446fd8abd1c021ddc55a87351b7e1e8454e84cd0ede172451780eb11a625043df8609138a1f042258d9700da20044a488631006252c3fb8601156217f44a98923138e010c22b823b130624045598dc314c2247c37786f316d619f455b81570412374c031491f8eba1ea420082f691a7234c4828dae92031cd4381863b185e3704480892712b6255448f4e01874e1f443cd8dbf874e1f446fd8abd1bfa2abc54e86b90d6e2acc55a8ab9099a30bc481890112a2256c4a7891f923e36fa6ffc30f01d60dd41b48cd10b4122ce4a088b309e937f63e883a7181937ee20787b49bf31de42e0879c9b5736ac3ad4b5996b22ac23ecc7d9001137de17b8b2580aa2c944324bc997920f62451c939114537d616082bf06c937ce14283d89b9302d419a48498902372413648058c161ef4036836b06ce201418c8939109208a26f8c76b18c537be4a588a09bdb103c3db4deb8de22ada6f4c72d0f7a37a206ec0a902e203726f4c5a109861aaa6f3c1df03ba0f626f2c28b07b1378e0758a2e9bc325444a787a89bbf08641b44ddd8c4a11fa6edc7b31579372e1bb87831286249c48387351bb2249449e895110d60c3c3e0844d0896372a6ecc2250c8e1a2a6ebca2f07061cd43c1893d12862544493894f124a36f455e840f090237561738ced0eb9374e28585e89ba328bc1c187831286249c4838925127a254447b8ab30c761cd461382191ba60b9c6e8875c9ba72acc13281e90cd237463818dcf8f9e2af26e6c28707b1372e39a875d0ec61c2c476806d1006252c3fb883f16d607ec05e83369b930f8c6e3c1e9066537163bc879e9b87082c2774dc1924a241c3ae868b05ce08641354dbf8e6a36f6381875d0f520b9c1f184809a87065423c8d4296b32d642f44daf9b5e1a226ddc6b90f3536e61f187a89b6f1c0c3d44db58e0636b267bccf7120136ce28784a09b6315dc5584daf8ece167a6d6c75d1b571ea46d4cbd51241369e1f083d902e62cb26d2c36f06ee2984204847e9b471bbc3b24723920221d4345868f0ed216641b447218e4201843914da18cd219b431f84ac9b3f0c5c22283be9b3b017c02e87249b371ed46ccc5eb0bd20adc0b98b5300c52d9e0cf81a316cd32e62668781197216826cbc44d1b2b182c3e14d9380be01842144d918f062e743464d8f86a20d340bc80d89b1b2a041f58a9496cb2d94014867e9b1724bc3b64d89840219f260ec0391839361e2dc85889b0b067c2da4d838c7618f45714d8182e617ba6bfc949100135f624c851698831a2462086669af70094014858c9af30c441994d779a7e166a6bac6f90f4d35ce17a87649ae303ac2cf4d6f87ae1dd2699c75b1a6624826b6c59909e923e64a088f89ad731fc3ba4d698e5a2c42411c9411045359e21f8d65861e320c1b88d5c99f71c0c6178cfb0f4d358e4a98d61928222ca6afc6430e7a33626aec95310f20d9a6adc0cd069d21fe44f887e9ab31b8c1f04d578e6a1cc45098657142d355610582629aa711141b34d5180de015c6a7c0b102a134163898d049a9b1d443584d4b8ef6004c26d80f90b69352639686e69a8f0e9423f4d3392a234ca667c36f0706333a6a2cc9908fd350e07c8c7f015a0f6a6a0cb2f0ee9340e68183369a7f2d1c46a4d079a0e16c2643c703190d34f611686a89a771cc45fb4d398ef62cd269bc31f12c534d635986a89a67253c3d34d318c023112697c927124934b6300889c9a571f2c3cc4d2986461dd2693c5b714053496327820b0d6a19fa691c435174134863788d1a9a3f03ac1bd8c63087e34766688366847f285c378823f1a3718f43344d198d6a19ea68bc3630d1d3456402806c9a2713342cf4d11990a342a687c73d0f7d343622287c29a171bcc3d34d09912e1182683c0e106cd34162898b1f07ae17c2681c1f513dd34062bb8c6298af315c4a74cff8dde19f267ec3f10f552f363bc8bcc99bb1dec66e4b038f061c0c5814cfb96de253267cc95910e6))) (q (ReplayFast.packedGroup 6 0x21d449e895110d623dc187836f08ae1a0c3918259155d1c8e075836706d2086448241a79572234c55d847d153a28044c189c516e229841bb8783127a250c4a88927129e21ac49281a70ffa0b9c3b1875d0ad61bbc3918ded15791c8e1bb830f0f82112c226806d1006252c3fb872316d521260b487aa8ffb069c4698abb16e229841bb87831286249c4838925127a2544435894f061e11f411d89c71402260c50189850902121c1f1840f037e2af40218dbd10921ea455987fd0d6a376455a41a788fa280c4c28731156e069c55e840f09061edc0de8b14834f2dc4530893f060a0c0c1738735156a1ce439d88d315760ddc3c1894511de209c49d895b119e21d44a18927116a249449e895110d6253c47b830f08fa2a7411d8a01130627140d387550e061c2455986b5164a2abc6cb806d100620044a589490fee22843f88b07007e24ba0d3c735156a1cc455b86570e5a271c50189850eca1ea41f18483034e06f40db81bf00c6020451785051a821b9438a8ab2927f1cd455a8731156e195c39688d315760ddc3c1893b12b621d449e895110d611f4240893f155e1dec6e04b7191a62aec23e8a9d0476271c50189850812370c240848315660b9c1818305034e06f40db81bf0102018c5178dd70f0224f44a1893b128a2544493895b11de23dc4a7892510ea233c4138b711a821d746de86ef1bb5350655a85730a8228044e2872d0e761cc43aa8ab71c121414557861509ba159a5f4cd7f00d92dc623e89c714062614204848109060b9c18183050ec61d94589872d0e6a1cc4377819302de2ad455b808100c6195c28286e496b30aac1454b078d062daa49fc30f138e280c4c28481090e0f8c0df8333145e010c0f480eb1bbe098a23ec47d157124be27a84f7091a12ba48fc4030f55201616782cd06c911f64698abb153a115c11d8a011306271423e836f074a0e645178a61061e325449e8943127625144a8892712b623bc47b894f10d6249443a88cf104e201455780eb06ce0da4225844d04321f3c55e8683120a1efc48f8609160e2daa482c44d089603ac11d8a01138a1cd439c8731156a01b455b86571bd2201c35a8919156620e438181af1c1120164698abb153a11f41d28a2f0732298464a8943124e249449e895110d6253c187836f08ae08ec5008983138a1f3c55e82590feb1f04225844d123e1c2c3418b6b0fea1fdc4a4894b1002219403682f70ad61d8a341c0bd08060cd212cc9c7130a1cb439a8731164a2ad455b82590ef6195c35884db1a8111f64698abb08ae08ec5008983138a11f45578781127a250c4a88927129e21ac49286830f9e2af46cb87c10f7e112c304806d100620044a589490fee218c707870316d62acc6e18a61061e0ddc391c40311761eaa341c8d315762a7423e8aaf0f0224ec4ad88cf1286249c492893d12a221ac4a788f70e4628044c189c514062614396873b0e6a1ce43988ab5156e195c3e78abd1b2e01b4401894b0fee238440282e7060a2414377870316d61b9455981571b86018c5308535061e0ddc2018dc70d05241650089830f521d943d3816b0ada17dc02a86010aee0a7c200859b14c2139c6e1866d156520165008739138a1cec4698abb0f02365c036880312961fdc39a893b12b6233c43a893d12a221ac4a78983100a06fc23f8da507c610243d487ab14c22dac18788bb82d20cd2402c23b138e28044e28a03130a28bc02180eb070609ac402821918c61dac1b4447d9b9e1c8c4698abb047628044c189c5130a2c9445d876f0ee21dec55a892f05ce11f423b83db120a1d7437787031566370c33e8a6101ba096c6e58a2f0b7e04ba482c9231282241449f87830f820ddc1ab8a61184e370c559492f8e46234c5928abb04762d641f1840908f229846d2830f0f0624fc49e894112a2254c435892f0f522dc43df4b5991761dec55a877111a61c8c55d89c71406261423f83d9037e010c136826b1ba208045f448bb8e46234c592859115762a7411d89c71402260c4e28b590e061c2c5598dc314c20c3c1bb8783127a250c4a88927129e21ac49789250f821efc225844d16e236fc17387630ad601b44018807129624643fb88e916d6183420188bb0f552dc62fe870315661bbc5008983140626141f1840d08161eac3fe833300c6072c0f4876d0d06173c29a85e915612d6639188d3164a2aec5ac82e71c0d2d664e38dfd1b7d2c964e38a03130a1cb439a8731156a2adc3bd86570d4e1aa426e84db045e08b404080170c2e06dc0a480f703491c8e6e788d31576271c50189850e461dc45928aaf0efa1a1435a8781156624f43818951129e1ea41f183db07b22dc43df85fd0c022d625b8c8d315761c0c54e8781127a25444a787a90f4e05ac1f18d97128a23bc413893b12b6233c43a8943124e249447b8457047628044c189c50e761ce40368803100e252c48c87f7107206bc7048a2f037e11fc173825d0eca13bc2b68a6108020152592c7230ee21dbc4698abb153a115c11d89c71402260c501877b156a1aec39a86611b86298418783770f0624f44a18951124e253c4358925120e37643e087bf089617f448f86ef0de62adc3fe83e3164a0b9c23e8e028ffb1c2c3d58333066a07ec0b488430ffa2daa592c47f07b218ac0df81b7050a350c04085af0ac6156c372491f8f521d6c48f84030802) (q (ReplayFast.packedGroup 6 0x29026e7ca45071a29726e5c38106ee29024bac3e512e9371e18b83649b8709e43744dc1886e0fac22f4dbf850e369a6dec0d5083a0d3a6d2c0eb0b4136461c183811449362e1cb803d049935fe16e82e103cd35f611886b09ad734345424d4b8dda256c1444d438ac215742504d41807600dc2d94d23834203f2651c64319452d866868b6099db1cbc3654c7b833a0542618c6f90ccd2d866228a7293cf249c47589e38c7a199a4e3c9c715d61be456e49df8cbe276e190877493af19743ba49d38cb21a9a4e7c34f06aa0c841084045811a01124e5c37906f628924e3c6f30e062b6a4e1c0eb146526fe00a81e30a2a1bb24ddc499096226a24c4c011064626224dbccfd0f4e1c0c53349b38d821aa24c6c3f10e0626344d7cc310f5126ae01d80390d61165e2cb836893531b944ad872a934b1a044a8c1d712a1265632886e70cfa078c4a8498d83ea2dca4c4c0cd12fb0d441a782b3042125e6289850b097616124bac311070a07d41994969886e0de422f495f8a2612824adc6e505561bb24a8c2a7041d252e18b843706f2088c1b2889508bd252657e8651096e1454372494183e62db249fc30f127d24e63e78c7a802f267400b49379312250249ac985127124ce4be89369263269449a492d934224ca493c999126124664c0892c91e725d449348f192da2462477c99511e523ae4c888f091c325c447748dd92f223aa46dc98d11c1224e3bb8b60810325a446e403592ce236a011c023006900ae4b0802a80330064449404580460112021c023008501060428040807f021401f4041805a010201fc02d007d003e0078080801b0034040400b8016020200bc9df002d25064e580169273271c00b4937937e005a49ac9e7002d24ce4f180169263276c00b492d9386005a493c9b7002d24664d7801691e7275c00b48f193a6005a477c9b3002d23ae4dd801691c3273c00b48dd9356005a46dc9a9002d01de03b801680eb01d400b403b8076005a01cc039002d00d601a8016805700ac00b489392be005a03cc079002d00de01b801680ab224c02a406d91d601b2460c8eb11811fee48c87fa8fbb24643ee464d92721932004c9390011210649c8840903b24e440e48199272206246bc94b11c122f64a588bc90b7252c42d483f929620fa40bc94b102d21664a48858908b252442248139282204a404c941101123364a88d8a814b254405248c592a22372441c951110520464ad8810900f256c403489f92b6236a0e9c89f03a5221e44f88869053227c414416d91de05b241dc8ef11ad14c649385308edb24dc3b64833926a1db2409c9310ed92046496876c901f24cc3b6464d91e21932406c8f30c99160646685808a63231429841d39076074a0b6c83302d9029640780a4901320440524807901a02923ffc813014901b6404806c8ff7201c03640558ffe01523fcc7f900a91f763fd805480131f740044b6980522da2620c63b18812d2e0178b4a968b00c45a24c7f801e352a63cc63b1b212c661c38b1897731cbc5dc4bdb8d722f6a621c7cf18f125761bb895c81e300bc07842fb81120bea17cc08905f10bf604482fc835f021c0d741ad810e06b205fc01d017d030600e80c085ef022417b41fd803e07f20fcc01f03f107ee00f81fa845300c411444d38066134a26ac03309a912b601084ac895f0084257456f811615ba5b0c65b16c1010600d8040807f006c01f4571811615c25b3c77916cd2f761ce84ee96e30e646e14b6b8076310a5adc03718fd137e01d84de89c700ec27144e580761392270c03b09c112f601484bc808b00d40224575812615d206bc02501ad036e01280da81b3009406c430781220c1a185c0910615070604781c0808700d40214b2580762d6a07cc03701f103f601b80fc81f700dc07d4237807208da119c039046503fe01b80fe897300a425c40df804a037a184c0910611085e0138216846b00e411a4239807208e225dc0290975130601484c0842b009c10a4211804e0842109c0270425083e013820e81bb009406e4b078a6a35f2216c0290859253e35c879e927f1da418c81f90cd1249632887150cf9244e030843291ef2adc469c7310f81069e55c88f7034e271c501844f08a2020421a88d30ef62abc3e187c10bfa18043988ab1121e2ada483c1b9091123de55c81a7086a1f043968731156e234c32b81a7138e280c2278451010210d43e185fd120e156c26e86ed155e0f5430088f6920f17f432b8907155e1804558890f8a2217a2483c9c70b5a16d42df8d6a920b144432b87490dc923de2f68ab091a72ad40d38d231571233e1ba8b38916b06dc24248a1924e244a391c7230f0921d622587c090db1b5c33e486b8666209e4a0886c90071dec3ba48018c022ac23fec2090cf91fde4a8890e8f6f1ddc5ee47239bc224f223ec19d07b509662bb8aae834f2ae44698abb153a069c1d28a2f0732298464a893b12b621d44a18927124a24f44a8886b06de11f422b823b1402260c4e28a03130a09643db8abd081e1fdc55b8723037a375424247f79402271444e87c1032233b4187875d0eb637d42b5806d1002252443182f705360a6419947f584fe0f623dbcc951286249c492893d12a221ac4a7830f0fe9096623e82591bf62af2391cb150f6d09664698abb153a069c1d28a2f0732298464a894511de209c49d895b119e) (ReplayFast.packedGroup 6 0x220c1f68c9f066a0efc1de8bfb0f8207ac0c5809902b60b2403687fb160a1f64430883104e638d409e4ec78622115c3e789e514422bd45798f2d155a0e3449e89431276251460888831a5e312c58b8c0507da343479b8f39088a0d9c6e38b1104362fec0c782cd0e6201b40788861013e3b1a79cca3f037e17f4579860115ae11143e0873115de2af42e285e90c5e144428585749e6f0e341f689a31442279401e8ca71ada2b2c79a852d0f822e8439d8ae90ef62af4773c03d0bfa16dc2d685b10986038427a810f0ada06147734f3591da153427a4d6d994e00f41f6860b0c1214b43e0873b0ff62c1441c8ef5035e15b46b6810e8a5b1ef4701856d0eb614b472e4f33871a0e1454c4f319c520f94783c899112e209c44183ed1af20efc78383bc9e5f0f947134e2995320f947144f2d9bfa2bd2795c6890ece166a120c24109ed3ca61f98f278e161ea2792c83f007a362c07184f303fa129c3ec4f238e021ea2790ce2114d13c7e1118dc69e3b191c10e868a9e37161478cc4991e2f14d425d4f159bde2c9c0f98da09e273b642c64f1195fa12e2781c4c51e053c3e05a858c9dcf3bd45824cc199823b9a786c5bb0b113c2e160824a9db73b6c0d64c6f8622174c6c383bf016a31ba784c82706693a76597886107e20c4474e4f0797f61f040f5818b05923b2658287311d913c1617b87649df312e43404e9d96e63a7477c4f038af2166a780ca931a1e2a5277fcbd51d093bf6178870b0eb93bee00e801f067139e6137872d0e7609cc4308b2f142a39e45084ef9878607ac1394ef78b82371277ac38b194e0fb45934e1588720f9470a4ef38e5a1cc4354865715293bc66c38eef9db217aa76ecedd0bd13bb642c82729cfb1bbc73e4eeb95da18f456f46f58ada1bd43ad4ee98cbe1dd2773c38d1cb63964772c3e3197d3b8e2ef85210bc93b8627f85e49dbf00f42794edd833a17ba76dc7fb10713b660b880a901ad3b5e58a84bb1dab05c42c64ed39106225a722c4f51c8a13da768cd7b0b0a16242f585e9016a05c40548151093214d419a807d00de0f8c28b8b150f710fbe18883ee9d9f1c4c3dc43ef87de22ea766c52f164d3b2e5828ec990b609ca763c27307893b160f583369d871c4c3404ca786220fbc6534ec184de1b9a727c38d1c9d3afe1f987a9052e0ef275ec1871b3d3aee22484471609354e18b8d529d73032c0bd431d877a0f0418e813c976b088c5da4eb793e6002c007800d11e526564ca87749d6b2ad4759c7351571061e0c3809f02793ac60c68183021d3a760c48e9c9d5f20b409e4b8986220fc467e87a90a5e2e24756815f02d20efc637c335104e221260fc31107e233f43d4852f18de3ab40b281690d06307c0884ead8bee1f744724c6f83e20fb414e8c6f0499239e29785f711ce393c02a4eab801a2382754c00d12592f0e1ad8bc317052e261888b889d4f0cf43d44ea5812e15ec2ce42af855e055c2184ea3816a361a750c01d00360134086487190e230140864e9f896a161274ec31107da0cd43ee8099106204f22c0c003000e1602727cb4d1c9d2e261f68297171221a2364c6c904e53a6e5a3880e970f18245c34e998a9e166a74bc609186d3a5613983c298f71ec43da8c7b1b313a4e3bb86b09d2329b439a8a689d1f29ac3988a6c9d1b234c5354e8b8c8218fc3ec4e898ca219f2743caf317422ba2742c87706ce1f0c5dec0e117793a0e40888f50cd13a060428089049939fe16182cd048925864b089a718ea27424b3c967010631d450644938926233240ecc01110903c61b38805103a03c273ec4a30d0139ee1f187b49cf3195c3734e778e6a2a4a42fc13d10be09ca73aca95113a2a5a739ce4b0e6a2a5a738cadd0e622b6a737ca950e622a5a736c63d158937e61d48df89cd7197c13e86e69cd3003c00580389ccf00f41254e658d9a148c3694e2b8cfe19ec0ea8e2a9cc720b442d82730786398604c813c9cbf194438b86809cbb00f427b48a58e26229450b4e5b83ea2d346bc4e5983ea19b263dc42308422d4c29e85ef18f6163272bce2115d1366e579873515d136663da8d990f6136063da87b1056e35ec6cd8d810e261c74031817302f217bc2c68e558aba2c1a6c0c7b50f620adc6bd8d9b1b0205e40318b530bde31ee0548c7a9b030adc6bd858d0a7a12ec03184991b01394e3228e518c8e2c22727c38d07db0c441f64e4d98962092725ca910d662a4a724c5fd01c2300a723c57f0011391624684d49c87334c5224e4188921f0a71fc5b90ef21e6271eca1113aa1f82675c1f5181230443358ceb066d38ee05a858a9c731cc45884e378e7a2c4271ac6491c6715f44664e31844208745844e2f8b761612716c67f0cf638ae15a820e9c53295c70a8af09c4f0bd422f4e258b0a1eec25b842087db0fb40f883329c472b3c710c7351621387e55b889d157138762228dc69c3708cc70cc01503aa2d9270bcaf318422ba270ac2f5070a117a709c3a90f4138462b184de9c1f193c35987770d4d383625a84a09c13372c3c24e078c9e19ea701c449088e1f826fec38d0f0937d631e88cc9bdb04e458e4ddf8b8e377a6f0c09f0bc9282e505800f0016003446d494b85ea252a6efc3a90f3937466e8813a9bb71ec43da84231629207640e8d149baf2d4c2508dd58a7a1ec26e8c82d1609373e6e783930712)))) (q (q (ReplayFast.packedGroup 6 0x2534413888116e60fb41de896d0f8207ac7644c438c0e181467e8f290be617d45938c429c071b1447383f10622380c4a98827066a3ccc55d4e038d8a239c6b1ca1d133e2e2248ac7030eb5239e1f88311071a1e0c49e894317aa30444418d2f19fa1ea47948efb066625b41f786ef0e121bcc0f588e7077a1f0439a8e7891cf0fbc18883f11df61ef44cc8c9d1d3a21642e98e948d8b0fc41888af113ba266c50c838d1cb637f4727893d17aa30444418cfd0f520fbc2978b2f122a1c4447383bd0d8a1f02473c93d17aa33f41f887a90a5e30441c683ef1c0618144734ca7888e112450e89e11d76129668a8a1d13c2267c1f885c5155628f405c8ef500121c242b684a50f52358c72e4b7f8be617d470149a1929a227c2ee4991910e25624b8c783171e092a434cb7f09e10096012886914b229544d089710b8629224b8c5fd0f960edc4c887cb12e227bc6ed8ca6934329544d08e429caf1f2c2c786370c62155c683c5390ae926863e5897113de376c44e8a5290d300941888d0d10d2341c4f28a2115e62a6c21c83e5070a2682683c5fd076e1f2c72b8d070b8616f479d8e63155d3cee3d887b51b260adc214817302ee17b43198f398aa615d2797c4391e5d3cde19a8f33816a1622796cab51e0f10e45d04ecb97422b3a731c3110c1618243008a8f139a282421c83e5070a3cbc44c8897104e220c6bc833507da0efc4b687c103d6056c58287311cc5395e4ce8d078f9617f41db89918c621ec43da817712730adc21448698fa224e45798d0713222b840fa886915961de43e883110f3a0dbc2228e57066e30447424e57816a361c55e4e4d892e12ea434c6090c161f44683899115c2268c51089e5062211141b98e4d10d22c5c1b3896d1e0d39360fa8311066e02d42c48abc9a0f170c55e4cc19c9a39724c8cb7d1cad24e649c8cc11322170c2e487d10bfa3d046838e29871628ba683cd071c5221bc59d8bdf156538a639887c1156607d45ef8d7911ea0ee44868b629a0f2adc4c28dda99831f442fe8f411c5126461b983110fa21dfc765844513223cc42fe8b110e6233044348b1706ce038479d8ddb158a300c55b4cc18fa23cc46838f3b1bb5202e405860c93233cc4188844517861114304860b062225b45888731132207d43da83e31af221bc4348be3162e3a0466083671e0f2c142ca80ed1dcf3a2c40849919322376c56d4b7d8eee2df2765c7d11e6238a671c8f3e927324e44cec5c3157124e63e8899d1436376c575844506e624e456e81f50c7a38a43bb8ae51d8f1cf43e04e298fa2111418883b71d8e21a460888111c523a145634ec79cf635e2712c49d0ab6137a690c6310c6e155c2ba4d0795b607d41b98337016a162455b4bdf83ea34824b3c7bf113a1cd4571481d8b861e72012c311004a29644f689b114ae29544b38a451b9e10e41f287c312da1f045fd872d0e621cd45298a510cae2f7c52787130dce09bc1de881d0f052f7e1f283110f0624f46088883193e0ef41df81ef03ee062c7654967804a25c44f78a590f9e34342fe8bdf1496259c5244ca79c72294a5efc97113de29641db8601149a31ec524452d8c2e18547344025804a3ccc7738f33062214b24d0cf071e5d009665384571a0e009457a8f2d155a343449e8943128a17f46088d2f1896301479b8a3f1e7206fc56585bf0c6100961db8d0d0bfa00944d08a1f17be2b244b38aba98872c1475d8bea901f2cec40749678b6e259c62186310c5a16242c281bf01ae14e400984ba97bf287c4d0860115aa31ec55d40279a5e1d6a012c0251c72009c5ef4cc1805a00c44e881f504912f7e1c68ec71cf6396a013c5fd1e8238e40134999811602243b140278bfa26640138ab693333d040138ac51332259a4b6c44717d5259e2db8e251886258638e8bde804b25840128e3912cd00961c68783127a30240128991198226124b3c5fd0c023d041db896712da2ada4c0ce8103ea28324b6c5fd1e82376a4b3cc7b1bb62b424b0c5fd1e820e341888783127a30445c18945180a250c6258d2f08ae19844b38f3f0e62258463a87b113021bbc3ad8d6d0ad225b40df86329e83023c04986329e7f009c4cc8c7496f705d431b402991f219a2013cb7b0ca21c4c01380290d013cf674588cc9e770094014858f13093cc604780930c6d341e5788af3071a1e0c49e8c111a1a341c5638f3b15ba3cc41c6831103ea0cdc05a858915713cee6838ac712723cc62db8ab89273286c4ce85fd188624e2773caf315363cb421c8bff1e5d01063f880409a0f267450d83b70c02341a768c56f00aa232a5bdcb7b084624e2763cadb1322283c6ed4e29933a286c2bb8d07957231ec5694ca786223b1c3e98f330a5b343479d852d194e278450e8a9908723cc2653c5fd06221e0c49e893b128e304458b87e7088a3cbc3e08a2b0e6a2a4c6538a8d0b7e1dec6834ca7862217f41db8601151e2a2c2e28ed08a5b3cec79983110a5a278450e8a99155610e41f282f5007a38a444c889710a2209c441824d04960fb41df83bd17f61f040f582cd03163b22296c3110f0624f44a18945128e30446978c4b180a1f9c1f68b83194e14b45fd87c11e5e1cd439d89f9137a2a245498d6d151a1dec7738a8a8a5b10e44fc89bd151200f479a852c9e773ccc1888af113ba266c50c8a9708720f943c1893d1822) (q (ReplayFast.packedGroup 6 0x13242cd4ff187c61ee27f7c6b70f3d3fb63e18bfb10153fae21f8ba09fd3170c2c54fe7844613346ff4fe5802e30844774fe38e622d8a7f0c2330d613f7e39f8be89fbb103c7d84fdb889a0d9c0c787c29fb31c3472c8fd78a561e9a7eac0990275161e2e285869fa710047934fd1889a039c1b34fcf8ca21a027e6c48f09f93f2e43f83689f9311b43184fc781de16727e2c7dd111e10127e1c4e10b693f06347864516953efe408893a9f7b0f8c3914be784460e045f387829f77107c1a94fb988120f627dbc72f0c862efa7dac2d7060d3ece39c86090f8d3ec63e787b49f5f118c0b1845e9f5b1f3c3d94fab87960a227d4c2ed100a1d727d3c60917dd3e9618182e49f470fc43914fa1990a1ea27cfc44b100a1f027cec2850dcd3e6e2fe8b609a9335243e04f99837e12227cbc1f516513e560d1819d07b93e4e2fe8d0c9f2316f47c7c7d118253e3631f864116413e2e134826d05a60c227c4c5c11f0f0eac3ce4f85844609127c1c7351b59239e473810c9f0318cc3c8862e935f26bc19a487190e20cda7bfc12b036a03fa6bdc2f512d126166bd89849efb137c3584f7b86ba005a7bcc68d01d238c27bbc703002d3dd6408894c9ee715742f74f71883e103c1944f6f8b6e162268dc1f71a353db638b871500c53dae111864506d203b40044f6981a60d3a394c05f00ba1ca27b3c59f1a7e1a327b2c4cf09a22c227b1c425084e018a7b0cd810f6a3d7e3d88417083214f40314f5d828e17ba7adc9530f513d663b883db07c20aa42194f5787b60aa41f04f5587d6252a7a9c75b172e1e0a162c2c5039a09c27a8c20b0cf93d3e17a87629e9b0fec1c281f51e85357621f830f1aba2c327a5c63d0e62199c7a4ccb51e8f3024490480f8c7a203c5ef4f158ade3c544644f4587fe06ac2324ed18f521e9c1ff83fd0a4e3b427a1c8f9104e3cfe3348769066525e62c48ed912f217ba72bc7b10f6a0adc72b80630a7618b431b8473032f065c0e04e5782ee05e472b4f3b901e199a721c20b0e2e1c541a6835102f2018a67dc6410626204a67bc40118671c3c3d448a98c820c4c466435d8e0618ec39a87c119ee0d743448c4119f6240c66b80210a5630245ea892316da1ea44cc875d02d60a7c597845910ce224417b8ce3088a10121aec7350f821efc31d8703186615347218923124223e466b8bd50cce309c3d3848d1e7622a4269859306b93cee2958def09590d761ae88129df700cc79f4e438e6a1efc2a68c3300661f0467b81910c761c0c4cc875b17d2231c7218667167625543d385270add390e2a685250add30ce39a87bf099a1cd479d85fd099a1cd43818f430eb61d7477d85691866261c59d894312aa1f043c087a908b2267c4bd85bd1c853d0e01987350c761c0c491892111f22f545b6866718661e9c3d487c1053e12ac0b58cf71e7f2c9c73c4f3b8c761c0c4cc8a05124623e433384a314023cbe2db85849df700cc39a863b0e061d6c3ae856d09ce199c59d89550f821e9c3d48cf71cf205ac14d8b2699ef1cd438182cb0582309c67b875c9deb2c5c408836706ca191407180e716893b261cd84ee9d3b066407c4e958cb2196c4934e798a9a398e0c88b049cb70d9c1658368898b15e4262859e9c5302e418a83349adb0fec1c3882711f20cec19980bd01721da418986690cd61c3438784a716392c8e3218b229ac719d433b853e9a971dcc6a54cff801a003c01b4cfd8c0a30da637c5b30ac22daa62ec4f31381310e045808509ee27f25e1c6050f7d22063008ac0894b029c06b4025804a0d6c52a8445110212924cacc1f077922064d8896f13da29242e285c3144a295c64a893d17861f0a252c9b113da0fc418884a514ae1f0c4b687c117f61cb4398873514a629443bb899512a625344138881077a0efc0c587fb00da206c4308c1f16e60ce41b7809902b602fc3ce83870fa2291260fc1c7052609ca4cac7770cae0fc43d486ef0e06293c3598994894b26c44b789ed0f862f0c62e43ed839607ea1adc025062212943bf8d0d1ac611141f685c90b8616f460f896b07160d6a60fce291402271460f8bc319fd0fb61b983ec97870fc41888bd5110633f43d48f2918860efc384815f1d590fb65e18c6f07d92f0e3bf8311178533fe44b8f2e98df26341f88a0d174228445be86b30fa227e47978899112e193c4138bd516e61ea45c4c1e919fd0fb61f8831117f62e244a9894d104e21e44408b7307da0ef41df896d0f8207ac0c5873104e62184036802f06cd2e261f88cfd1712180462189c518de272260fca01145e27145578a9d0c0200f460f895312aa208c4138d611a5e35b2721c7d10c5914c62b685309c071f446ef4d639a1a11144ce837315720fc41888d6312a6209c79b4d63957228644cd83f119fa2e243008c6f158d0d6e00e801b06b62e0c438896a994f043c473c82911b11b163818764894b009468686c511ce380c6538e5b0949329e4738e42894b239c6538a1d13c20fc41888d6312a62534413888116e60cd41df896d17f62aec0f5818b094a2c126b1c8e71ac6329e7218ca71cb70e2c51e8e4f8b8a2aea721c601159216dc55d4ca787e20c447218953104e2dcc19a81eb157616dc65386091591390e50e899f157617145558a3d007a307a701c373088a1b144738a1d13c2267c1f883111c0618143038c4312a6) (ReplayFast.packedGroup 6 0xb3c0c689a701063fcc58289a712ca03b41af8ee68df7421c509805b0df6193c32c84bb21211bee8438a130b2e164403986fb210a280c3df872d199e314e62984de999f4214070808f011a01c402d86ab0b0a12ec0758c45002a27ac4fd8233074a04b237dd0871426165c0708ccf1fe2288c84287c30f7e10d439686fb0dde1c8c1f18a031d3e42142c8807309be1aac2c480eb1a1a27ac4fb80c71bce020237dd0850b2201cc50d889d142e3c4433d867d096a137c35581d50102162406386fa9e23016c788867aa117128c33d4ff19fe21c4c50b8a1b210a22727f8c59701c2333c3c2893d182201c403780730cfa07a48458eb71406162405a8ff10675422e33e867b040a280c25a8081019a1622667c08f011a333a2cbd08d210e284c2c89085211e16742d084c3212624ec3df8b170f86422c84a82190b2d42563968de90d5f1dbc35750938b22422c3c2508da11a42462c28a02a11f20ec4a28780a11b42148438a130f022514602908d140612d43398a1b0d6a193c4ff87bf113a1cb450b86e70b1227bc05a908f13d60e5c01e810ca11f01c4037807301a6031c75b802501020a1c4fb508d80b6283c84287810f7e24f449d872d181231442ce87671406286c3988a170b0a128c25d8cdb15f9422e047808d00de0dbc1c189eb211304b409780a701fd421e8428781127627fc2668f2b0e6a286a842c08f0bfa024c317508380b2016c3dc85eb15ee105476c50818cd61da419b507f8d6a1caa83ec423162941ee20a831f07b141e637886ca8b2f1dac2cb4f1795fa3c5a83bc01301b13b4e21b831712d23b4c1de5075850e1baa836c351069a05e48365073863e0d34838c4110826018a837c3210caa0d441a6867d0cfe05e429e906d856e018a595c65f0daa0ad45958da697d70b045f5506b8d6e2e9a834c7a70f561c241fa8c9c9ef32dbc6288f2b0b3616843a187670af215ec7bc4f2b96de3144795506785c6115403e8750a0cb195434050638b721612723c57d1c8d37462f285dd0312057c6e85061962a109c3da505f8b1a19e41a9505d845e1aa282dc70d19953e463bc8f90a0b31f045fd901705862c1282bc3230cae1dc419089ab063e352c29b8499093a1ac41198d250e55245e010801f0cd91c4602a89170e2141563c18b4f1961313e2228b1106ca1cb46274f739ee617aa829c9eb001a003c00588f09f7f0c3c1b883649f5705e406b4f6d9e3e0d941b3822301d628da78fcac31e3e29e27b0c2f30fc126164c28f609ebf26147af4f63930a3d8a296c9850a5933fe4c28cfe92c326144b04e69930a3db2721c9851c85395e4c28e569b3326146cc4ddb930a376a6fac9851cd131ee4c28c7a9b7f26146df4077930a01da03ac98500e900de4c2803680f3261403c4039930a00e26a0c9851a8100ee4c2803a935726144d54da7930a369a6c7c9851b1d31d64c28c74884326142104b57930a2d5a599c9851665018e4c28062965b26145964b15930a2c52598c985166135368298fbf20a635346fa87b49daf32945dc4d4da0a63b5c6a685c5209e16340bc8faa804f009c4a14df59dae23ac00b86211be9414e76b8d4d0b0a413e29e84ba9daf26146a680790102258438e85751dae162482781750c5d3b5e76b8fbf8b8624b276bced71f7e413e4c280791a9a1c4c38e8517010225843b880751a8216240b885ef0c393efe4c289191a9a005c38989270ee21dcc01c803b0f02250c5a38fbf0b1a19cc35688ef17723dbc49b4fbf930a353476b808112c205e431087b49daf26146a680170e26249c04089610ee21dcc01c8037007616d449b89190f02250c5a38bb911de1ab43398fbe9beb261401b8771007616d449b8d4d00f202043308df50aee236c2f585e90a6e3b5c28b504d897616326fac9850cc235340408781127a37d458a871909763efe2c68985006e1dc401d85b5126e1dcc0b885eb11b640fc8234df5861a37d44934fab8686035a7b8cfbf0f0135363d887cb130a01dc3dc8fab209a3dc449980170ee21dcc01c803b00f224b4827858d0f02250c5a38f6f126e4144375892712322ee46a688eea0a314d428a4fab85523eaa827c343209e23cc608893d18c941364c287b91ee224cc00b87710ee601d482685fd207e10fc3e3504f87c60c3405a834311e60e2419a504d8bd62d440b98150a0970a9c144503f930a40fa824c7cf1871411e30087bea08b05d424250439a1e23ba820c377061e2ec26aac3991aa9398e2a38e62a07f1cb439a89ab11dd40f61a783530742084281dc77b0d6140d64c29034a07307341145037844239fc345418581d216740c2810aa06b1f3c6ed4b1d83e607b458e503383de0c4c19b503181d6042a7cec6570e963e72817c60119a540b6387902b87fa1ea2814c5770c023232813c7350ec5409630387c2a047100c05e833aa03b15dc80e5021894e18fc335501f8fe200fa80ec6010b39406e2f490198aca1b9280bc183030a1f0a80ac2f507f636b2809c45f0f5240465ea8896a01f1cd4347500d836e18ba15fc2cb057d073e0e781c506650afe15f845e9d8719447614fbd9f7a0d4a805c41506a540261fb8333200f0a6422f500587c60f6a801c5bb0b15400642081fa9fff15343444ffd971608a27fdc2e308a53fe641388790fce0ccc1b2823d1fef0fec22f4ff58f0a2ffc2304ff38c12))) (q (q (ReplayFast.packedGroup 6 0xda2467c30f119d1fb66ef8c1301ad1f9600980d68b2f0a6c17c418588861f0a049c63b0d15023e37c863d196e19a4046c3e303d20d32041c7071939016e24e84e080af27fc3f28a1f00ae02340c28a2300b627dc1f58a030106259421c808f0b2e281a047ca0300b627dc02b8093011e16dc31785fd19a51fa60b284608fcb016c4fb80570872023c0498a030b8632822cbc5970b8a3fd4391878513d606ac49e894717aa1f9c5f28bed08be14bc14e8eac8db303ac3f5408d9406023c046836f072a0e244f589f301231714679408187f601ce187833480b7015c5fb805b1936285a02dc05708ae286c39680911406061436c87350fa6284c2e187770b1216143ba80ab00de1f9202bc09113f61f4450f8a1b14061b64049808f00ae281c2db862f13de17f43df889d19ba1cb450b8d0d13ee016c3ba40718bea17cc593405b9406061436c807300b626fc1938585010201be25a89ba80af02444fd8a1b0fa2287c3c0893b18a22c5c50189a70106165c2e289eb00ae1824305806f0f821cec58289a712ca03ac1c184c506ce0c6418d87d880df280c037807100e602444fd80570c02282c30586090fa2287c2cb85c513d6188450d818514461e0449d8c51128634bc49e8c1117aa269c04184350f7a11144fb85e90bd603ac1c18bef098a2c1446b87e9142e344437986f50f5205ac2fb47e9829e269c038806f12ca01cc28987e90102070c14387d907b20f8c2048e291d6d1fae2668dae80b31d4c3734057940602444fd87d1143e165c2e289eb0c421e0449d8c5100e201bc03980571a02282a02bca1b030a288c44e8a170f8624f45ea85eb0bd2144c3f480570dde36e43f64057913a285c3df872d0db201c4037805900ae1b9c3f582890fdf00440a847eb829e1faa3f6c4350dba0f6422289f68123286c049808f0c6617f43f781851446024c04786331aa2280c79885b7140e170c50f85fd0b8a27ac3f687c3086a2514602893d17aa1734048808312ca323c243848506de0f8c3d487090e163ab40b48165206135465018f310b6e024c047863300de01cc30e4cb3831a1672647c091011e24f45ea87ab191e1f0a650cbb70c5d0bb61768f6098371acc3cd4bef8e7621d25c3c3fd0e161c8a57bc70b0f520a6c3ae4a0f8aa23a62471cc51170d22fe1028352914b00f41c88c1a8fd71b643df889d0e5a285c37385131e811fa60588d510fcb0c9404047db87d61ea22fcc0d906a50f061fe845e847f151c2a8875a830b024c04781851fe217f43178ca1011e024c0c287cb143e3fc42fe862f14361f3c038806f00b201cc02d860114160f045078781127a302411f8a030b8a17ac2f4851309761fa42c686dd1db22bdc229907a8a6310fc59c45018a2617a20c2cf310fb6287c0c283830fd506167988501030a3282280c7b10126023c31985fd11490616049808f0c661ed42fe818513e6107c65941858fb6287c5078093011e18cc039806f0b2218743da83e30b9a1ec437785fd1e622dd450185c513d627fc3c3893d128625146048c11180a3cfc7148c511e061bbc3d189a7010625943f281ef03ee1b0c3ec8009143622fc5f785010a620cd43b587bf030a1cec582453191c6280c0418965016a02f42c687f90bf2128c29847db8fb63cc2659c41513f6334c4fb47e980b6420c82643c1811e024c7f885fd0c5e1f3c4fd8a1b0db2280c2e285eb13d604c43f4893d110632cc3898ecf07c62fdc39687bd0dce09bc1e783c113ed32ce2f485eb00e2016402b807300b6285c58385170e62163400980150f82035c8418af7051610d418f8cb293df024c047862f0c1e27ba7f8c7cf0fdd3d061438080999b1bc45ca46d98db2280a24fc49f09c132ae14e845e969f1bbc3ab87b907c6117a36cccab00b6340c36c49ef8b2e281a3ebc781169e19aa36cc06f00e201cc36c8a0b1956283c7f88a1f0b0a1f5c32b8a130f0224ec62885b719991b664f78a231956163450785850fae197c32e8081015217ac2f786d91aaf18843d84cab9436193c5098651142e27bc5118d570f9e32aa6abcd571e8135560a783de93df3fcc047809313de18ba693c6f90cd127be7f88a1f210a193c32a8d27140e27bc8434b9d973a1e124f7c091011a01c411c838106fa0ddc4f789fb1aaa27ca843c78512862d1c3278a130ca2285c4ff8bb914354216501807300e201bc842865f210e3fc450f865714261e0449d8c510cba02047f9858d0152029c2f58a0b211a33366668a06a11f17cc3d3508d8cba195c3b78fc2999b15dc66686010b35421e02d8d02909330445ea840310920cea842ca0f1fe2287c31c8a170fca1be45ca4ff39aae286a640c70319013fc63ed8a1b0126023c3178d578bfa355c3df4f118bfa2272773c14f0bdd3b165ea8d0a9a07126c25d4ccf8936413a3e3c8cd0df721dc59c40af815e1dd2189c3131d89165e8438a130df6333c50d86b513de165c07089ff134e023c046808312ca03ac07780ed070227ac3c4812d024e24f449d80b518222c5c6288d03210a3c0c5f787c71611340e1c08d028f8f112c39d87c69a0701c403780730632086c3ea89fb07363b1475b4ccf8b2e0384047808d00e201bc0398a0f210a1e0449e8c110f86333c3b5835901d631144f589fb025a049c1cd83a5016a340c75b4ccf941e1e0449d908513fe165c62887c30f7e) (ReplayFast.packedGroup 6 0x442e0318ff72215341e3178d070b09452e3ba8321064600ea8a4c77306a144ae327822d2255451e32786a70d621ad4119514584022d928a1c5bb189145061038354a27f034c801513d8d621aac32786c09bdb193c35a86a8826b04d46f64e278726389a7a4cbdf0de23d2289dc3f119ba44e64c883bea26f0fc448051358c421612899c30304c544c626d803aa25f0fec230512d9e4a1ab2895c6b50d5944a626d86b0a24f18dc30a8574a24b15d431b5007a00e0bbc12651238e961d2467f512190821fe288fc1a90fc1447626d84dd001600ea88dc00f0016003449b50dfa1be401434985b4a233018c25b8584a22f017c0ba85750c5d445632d8659006d301e1cb803d0f12301c0864bbb872e00f45dd42ad855a0c1a889c5c50b1144461028350a21f0d441a7897d1ac63fda836c20d20da1a0285ac613216944360ef81d904cd3f7e3a08fdea217033c1a74ff7883a106c0314ecd9b0e418c0bc853d00c521162f585e9028e142c03142bf87f60afc22f8333201208f4114884503f50a761fd889912a63fdc2308b0d19060a7482c81651d99306622f8c19066544263bc85b90b591fd620b87f4a20f0e0c1be8a2a832f18dc0cb862c851b0aa414651058e2a1acc70786a92172077437651039d820ef2880c1ff069943fe2e18b7f8fa21e72038c93d17aa25b40388b7f21fb1ce45e14b7f88923ca45bf8be920d101c64b6893d17aa3ca43e18bfb0c0e2fa4582807120d13bb621b8eeca1f70a0c00650f986ee298a87bc64315fd43d64b087b8a1e7070431750f1881a102c03150ef8f7243b620c90eb882e018a874c7b50f6210644b050e7887e2a321d7c34d075e0d4a708c6a91c221ab2655c4cd0c022a8248dc7c117f6246a151c2a31955401e14f9006a1cb0de418c821b0fa9438e4418d9ea0fb09ec1ec405780ae41f2595c057165541b602b906ca0e7015c839506f80ae41ba81ac0572069261602b89849ebf015c7af4f6380ae3d8a296c0570a59258602b89609cd3015c7344ddb80ae376a721c0571c85395e02b8e569b33015c6cc4d8180ae360263dc05718f536fe02b8dbe801b015c006400b80ae002a007c057001d369e02b8da698eb015c63a442180ae10825b4c05716d12d5e02b8b568087015c0214b2580ae2c92031c05700c52cb602b8b2c962b015c58a4b3180ae2cc2870cbed15ad437e02b8df50016003c006803b0d55349e31e8d26a1bb0acc10a50db8ca619544964ea980ae003c75450d98a7a163286bc05704163d4433f853d20d9435621f8a96a1a72dbc58b8cbd0ed20da2776c37d1dda1e0a838c05720e1434615b82b506a9273e067839b139d433e21b8eeca19b015c58a86e69d57015c0078eaaa06f029c07c447d834611f260ac43f088a2a6c5ee8a868cd70dcc111863b03ea19ac47a88ff16de2c5c42b887301261a341b28369206e091419983370a9e063414d845902ce2fa460a50cb85c208ca864c6eb0dca0b7414450c780ae0034005800f11b9431637286e90cbe430e16d8288a0c3015c83087b0a183015c3e68ddaa17f0e9c7f790bf14d13fbe3bb8feea17f015c1d38a6d0fa21e8435c8a6706ba29c453085850f621ed429e8420a17b1f443d050bb899a2ee469f85a0a173156c24e8514a16f0054287828aa16b015c2858063028217aa859c7770d6e1aa2858c327064a23ca857c5750c6542360cc908ca15b05d40e050ab8de629aa854c27f0dcd2116422883ca14f190c36550a587fa0bcc22f4fd58ada12ac2764eed928e1f9c49d8b17127a220c5ea83eb062e2f943ed8f291b8e0efc1de852f02be1bcc64e82bf039a3bb22eec5e30bba062c7ea40f781ee01d268ec445062e3472851c445062e0db2850c5750c59427e1ae8a6ca13b16f42d6509b8e7a29aa84cc73d188130c631e8c30a12f13346205095862e296a649c37119253dd67ba87a6a12729f40fa8a42a1232a0c3818a7ca11b02b40a84cff80ae002c67f50878c76199a842c0f50b6141e61d484829e97015c006800f001624c2792c2e11beb015c6fa4d1b809a3c92627c317189d0d6e11d835a8e9f1bc47a5453186f614c237ec6fd1a351abe02b817100c51aae35786aa8e9b1d3403f874e9e4b00bc7924f1581163c5258ec01f16393d960198f64804b0cac0124e31806238c26aec3711ab93e5e1c68f9680df126c0374e3d932638f283ac63d20f1398e0458e629cf300cc73c4d7d8cb635f2706c65f20e9333e3298e0c80b7156c02d46718ce2333a825c1d720953a760568e9c9d2b195c74a508380ae0034005800f11dd41ee02b800d0016003c499500580ae002c007800d1355307602b8c1c9beb00346fa4cef87f60dc46774ff5864a1dd27f9c7cd0f613fc601e839104993d8600880d69e83004c0a84f31964e398a74cc3f1135d36e61f58d7a9aa310d48024d118bfa2fc2679c39f06a133761f887a8999b082c650c3990699326e21f8fbe991f077c1194bb384322eca619cfcb1215304e35987770f3d2f1e12184f6944734bc6b94a1f83ae084250dc4150f71285e14386e6942703b41b44a0781a60d4a501c3fb1e9a3d6a2a2c4370a8927fe6048c111e7d0be6230846505820be24fdc30f06d127de073810e93e719040e2866893df18f466649eb8e8a1f041658092937f0fcc61949bb8c7a1bc40f48b94934f30243334965978e)) (q (ReplayFast.packedGroup 6 0x1baa932c6570e9639ac3738279247a1622931cb1114f930c6618924d0d7549863df925fa4be1cd46868a82a4bf343453f525d95f21e0a7bdc00b1e96420c0068f7aa4b708ac0f3525994da495e1bb8334a4ab002c7a59083001a23ac00b8703210d494e03d87530295494603d8752a49f1c0c66e524d920a195c78c84bb23fa1b942f7805f0e9606749144c31894630c48fe524b840e0d32924c60f0b59491e3e98633032607028bdc35d152d30c62fe917b1ad61e0449e8c310f85491655c835d156911d61a88353237211d42398636a48710fc539524187e20f0a91fc5b3014e35025dac445176939ae32f90fb0dcd052e0a0814b1cd6018a91ec0630512032c03b523b8bd248dc2f74e6b9cd601d284ac30f212948e68a88589246f06744434c31981230c27bfc445150d30c62228c30931304bc4c48f7ea46b11145404c31986229f2919c317088a367c5888d531fb63afc5fd83f5100a00bc3f04c3198622a02918ca8715d238dc5775227a44e29f2917ca8708722a6a8c5ca85153210e48c5522d950210e454a522b83ea29c2914c00b02a1489e21b8a90a44b1f04911d2230e6a1cc4571522395ca1cf45755221873a0d3a2b3c6110acd487e308800ea43b1a543ba521b8ef616b290cc37714cd485e5298aa71cba28e290ac27f0dd5484e3bd8775064e0c946a04e6d9cda2b02908ce9d0b5d483e5658a71119e28fa8dfc31f237d4836379872f2029482e1c08bb4a4131dd44ef832300e9481e3e68c74a34f01f48d3520594f203ac51451a3a34629b2901cff722b948060f38076a3f30fc41f58a5ca32702cc03a50c594fa2f945484dc39fee0d3a31ac7cd1bf111b631a846d0f390f2621a83c92326370c862866f23f212d45db91af167a21142f5807904fe0f4c37389630d2a1d4a8ffcecf082e10641e380630a6a1baa8fccd1123d617a28dfd07106a5431668891fc9b87370c1e491bf232619bc68891af086a17ac862815100ba430c6a450c5921e002a78bd1eb23f212e26e1cdc3232646fc8fe90c50026002c2b28f16a18b0f248c991bf1e3217bc0a8805f00ba340c8644f179e2e431425d51fd9e3217a26e1d19305c63c5c6e151c595be471457a51fb870628d2862c061218947e603090c89b870b8c6e190c4a3ef249c76388eea3eb2cf48ee85e8a3e7002c2ae8ee6857f073c15f51f1910e454289bca8515da2bd4578913714dd33a67fb832319d147be530802514ed47b63a890049f9311bc7e451eb8a6a126425c4f1f9e3e292a8f4cff706a5479e543802514e13a8653c802514c525ae750896aa3cb2a043798a82a1772adc5578a9d156a28bc85d8ab8a3c72a345448a9317722a5a8f0c31107ca0efa5c2cb8512ed477e54a8ec7152547663ba85eb0bd202c48ee5193a3b20f248a8814f23264776583849900f1424e8498a5a9817302c72e51dba3b617b284dd09b14d147668df91d908a9476e4438588a3b3344403f8b070bd1475e24b84dea3ab2bbc39e8ae8a0ab2a0453e8a8520aa2a0a7f0c6b70eee3f828e9c00b002d4746493889d002d473e1118b22a39b2be41b88a98a3531e2c3ba508d82e64232443c0a923511db6443876ca2770c3c89d51cb8f3a11b431b51c9938e1ea28e2cae706ba2bc28dcc05f00c210ba1e4c3c9237e00348dc91c4a38f2a441fd8a66a38b0f245839192a3872ab45778ae915962bcc85d8a3e9fcf2b9452a8aa914763f9c56350bb81d642ea8e0cae7150a38dc57645a58b4a137a8dfc1a3033617aa8dec2f5152146d64e391b515c146ee53e8add1c722b6a8dcc65f235d46de14081e6a36b2bbc3788af2a367441c3c151b1956e2a2c69d8ab8a35f0b8c16d86e6a35b38248d5ca57150a0d6c53751a982e205421e4c07d0792469e03f8454a34b2b848d28af297970c445e551a599622bba8d1ca6914c629ac5dc8a5ea3431bcc6d6519f8c861a2a8cecab70c862ad28cdc64317cd466621087b8a32f2e84579519582a2017c25c51939a2217a28c8cadb15822b64551918f899a2e928c6c39b1ed1462e5768ec715cd46063e08f7395b61cf456c43c9864a01fc1e48f7307aa461c8c086550cee140e35c8502a3130e848805099938e2b945758add158e461484c466b861e19aa8c3c65b16bd461657284cd1551360e6c18adb0c862b628c1cadb15b2357c5274503846e079a1e4c32500fa460432a86770a063dcc25b83d50792051c3ba81e700c61a748b482b9060a1afa281cd11002a17a428184b8a30300548bf8503097545fe30885e8a2fb2bbc4f78ae0a2f72bcc44e8aeea2f329bc5368a6b14ce2be482a51778832018a81fc5390971341e81f87350e623a5447746e180ee01d403c87a30ea21cb43e087bf086a17f42f486e10a1615d431687d30bd616240b88d0702a211e40df83d9063e3b628bac77b0b6545ce3ae875b0f521e9c2b6816b22e30a6c756516f8a4e3ab277ac07900ee0a2c49380610e62145c5ec85e89ca73bd4408844b1ca545b65a283649ef73dec475516b833e06641f0516985be114a8b3c199015a03fa8b2c5170bd1458e5888a86a2c3017c0308430a2bf04bc4a78044973b07d41c2824881272e74049515d84160e641aa515b8d9a45663fb8902a2af193c2d985b10ac2127a8aac18f021d454e29c8636a0170c7c80551519ee62c1c2f7514f8b1a02d48a6cb4d0669) (ReplayFast.packedGroup 6 0x49b6769826f1ad21b9a78bcdcf249a1e0c4a387e724da3c5c521526d804a297452084391c4d485e8f586e50e5a1e047e0c9470fce2c445218a831e2f29cc21f8e2682a330c405887b90cde054425b84211e2e2a145738af11e0e2a6278bc7b90842406c2708f171ec6485c795c97713ea29d453f8a8314b629cc53c873518ca13344a1893b1e562d1c628860917023f046d752178f724a0c80d84e11e2e3e4a8ecc26f1a913e4e3be877524d63e4c2f551ad9c621a324bfc0eb1aa51b4e53a8439151115062a08ba519461cf43218ec7006608643698191059609bc0e687fb03ce23a403c860d012a13344bf8f648db3171462443b382ca1192058c6d9016230c41d991d9235947c62b084e097231e045c88e5ca3b347c47b751ad876647ac89e519595e62ba48b2cf7f174144f630785e8a1572c445414ce98de61d7223dcb1108eb490c3e043b388ea42ac1d986770cde0abc2e68ce9221e11ea674d095235a479c6e59233249a24f44a1873117aa30446979271133245c223dc4b719d211ec5b48f398ee20c848ec447b9fee476c79c91650aa64774317832108f60d3223ad0ab08ea443e2fe814b9a1a052c54044758cee12e429c805f23d60ecc2f68887232a353c00891ef08ea443c1cd85ca876719dc1d990ab8d6a44f279cc62d1e72476a1d9d0ab096e0abc7cd84a3076615a42ba855323b6171490b8780a15747ac25c805f0a720abc3e98f9b24da46b48f39233249a24f485586f317aa29cc5868a5aa4db18b431985ed0b9604740918d4f06a142b68568630a4cb488c3df525394761bcc51c524d9506009453651718de6240468587310eba1d6c0b5852722e148ce540802514d502b60568036a157373c8fc80250e4642ac5364929916e24a290bc9431a5e312c90b92330e621f043ad86f3245d48ce5548a551cba28ea914c6130bd9470653f843915251b6605886d8a27b4704863d2230f02250c5a38b11150229d453f927f150542360d081990bd91b6603e8b071db90ca66868a76855f2a145768e3915e1052e44e8a82816330c433b866f055e02c44828329096e052c91486b5120a15d436c8771246646b48d5893b1b962c5c86386e71cd6401416c908d247a44f42f585a50b11431e3a58697189e431a919c77119d2277c8a58d7d1ad22372914c9050aea1b643ba86950dce39ac84685eb0bfa3434863926504f248f4311817b00c54236936806304f248a20a5cc310cde02c435a8905065212dc2ba86d909463b7448285750b9a4a0430990b50b8a17ac147814b0e5a1a543ba9209061a46b48f391ab127a250c6e58bd5182234bc625927118861efc3e08b1114ea290c52d8a83145245cc5f78683007a1c2477d84f28db33e6c1d94329a3d63b7492642ff8c2617b40c9863281630abc61886770cde1afc0a884b70161078e5428ae71c422bc2058d01b03c64a0c05885eb0c1e1df43ba82ff0c1e1df43ba85fd203642344ef8f9311b902c680d88871ede480c2c4877d0b8a1dd405883291cd61cb49438781128624ec5a38c5116221b620f1d23322fe15d41d9860f0efa1dd494281e305ff02ac00585890c460bfa0f1c32924e6078c0ef8e6b05ae0ae493d8063248f034488943b38fa60ecc2e2862ca46701f4929928ca037144480d427984f2406618082b8976b0e045da4e77a1f648026b5c511203110c673b8a968857494c44342ffa4ce179c0bd806304f20bfc15c43b38fa617ac319816f248d0abe618866f079210ac6b586b5120a0f8c25185cd252612dc7fb9095235a479c8d5893d128624ec6e58bd51822220c6258b1724e248cc2f585fd0862162431186210b8a310c1d99291055e121a919c3e30f561ea429790950b9a04c4621929102d245349198a5aa5270f8c8f5924d0dd6184c13785ed02622aec3c0893d14ee220c18b83c29ad710ac618866f0792128c35f8151096e35aa947c5fd24c110c60bc8431055231ac3734d6b9fee45fc94184e11e2e1df43ba926b0bd617f494780ab0016162418186230c42121c1b78d6b212a0f8c2e68781127a250c5ea8c11189649c462187bf0e5a1b9c154806302ae4a446868a86a5231ea43d5852f1d5a1c2c150904114d94a3e93585eb0bfa45fc846c32918d639aa1f7c3ef1d593c5e30785b7211905468f584b91e2e1b94375926700be00440a8807d0ea549ae0b98d4e885730c433791b9085649ac48292850eea1a5437382a900c605cc946cf9b0bd54a2e17a8ed2a50b1dc4190832324124a12944d113076949ae8dc8c310cee19bc93584b8a50f2c44542526b885646e48bf928324d60c84191928580ee49ca935c77524d61df40668f6ea11b17ac84685aea50745fc30992530bd545fe288917ea4d7480487d82a924d548063738f2524021d4a940c613201949fe5dc8a78a4fb0ef40c4813ca4f7010c1d88262a4f32b0c6318a36a4ef0f0c1df82c704e51b6653a8a7f14f21b64514527587f629ca939cea9001a431c7a5907b002e006401a8eeca4e32e0c4b9504582f24112937c0c923d149b602e814524d701dc144524da3d63c5c933800ca47344840fc51bda37a293a6bed0051afa26aa68fc3171a3d30c661886ba814f029c01b4c31a49a30c48fe84bd1aaf355c91c497d876a25f20a8c15121f615942f652699566491455e523da4ce142c73586e704f248f2933c6e505ba))))) (q (q (q (ReplayFast.packedGroup 6 0x47cc49a46e185fe02c47ce8657120a0f2437085fd19be14d42f38f170ee20f6c1f082a900c610340bc922b0342464a915c5fd2133311483d4f1792c624de19388f1802e341c3df46e185fe02c432b811d0d6a173459e85e9108a00ec49688f3006e00ac00c8035002e246449891eb051e09fc7048dcb061e1b9c49e894312761cb434a8bd5182234bc58b87bf0b6a2fbc7ed89370c1245cc58286e10e122c9c2e2868311e10bfe84c80b1079245440a6814f05fe1b0478b91fca4531cc47a9521d8ac215943584f17845a196c1928611001a4604140825d1e2d474619291818cb646dc118800ca13302c433786772302454425b814d029e051c03191110eea1a7484c91a184f6079a84cd11100f247d42fe9098a30302c4337867723d63b9c76e85e9222217f43089098a2231dc41928ef4a1331dd434e91b723a140fe9158a589deb01dc03c807523d917e63988af28b9710fc54945678fee1b321a3c3fb1201078614383e082432a4421f9180823b02c408e81210ace0c7c25185c30b1203340f087770d6e2d7c8c38f8f11c248a474a41e1823a04842e18589019a03541e486d90162159c50d84a31e3212ec8fe8edd227a14e42fe86111ef6010c50d831f1c1a003414083d907c610241a58347032e46a435e91c3236a0784131909905ce488c6d64567863e19bc33b84b70eea1e3c839430b863e10248c64121823a048405885830ace47f42fe8f191dba3b9c30885cb0d820c2c00b889d0f7e249c74a872d0dc9172e08e80b10242160c35d85678cee12dc8df44e3946a2a8c5278123158112f65538ac51472048c529442d988a2a52091c0eb180d04861e480b1023a286c09185890242033478c86c123fa3b742fe8611061624c400b86e1113a249c74a86e486170c7c32d81ff045a46da17fc92723ea3c4400b41238b121aec090c0cd01aa0c7c25b907100c60f6413f827b1dea005a08ec3c9016210b418f8a1b1dce0bfc81f84bd097219bc33b805f00c217e42b384e30d661ad42e5830b182a04841f18d8f0fa604744708017126224cc49382f50e62468208ec31f023a18cc308921c823b047409191109b1f1bac1e785ed0b4f17f466f45678b4e17a2271c2ff097a19dc05883c9085a3b9c18f84e30f2e17246c744e3879202c421682ff097a12e402f867700c219bc81f84e282430d4c090834c89c744f42e584e31dce17e418f86bf073e33cc08f92810ace24b448c88ef002e24dc76b89268acf30543a68567001a08ac8db52819c1a499c01c830904c50bfe17f84bca45323ac00b874f1265487618f865b001a08c41408f17a43a0b9260ac14d24510bfe05883c9085a3b9c18f86610cde19dc17f86b31df2017c78b83e317ba3b9c50d831f24f617bc1e78c150432079c939c933087e47da60ad22324e61f0486a8c15087e2404725895319ae2c8a939cbf715290bfe33b80b1079210b47738a1b063e49cc25c805f0a7217e433b87d30cde02c4773862d05fe18443ba869d236e311c49951b7a36e003293fcb471abd17e618f84091d9217e2939c0b1143619bc1e4842d0d7e12e45b8853924e549ee706807924d949ce3e9862d0bfa1844932926d8dca499c3a951dd9202254c66b8c0116462b9c57d8a92885b0c7c29a842d20e219dc1ec8bf9237e053c357827f04f64772335c9b913ea29f4521866b14fd48f64698aeea46348ec2c44f7b80ee01e403a8f7aa42f2ba45798feb1535438e1ae8a7c8857009453340b18162438c2e185890856483678c923aa1c712f4215c42b01623f9e3e587b09e4300947908a6c9eab29fc5418feb14e53ce69118b1088573f9c25b80b10d6619bc79c8f550856170c8dc85888857170c2c4901b085617ac2fe85750fa24a0c31b81bd037e035c0058c6b24793d5679c8fe7096e02c435c86b30cde3d5491890e3004a47e453691c194d229044a58a5ca37348ec8a88b07231701f444350e3948629fc5418a5b14e648345404f558b86406c2c4842b25193ce67f384b7016219dc79c839d1fee0d541a685830ee23e3a79ccfe701621acc3378f3919ea19dc8a88edd2476438c93585890f2e0d5267ad267203633d279cc0b10cde19dc3598fe7096e1ae47aa8b0700fa15742a98f392316160c3cb8350a317162462480d521e5438e33791510eea221c3c685889eab14442ba8f550f1a1e2c2c48c4901aa065a7aacd2913be3d527f3c0b10cee19bc77c805f23d61ae433b8fe723de47ac7838677073a48ec1a850c78b923e3a7f3c05f0d7246e48f78f0724760d4a7e0cfe714d93d5647088dd002e24cc4778f5512613c5e1a9834d07460362783c5ef1dba353a6abc5fd24c930c65438ae915e63c1c54d4541a3f249d452d42af8f561e9c6c686f315062f9454b415180ea49ca058cc310a821ad40a880b10f621ee41f187cf1aae12dc7b18f17055d355e35a83e323d60abc6ab8a8115061e043988fc09aaf2a2c66985fd0bda04c43c090e3127915060a880b10f6215043e7918a8b4f169c3ba454182a230c405887b10f7219dc33784a30b9a1f3c86391511aae17a427c8b0700fa49ac9118781127a250c3fb8c4b168e310c3e087bf245a15048e050c7a3d644f48634151986202c433781510d6a485c52b8af1206a2a143dc83e315320bd4936521782a230c435a80b10cde1ee41f187b10f9e485c25b8f631e2d) (q (ReplayFast.packedGroup 6 0x2be43c1893d18021fdc91191df1e2e429c2e54ce792a6300491187c124ba169a66fcaad099a2b2a49bc3271aa923ce83883da84a7094c32888f31a2235ac93685130bce142c0f08cdf126d23ce05882531f9e194459e88f304062112479c0b111e601e403b87530dce24b613f884491e7144c25086e50ac649b2129c8f304a602c4673868084a7094c479cd5711e62cf486d48f3967a1954329876f252e01e44778927007601d403b8919002e16d49564253a446355c64c86bf016223cc19283270d02082412e8253125a17ac19383250ee21d340a3814d07ae018c17292a91f8523ce35f80b111e64a9c3408201167a24b649692ab8bd617a40a3850700c523ce35f92a7254a07a410092ab07c20f640a7814707c6018c954904111e54aae59e92ab0bd53f0e48c8079002e23bc4938fc3255b3b5c88d52ab828e018c14580772553141c2f452a78d7e02c41048680a54b02c434052a397aa24026f3c40b1bce468294cc9512532083a885c39b22153aa60058ea89be746bc6f94fc3801e33fc7e14f2388023c8a39ec73d156d4a8610691be85f72fa443182faa53f1434007529d97f20f7c16d828aa3bf477c3e0909b25363b1c50889d513260a74574529b942a27644cb829d15dd10ce1598432a5330acc1ee52978ca6195401b52959d8e2bba949c00f029a17c2948c78312762c5c6274c7fa43616fc63f528d95320fec53752858f1a1e2c3184ca9950229fc6548a72a5071f04940c44514ed49569118bf6a13b1de484e522b801a24d290fc223149148065358c83152935be8df831f054e35ba8f9c63b1701478e54d8ae919522bba8eec03b006e16ba8c0d0f107b90f26242879308fd046608c847e816302c424c85e9079217f40588499093604740a551738c22184c0075045863e1dd24f3d1e315291fb618f8409073a41121e4c0b109323b74308800f093604741e489e70bde051c3f68d58a0fb41f44f18a6aa1d70b5c1698e928fdb1fb46a4507d93c63964529504587b20b4424047ed8fa2004c2e184b10b121fb413b80628fdb43c43f690438ee20f6280dcc110665279e4f380b1093217a280cc52f0f513f962228a7e93cf02c424c89e7093604748874f59887e297273bca611c3f07d45244ddd8f7212c48754d8f81d627ea4f3c0b10932126c08e85ef1dba279a6b7d07107b1279e4f38d498bfa387a4f3c4b10bfa279c8788bc893cf051c25880631a921b041e489e71ab317f45e449e7860a184400789e704be37742404d498cee12cc03185fd1792487c20589e697931f0c216889d21a9279e13b90188b4f10fc54c4503988a2a4220bcc4515150f3e2fe81e485ff0df41c08a4483cb1f0c3df85cb0e7a10b208ecedd2036499c00740b185fe02c408e81e5082e17a42f591f523262d4458383cf230e0acc03f91fd0cde140a20bc2ff1fce02c417f81e5023a39542f783cd082e461c6ab42818b8616220f2c11d05fe02c41e487b903ca47d48c9832520f9079672a8edd0bfa105c1928de707b20a040f2800d0ac215947499264882f395477385fd094617344938019006a24c400b87310de6105c4f38b3b181224644aa892122e5105e77386b32085047617f80b1082e047459e85e90bd621142d38b51029a0f3c159851101622f2432f91811ced2f2628880771a921b9c3378d58823b0bfc7f38417079202c48f9811d17923b9c6c78d598cae3dea5e4cf19023b0f2405891f305fe047433786b32036363c8f591dd0a6a179c4b190f10f1a3d640bc8588882f0bfc05883c91b9a1ee420b8b3d0bd2211403b807904fe2f246a4c7530d663c6234ac3d70dd5105e1e480b11b9a0bfc20b8f191dce17bc7bd87770cae35bc3754417879202c46e682ff0cde1acc35c901b19ea47ac29a85e707b60f74193827f050a01d403183072456170c2c487d120890bfe20b82ff01620f2434a91f31a923f946ac8ee70bde01dc03c83cf0ea61ba26a4c2ff1a920f2405884170d2a47cc9008d590f723b9c7bd5201882e406c17f83c901621a5449b91f39c1a179c0f04d598ee6179c6ac4dcd864a37326a4c695082e0bfc05883c90cde19dc80d8d491fcb363c29a8cdf9b1e179c0f0901b0bfa47741f0827f050a018c0bc8fe519be47ca8eec3270796016603b80589a93352449bc5fd24da179c1ed8771126d352619282871bce079a0f0c32503c1337e0d080b28d2b105c17f80b1023a0f242518b3d0bd217ac42285a70a22053413f86951a920f6419290b1125a01dc1bb8cde9a9309fc0a68b3d16a20acc900865f1ef5337e5cd92548d2b02c420b884504fe19bc37386770bd2144417f869505720b5c3a94695882e02c42f485110bd60534422827f0cde1b9c7928677167a2d4420591a1126619bc21f8d48882f0bfc35d80b10cde1a54192877505fe04741e48cdf0f72105c8c9860f0ef9337e33783250eea19dc35f8cdf2326395476e91dd0c2246da8eec22b0efa18646fa51938bd217ac29a814700c5337e192827b23420f6410c83e30816337c57c878312862d1c91187c10b96467c78bc43f1529337e5768af123ba2bd234ac2ff016247d42fe8e551dce23bc68789268b4f02c442284170f710bfe17f86950cae3c642d391fc8dc30c9c3ba469585fe195c05883c90dc20c946df869512c51b8617f80b11f3a1b847678417083221140318613096e) (ReplayFast.packedGroup 6 0x3a62968c30525a1047632e811ca4830c4492052498b6e49228c4c32123113b3615b8ecca2af1dbc8ab4313871a0c4a9a8c471187149ae22b9350a0db147c83651cd865647322d2c5610b4942de03f90b69f9b147c7e643cd879a49aa858c31f2161414624c9050a6c3021c04484649d131c4c7445277813249da9afc6510e2619ec9a6867ca6bb2abc5458cc5145d4d6e29b87249bc7378c557447788ee09b29acd06f041609b413483030471331e2bd8cc6a0df0814837535794ee4d5655a93539c422ae29a8d34306f6289a495c85712554d3e1028b64a69b47ac9a5d26720961baa9a4c3a30f3d324e18b83711925384e3e885c91c25331618b837b19894d1e0ca81c0a68b21e414e44d18c7621dc43d88cd168e15e42bd84d11856365c5a2534386e20dd451552dda5ba2aca649c29d10f2324a784cf0905394d061b88e8481b302a40b880d89e932b045318a8d14963d24562533f85ea306299ecb1114b54cee3218e9aa6731ae40125337925213d274dce9b170105fe0f7817e99b7240c6048cdb26554cd639a8af2a6671cd456e525180fa4942998c30105c94cbe853932a93b719544ed532d81624cae2e18584a3a700348e9478b8f161e342f493298c5a14ce2a985330ae934fe69f868ea2bf0e8c2e480cf0376457a993cadd0e6a498a97dc00b25f5438e8718a829313034c1d185c713114c962e38c48906720ec4195323802603e2990c5bd263f16b402d85e8a63b0dcc537531b81d60dfc1b4531984120ae289cc31707d61f6c21b9138a62f083434053159506290c65a8a72a61b2b1459c8a3890bf2b0c3978ac6857b09bc986417f88be118415e817f10bd4c4e28586e4a55f14ac9575311952e0f945364ed794fe2a0c53a8a791dae2a02987c83703594c3609883c49c870e647214ced8c8633b2985c9f51f894c2628889a8a60f2cb4154842ea60b263c5068add14fa3bb454850c5a18a1e9c3d590910e060fac54b4f77801600347bb88eaa6070e640ff83549b870e646e152fd860a11fa8fed1fd25f94c0654187db152d4bfe53b921f1b8d4bf62f588870b194bee006800f11d50d86346836110214be654887db14f94bde8fc87a8a5eb1dc41a752f381e600da63dcdfb18f54bc63da87b1082a3d8c29e853725df48ec2c652ed96621ed2975ced922a14ba628590eca5cf10fc97152e5962a1ee2971c377195d4b8614381e683c7078c35d52df82ea05dc1a752dd95720d7455e52db958e0d7456551a1864a468296cc32507bd4b5e16d83daa5ab0c4440852d380220362968c399040e098a967ca790622298a17cc16505f14b362668da4a59743c4958433d8dfa0cf467b52c98e5a2c020dac1b5110d4b1e2088207063e0d32962c7bd119d4b0e03c8516a58305c495fcf190b194af667b8c9c9f330e947cc52bb96f21ba295ccb3d126936fe32f83251b7d13463a184d10d114ade18f907125614ad6043808908c53aae0058eaaa2ef4ac43fa9176a5673d8c3dc52b187b60f640a392ac9cff39fc3e082c1059609124afc65d12bd4abe2978666a55b09fc03147e9928e1f9c49e8bd507fe1fa43d54fd797aa30243868fd7210d0f0601980310d190bbe17783c099b7128c66d80b0943f0a9c50f5297898603842d7525f89a61a32836c54b1f99023e6048bd5011d064e0c9816f03813e4e0fa8d269e572b946518aea99cf01848364ca987260e545124253819a16320f1c25303c6429c6738ca90e26194434082530d7e082c10082092192142c76791990a16018c0b990b50bd6183c7c98f2a9953488c1298ce7195231d63e78c7499532c446544f0f8c2617aa129cce704a625840a387131e1e49928ecca5319b22b8a787c5fd0bd5339e7878ae715e21cd467392869c87082c3288e430d0146560678354a2e3191434450db847e15344918cd717493c3e7878ce7214e173435f820b22e2194434086ef23b2436c8ca5165a2ca2bca86dc20b1cbe194434087810e2a1bbc49e8bd50fb62c4492f84310bfa436c90151d9937227d453a8a7f15061cd43c08943127634bc5a38c510eb61f043df8bef0ad6113468b880aa2e3173479c878115022a1c54189f512ee24f44a18bd51a5e45c2787d29719ce3c3c84a86510f0211143e08e911b3624f45ea8c0107e2337437791d89e1f339c84a8f0e9a2f133468b87ea9e1f339c52d83770f0624f46088a7f15061cd43df85fd252e19448538a771e1e1a0472f87150bd61abc2c64f0f83d23c3c19b529799ce173479c9296a5530ddc52f52a786ee298294bd223137227d45438a7514fe2a0c5408a5b1dae1bcc1bb8f530f7e1f042b5844d0896202a92ec0d50b1915c63f188cb0ae1476644291d90779477e1f8831107793dae3238f6aa2ab405c8aa4f0b84423c2a2b8c4f309ea14942b851a38c161f228c0c1ab0fc1436e35785eaa14f19cc0584d1187c63e82673c25319ce39a438b8715028e429c42285ef0dba34448c050a79aaa17f44224fcf8bfa35563e187bf21aa1cd42e54ce799ce094c35f8b711aaa1c9c29b8d590bd1355618f8411055635526abc40b05560f62673cd5704a6339c39385370bd13f0e3fb86ca99cf339c2058253055624dc02e86731f8616342c285c501ad3f0e35f81a719cd35ae4f38b0d2345339e12986ef1ab2339a6aac3d9086a4892673cce7242e1ea494685e909f2))) (q (ReplayFast.packedGroup 6 0xb7616c82dd1d25471e3d387ab0e06471a7abcf5707c14ae68d790eb08321ddc3099273164a0b5c8888c3b8e960a143768c3b0a2600ea16bc61322e6002c9bc42d385ae0b4c354512d85b20b7435451119ab21062875c419235e1ddc03f921d0ac2159435386b7191e1dd220cd1af0832196c32c92b896a3299c487cac1119e28d220cd1af16a2243c20c877721d61acc39080b1161644443ba50eba35e2d443bb855b0bd12d469c38419235e1ddc8968b3d1dea4dc435b86b32662084c3908b51275a17ac0a683d723da4aac2f482b9093a43aa5a8cb51275b2d7c8d75371a35e1ddc59e9370a7571f049d4c43f15154e8e5548731154d4e7e3de8bc8a73b2a6c21f8ef8a25b46bc990912ca5272f546db512da35e44b435984190eee47dc9498b3d273a1d2c915539d9356144c4d45293a5262cf403a512d883246bc3bb91f7108a4e745928b3d225a4de438b8513001e1d2c4d4539da35e1ddc94986e100e9244e02f8912a70f0c948c391aea70701fc03e8452964b49cc60e8b250d514de601c803b0d594dc62f485eb029a49cc24e803a961713645855331863e2d7a990c325230d00de007800d006d4b6e1878a66a25b2cf49cf8f9d001e003401d912ca5871ab435382e10ea14a7e6df874b001944b68968d7ca4f72ae43988ab6a4e71ab479286a6a4ab005428091f48ab7157c2ad86a68ac71aa42b186aca47b4b2c8fbc061108946be02c87790c1e4c828bdc0d907bd07860f08a3e9ad749546b551598c861b3277cd23d15e5044e089862e926f4b5c49b832500ed35ae8bd8a9281bf037c96b4c3b864e30ea498c7710ede0a146d348ef97ee41ea10ac2b504291fb600a8e2c80b301649ab40dd94fa29fc541835d150d016606e87d11bf649a402c85fd0fda4992470c3a9037e4dc23f6c0dd0fa24de487888e1063e2f741ce8b710fda0834156834f00c605d424448e181ba0164470937921e2194430986110ee24e1c96591eb0bce113c1ef800d04fe4e8a470c651270e144c3ba8ff5064e24d23c6c65104fe39a4375478b8b923e1c35e87988e9b1f2c97640dd9f9e016620c926901ba1f4402c876f0bd617a40a391eb0e9a1e34994474da74219ec29b806280b3037402c874d086a11442278b3d1fea17a494f91f68e9b2cf406e87d117b601643a684191fea17a43c584f90c72194c4938931002e23bc470872f0de6357c499d1590d951e2e59e8ff50eea17ac2f491f5046a0c7c0a6814707ae1e2c03192c326624a7a3c5c0610a6e2cca02cc41900b249a22f6d2db1585078651b8a3b06ba28d202cc0dd0fa219449bc85010972078428885750c6618b402c81bd0f1a4e8403141e18a022cf4328927b270617b206ec41924d22cf420c939d01ba1dbc3b881e10bd224cc6b580150ede08143c58b649ad713e48f192252446172c86a8f170c861bcc36589111142335c4aa8d6a9267106406e939d0ede1dc40f092730ede47d4955878b274107860f08453235e10ce38b884483c34de459e92b1256e140449981e1028e39a42198ef89267005c4778feb1265037620c80dd24d103fe2e590d5087e03fa9d3c4310f814db65bc86ec82574db454940ff86ba2a4206ec0591fea47d42f581470bd22cf49ce80ff24e6194c286850725561dd42ba93a1063e1ae47c080dd008a07042e4812b0f2618b29d2d01708c14e8e36e8b3280b3140459e865122fe17ac4228ff512c60f5c38b8058a74319fc15a867a9e1f0534787539fa526053459e81e100e94a4e03d807d25254e760a685ea982b0eac4a744198f961ed43d88dfb083243b429d8b530c6618b460a85c903814e6e02f805d0e554e6639e8ab4a72f265c4ec8a150fc14e564c789d1141a1f8201bc03b006e16d2804c7cd1bf505fe6bc900923c205fc1de4ff58caa3fd296bd2d707bd3ba61928ee89def0e8c77b539386ce354c921539187563bda837c6b9074241ba9c7c37106f22902657c371195d037e0bc80de842f0acc10b4b55856e2d527c4c7791f114e3629e84c0a5db4bb43d8538b956a2a2c7f58ab8a71329747488bf6a70f194467a93830bdd4e1628885eea707051c73453818636002247bc8f715714dfe50f8211056624da5aacb550e554df602f805d0e4d4dee328831f040a4b8294ed07100c6051c94e53798ca21c542858cf4a6ef1ae41d090d6a6eb0c7c8389073069e08340678062a2e31a04058867c9eaf3d5c14544cf899e45c284fca6914ce427c53852938a264a4a9b9c7c30f7e10d43968dbea5b74b6c56053718b9242229b7c6b91ea14db68bd8a90a0df082c837936b84da09a41698238a6d319047c68009193a20bc1f38ebca6cf473c522536581d628b2915c00b001e48aa48cc00b001e003448c4b4f969e199a9b1c3ab1b753b063968ec0a0d33ca483451058eee44128ffc71323fd395e3e58e56a2230c9c88850df8ef6437a4e7c41d139d2cae1928b2aa4df0c8c937411d8a2604728b6c36701de03b48b64f15922e3c52768c08b1da1324e21f8c92a20b196c8825059811241626d0c9171b41395e2e18e56927f245c49f530b92ee4c2a17dc08905f531fe26d8c7ea2231dcc888529d863e4a726f3c3251bcd437e67f90dea1a7088c86949cf80ba273a595c28716550d6e195835a9eef003c7bb47ed889e1fb26b7c0611add49be02f926ea36f0c948db4e998622) (q (ReplayFast.packedGroup 6 0x1aac3c1893d12762c5c9f6944711ba0c3c4028c510d0a0cac01a802b25f61ad400b8eab12321ce43988b0500da249c40b9449041e249c97d8767001e002c00688dd18220ddc6a88a0b17da180480e843f18c63c0c076907b101a40d40e583131e96212405f4d518ee21dbc42293db254a17f43778e691e961f0c39181471aa151263b790a98e2e42a2a23c30f100a002c007800d0d0a00d40158d0d088a354c2a885951b8e01b4466884b03a20d6c1144e51a236394430487be9ca3446c49d8b1727da249c187893d288a0ddc005800d001e00d400c802b1ca20da41b280ed08962c143ec864b119a16543df4e51a23624ec58b93ed124e0c3c49e944506ee1dc4005800d001e00d400c802b1ca21d9c3258875160a1f6407692e31aa610d446e8f570262201c05a80b9126a444c8294e51a88a23342bb8e51160a112c72d85950f9151162bc86491199394645e87f7119a32b42bd81cd0fb12d2e3bd90830e6a474a39bc0ed16961a3c34687371ca1510e2e28e9e8b571dec2d581a124e533863bc8ce0a83b0c845ad9131283951063bb864f1c1e432e86586aca87f1dc43b7839921ad417e3b880d520bd4a1670981bf250923ce3b888f2a87b12d42c6543b87324b1aa1cc5850f621ed429e8420a86f18046105435834204b27adce031c261ddc35e4f439e863d6a4d5c7c30f7e2d8421684350e5a0c7c32b8dbf13ae34a44d553c987d24f226f8cdf10a6150ce04f80f0a8630f7c1ec819b1ff550be21a83d9248536c66d88aaea85b1cb423d5243888a490aa15cdc7240a0daa37ccacd15ae1be4568542993862afaa13c43f151d50962bb89c2a8472fdc54754218c2e16f42d8541f98de2dac03e9036a4eb3a6493a89aea83b06842d654158f965052a0dc89910f22d847249392a81f16cc2d681a1281d4ec687693b107b5504e2dc94130b09506686a8a97195e29b2a09d41318dd505e925806298df16e43bc8c6ea82b16e43bc8e3f22221adc2c2941318df31bc60154138b72503ca08c07d03422dac884540fa06e16228f8cc0323e216ca041c705010550362e18d2aa7630c9c9d8540b83ea1c0c7a144cb898e132c5844105861e23d447f8b1710ae21cc4fd8249020a0cda784c3fb1e11460694088f685d3117c23082e9230150263b984a0a80f0d745694b2395e22b9c5918aeca80b3fdc97e8062a80708bc181826aa803093c35651419fee450403153ff9812349c0f786fd17aa18f46ba8cb7255e0cb420188cd0ff2391c75653fd8f6214ec31b53fb8b6203d401b53f9863e0d3c83980d5056a018a9fbc7770c9e1acc2b18f7c9ff30fec21f8c83053a3fe44ac53f5870e10fc9a2853083bf077c3b887730ac61aa43a586d527e73b7400653f18c9e200a9f7c18303020d9a63dc7cf18f54fb622680ef25c54fae1bd8a3ca7d3083433e51d3801e474a9f3c6b51ea14f9637f87010ff1249e007800b001a249a9f1ca45072e28aa768ced11ae54f860d68462a7bf0bd410f8edb08c52f064668bc106c94f76327914aa7b71dbc8b853d9893a137a119cabd1572321c5594037801600da0eec1dd04654f5e111824aa7ab18f47b853d386ee29b29e8c2a705154f3e105839f06991bde37b82f10eb94f3641f81f8a7972d248e753c987ce2c9a7bec64f1ef94f1e359864f24e54f1632b86b71dcd4a9638992a51d1124e63da89390f612ee65578ab9153a2ee455a4eb9828a3ae28e6c9f1130227b2487c90f14cd30b65708c2d15d1363e5658a3f14e20e3c6c74af9a39a2be45374fa395d229a47d18a7ea7870ddc1c18a26a44f08241325065840a4192487d227121d4f065358a6d120229c29dfca7514fa47cc53c50119e2617aa663ccc7119924ce794901121491cbe321872f0de624cc5dc53bd8c6617140c953bb808a04925c4d2f717122dca9dcc655040619f249ccd9d12714ede7af87b4a76b2b845388f9714b1373e6e7914ca2fb45f457952f9a36a2f543fb93b5239236345ae92f8a76b2bcc577907515c14ece3788027804e1e02585c6591616003a9d8c3251a990c06205830108fd351e0d98d46a75f08bc6f65387a1e20f629bfc7930162261439052f1870a289295cc5c718294a7e78c86e9243b3c6433886eca223171c7c3489586ce225489750eb930a16127d5d2f10f6a26147d5858ca0bb02d40865015986613343b38d7098671334111837f01d630cc65e4ee78e9641726a4c4df24e530ee5b28e2d041e018425c49378f3618843cf44198eee3fbc310879a879b1d2c37642d7807600e403b93790d56195c3a840dfa35e106416b86590cb6195c06f814d03460f3206fc937235e0b5c327865b0ee6106430786110fa21edc02288e101fa30ec0a7937f001602cc5ee80de9877196c32c8934964b2d4c7734937a35e0b5c32b9110879b01ec03a83271ead0b5e20c8613079a352420c91af21821ddc30882d70d6624dc91542d78c222c94939929f0c2230ec16b4ef5846648726a4cd4908312fce21f8a9a96ab15842b286a6879b46bc99091af0eee2d5437083cd029a01d45f99110879b1d348d787770dc21dd477a87cb0f6a43b41e685070bdd2d568d79321235e4ae435986b7266243ac20c87772222405449bcf9d0e960a1437685e70a262d5449b50158c2645cc005907b1d6e40147a58eab002e1cb47bb9014a6e329b45358d3b14b9) (ReplayFast.packedGroup 6 0x10d483d88dd081242c41db80231d5224647a58781127a2f54604818f210600ec01a80190e6e40148a386391d2a195c47583d9051632dc6ba828f02d64abc7e24737831e420c006800f001600ec6fa86ab1d6e10d483d88dd081242c40118ea90f0224ec62881510ede1dec58983d92236282c39b828b16b20a9c9ed86c09417063c841800d001e002c01d8df50d5642c475b8151004609fc5bf8a0b02a6407402f80eb2216414a5bfc27f108a051c2f386e51cd21b0246ec00f001a002c46e84451697003c005800d11ba008c754878112762c5c0c7908302a23aac3e087c30e5a17f486f911b16963adc1c083171672414c36c89349697003c005800d11ba05440124919923241ec5a59035124d2d2e48c907b169631d497d4b4b82a23aac0118ea920923adc6fe893d18122f7c8e946478c8e249a48cc18f21060034007800b007637d422b843f1232195c5a592fb0e262fdc396903b1afa1b9c229911b0ee22fb446d92a516fe45dc8254b4b8cc2063c841800b1bea0034007802302a200ec5fb872d0d821aaa48cc92711df2fdc323c73123a5131e07287d8831f008c75481511d56191c83d83930f1224ec58b8943168e0034007800b006a00640158223087e43941b587d50ed20c6c622854d0f821a340c78745160a131c3ec47f58702088c70e4647801a003c005893500463aa40a88eab0f0224ec58b8943168e003c006800b006a00640158381044615343238769061e0c5c18d831919b23adc46e87450616414c3fa80091a2a1134073836a8feb191c0118ea902a23aac111878112862d1c3b4868d098f131c48c464780463aa40a88eab0f02250c5a3893b044615341c087f5162e24f4007800d001600d400c802b119a482c7ed86470c8a112c4778d15169600222a6cc370e8615343474b4ba236054475580231d521e0449d8b1704460e041b480e320a616ec6a848ef9fb63dac74b8d148feb1fd4011868511de1efc5a5877c91df008c75481511d561e044a18b470ed61d9c66c87bd24151fd63b380231d520544755878112862d1c007800d001600d400c87f522363a5c2bd857911de182c2c991ac91df008c005800d001e1fd488d85790af63aa40a88eab0f023a5c4a18b470ece00d400c87c31232133465c868d031a38c23fac00d001e002c477404192762c5c111838112862d1c345876906d20d940c686450d1e3c746288be31a2e03ac0768f6516420104785430985620c2239bc00f001a002c75b90b11eae054c02e84131bc9054639b907b087e054216bc5770c0237442cd849509fd05463fa892705ae3d2c6bb8c0100463aa439b907b001a003c005803b006a00640158df50f821f0c39685fd19fe3adc00b8d070e6a1dbc841903b2236114c5f6815111b635068fb92b699ff0e2414e47f58fea30a646991d28feb1cdc21f907a85af1cdc16b908323a63fac83d42d78e6e114c83d843f001e0034005801705ae1ad43fa8c2911a6249a614c00f001a002c229907b087e00ec6fa86571afa40ec3b8911b17da236c5bf909922ee17f48fe893496ff1c6498947f5985241ea16bd07b001a003c005803b1bea1aac16b872d0ea21dc43bd8b010f7e446c46e85fd0c021fd442288da91df16dc6a04737a3a623bc88d800f001a002c5bf90830ef6341c5ec800f001a002c39b4b7f91de446c007800d001630842fe8737a3ba16dc49a45ff8bfe15dc64684cd1a26180c39b48ef8b22008c754800d001e002c01d8df5123223bc5bf88db1aee24f44a18bd51a5e3dec7a58cff0bfa182c304922b0d6a193c35586ad0e5a1dc4a1f87c116223adc21a88dd247a3942915cbd508ae08ec0118ea91eee1ea4007800d001623ac00b8c8702d600d40158bef160a2fa446b88630bee014c2b68f0499ff008c754800b001a003c46d803b006a00ac6fa87bf0f8633fc39682cf086a249c74a86ab1afa1ad43b8801711d63ddc6868d971f4e321c3d488dd160a05ac96588d70a3617da7bdc00f001a002c63d89349aef008c3c08ea899ff22748e94b7f8c0215dc0118ea9001a003c005803b006a00640158df50f0224f449d8c5111c62fb43df901d031a1cb416786ab160a1ad41af88ea91df246484180231d52003c006800b0f02250c49d8b4718a2474c74b84cd006a0064015873518421fac267860b0e6d008e005800d001e23bc011907b087e0034005800f002e1ddc5d0908291df005c683802311dd23c66bb868e8047513c3e888f12236008c70987a120a60e9c1ce8eab1d6e1e643bb9083289a2462011c8f12236513c006800b001e005c01d80231f1e341c5bf8eb7074e0ea475590531232513484193c72456411c46d932b12f24dfa011c8f10fa20034005800f00461ddc470908311e2446c006800b001e005c67f943711b63eac9978f7a99ff420c478911b001a002c0078cff002d513e006800f0016170c49a4cffa35e50dc50548f18b7a003c3bc800b001a00ec67f85af0bfa23c29fac30f27e951361118373061e03ac80a8cd113f53c2621f8371061e3c22a25c1f51e85511e06881bb024d3cf670987d11db20e743d049498b220034007800b007637d44a486ab0ef92526853867312913546006800f001600ec67f911b22ea477484185fd1842474a1afc0ed06be3cf2406c05d04fe43320e5c00f001600341bb911b0efe1df4396803b1bea)))) (q (q (ReplayFast.packedGroup 6 0x15c03c853d0b0a170c02b80790a7a34941cc8f690a6e19641a780cd069a07fc25091310086500c26c800b0e421b0c0be84c3091607a405a851b08ae1bbc11d87750d4a1a8476e826b0dda0b9c825845117f204c40b78a1d13c22bc451e8ad5159203ac3008577203a411c7d388d10e761f8c46288c31dc105be3428781127a250c49d8945181234bc6288c0502de166c4e48a0515822b2c54f8a31158e2afc643866d07062fbc3b285f511da13ac5f481110d3320d40d7459b8b361d748238ad28b371ef46f494250b3505be49d89431a5e1f045fd816f0e761d94045869915822fb45664699962e2e543b387690c821a644e48a3100da0e0c425822906c91a666288bed1386167a0b7c93b18a224f44cd8a1915ba2b4c4ee835f158d01e61cc8dbd1fee505a02bc3990ee61dc4190832300ae4de40b7904900f212d429e87292282034c1a28b7e80f3412402b816f1a4a1c8202bc07920921ad429e84bb0e4241fc03780570d32034c02192d080f31ad419183210ee21dcc63080610a6e163406983450086412439082632812482403bc07900ee002a131c6b50e420e6434f869704c60c0c82b4c618d6a0c8c18f832107323fdc63087211b3a1c946a69141060a034c02192d10d3e50246388c7b0a3131c68d387cf090131867fb86b706460c841cc805701aa034c58a806300860c149688219045e1a7c01c895f2812143c00585850b6e0c7c0db847f086a30a43c0893b162e31844e48a05130e2b2c53c8ac700e22afa630cbed1386428c53d4c2995aa2a1456481b18c0234320b7c057068a0c843b880d5162a034c066865707324de45bf816f03612e2636a86a696ff14f40d8c063008631820b7c7710cae3b9c030853720ae1284351804304d1015e32b816f16f61dc4773805721b206c25bdd0d91b8506c61cc90d124061caa02bc16f0732195c3898b1500ae1c64638835525ea4c0c9fc83231a9a412c2c68497243a1ab43a4824f1e4a06c40bd819b08fd05be1cc8b7b02de2dfc58a80570e320d540bd93f904ba11fc0cd845496f71ad41cc90d10e9608bc5bd865700ae1c6497a86b11c9a16320b7c1b70732002c3a48b7f162a015c9a88c7102de4c0c5fc83231a9a143c6a54b7f8d6a0e648688b7ba1b21caa5acc1410bdd2d2e75d91a316092d263e7842109050d7e6cb85770c022fb480e88eb06be2c12505cbd5160a1f8c593891d0e1a3f5c3a387a71293149c6b942a5854a0c1a24dc49b002a018429e90c8926b0c5c53c492d8c2e002a493cb171a1a16546a94919977a354a449cb7b032d1fd6668901c81af357c5a487f480331dc435c894f074229741b7830d0ee634ac54d80d7151a0064539924312323a1200cc327064a006474f8a8a81af1dc44a783a10d7234ac54d80d7182a28ac1b78a9701d6249c1938325112600642188ef3092e094463b492794ba0c343b98a73272621dc48ccbd518222e2206bc771129e0e8452e8c1501ae24642188a8d08f6224e4499047151d24663b8909d0b66185c5ad4893864a0c9c00c8e9f01bd035e19587710ee63fbc35b889307561a9c39687c108f60c9c00c87bf0bfa486c5469047284e037c955858900ba035a477c02f006227ea475c7bf059e1f0a46ec6b70049236e30b80f8908b0e7485e47518c0234b44d547378eae1192323c5bd1a5510965f68a6285170e745d541cb8a7a16120c7c4bb0b1505461a78a1f22f500ae3e5802a80772fb45694037956250dc55c40358b0a162429e86ae805710543da401980f201dc03a8022802f10943d9400f9bd62aca005c18f2106054475580231d520034007800b006a006401589191e961e04600801708ae0e4c21f8bf7053a1f0c5a5872d1d6e17f486f911b0c02236c01b892708a6350201bc8ef002f008c75489191e961e0449e8c0902a23aac00b8037124e00ec7c992fb0396063c841864f23d9072e0c7908300463aa43bd8e508077191c01bc1cb0f7e17f4145803b006e446a01dc017001a002c007818f2106195c14590051bea00ec35681cb0f7e17f4195904711b624d42f486d5016240442a7c5c50b090a2e0e587bf0bfa1f0421a88dd20f6063c841800f001a002c3b8877b2236411c91e88da8397063c841865702a23aac0118ea9002e0e3448c8f4b0f0224ec6288b17127a30445ea8c09001a003c005803b006a00640158df50e5a35f481d911b27da0c3c402828b03963f6467b81f510920cdc59387f91d4a2c1440c854f1b4a02fa0e5c151002e0cac396818f2106195c006800f001600ec6be877111ba008c75487811bea40ec14587c3086a369c4a8830f223641ec49e92fb0396233449a85771292236c340871525950a2e0118ea90f0224ec58b81511d560e34187880522364fb449e800f001a002c01a801900561ef42a892e3160a03b42ca88cd1d16072a00bc8dd0046063c8418151001a003c005803b1bea005c3e087c30e5a17f435590df22362fb446d828b124e1cdc74a90048e6f2114a2486c0851730a400bd07b11ba3adc204800f2162063c841800d001610d4145872d0f7e17f400b877b07b2446c82388db125a1d4200bc28b001e2374858875112c624647a580231d521e044a18d2f05161cb40a88eab001a003c00588dd002e3bf41c083b7127a2f5401a801911d63ddc64387a91ea605ac2938fc48517002c75b800d001e) (q (ReplayFast.packedGroup 6 0xdc44f34ef18b861de43079391174e3bc2952c5fd09864422935cff30b8649aa753cea70cd9356e3b98d5b23f949ae7f98d99240e48f6140923ba5d64caa903c5c707563fba8e9c3ab0b923fba859cb7921653fce7f980df20d72a2c53b927b16013fce3e887b7235d33e658683fb24d633e27abc77306423d5a61cd1d3235e1ddc06f8c390f9617245be879d17460ea449c4f07a486234a6ccc77720d530e63e591d31872037c7cd8d989873474c8d7877701be481c7f987cd0dde36743da8c391b320f8c2108b530bde3c1c0988775227a17f453b86390f6e29242228d9f110a23e443c8b510f9219a40fa8e8ea4573c1c3ba52098eea07645b251fd8cb2196c03a51f780be367495951ed8cb61dd28eec4db13a5474e7d587cb1b0146b60bc82b3069610a27d5c7cb164b037c87587b50b8e43b45928faaa34f1f2c8744fb794ba0c3c7db51a39fd62b3a16fc2df046d3ede5228fb715293fe618783851ff13066187843f183146561c28b0f07f6502c4a9518f8fa237e28b0c1b70c2e18c2892d16108e644928bdc12b153545767378e8f07f6512a8a2c8d32465450644b8e149f071c2c1fe8f82a24f449c51592f1144d449e893838b070e2912893ca5d0722290288dca27004a28a286fc7cb0f6a05dc865d1270c61430e3bc8646a17b073465650bb8d7242c632a9144a14749ac9a18a5ca1431ae49c8804320dd426609f847d07b6067c2d750838ef21ae43234f57864644c47ab4e578b86395c3ce4c338c0229325cec76b0ece15dc5508a4d146630cc56744e990f62d1c5f18877181218ec1118cbd03ea2e742748b92a0f72a045298d1d1471415e547843914f5414e5298a47231e292a825c0b300e94036559863d156d40165618601159d22064408acc9a3f180468f48c18a9609c443088c100da181c83640298052248a7c5c05f21413dee25a86809eef50dc5264f6994aa290c58d8a528da72aa455386d311a53d5e86586a69ca30c847284f4b873e4652792c41f1f593c2e2af90509deb1cb45964d1d81d60dfc68e8c629de7193c1d0820b27ce09b4158820b1f153b8626d93dc9dbb005432a934e98cf1ae46334ed786420c8c03a4eb7a502234a755c64f1c5a510461d84d923ad3aa61d185c918253a9624b944090a70e4417a83eb0872214c4524e958ef24112728c31f0646432424c80749c6705d4708c48309120b541834dfd8d6e4e42193c32700e937d6828855f0dcd37ae3288ee912c638b419384b500e903060878111012e03023f6c5630d5a38448eb87ec9bcb42d476e49a193421e9a6e1c63b0c8208a26c2cbed158d35f652e8d3114c535de4e18d5d151d12a63ec84a9164d354618f83de9a9b1b9c2af86ea848b0bd41224b558ef213745aa91088f231adc3c890610b8646bc2e48591100242ea6a5caa9155a2a8c1ae8aa49a8f0f7c1ec819b08a535062e191190b123a7c683c0cb00e92cf62808b3d00e91d1614392d8888f1d1422387c0994319147194c7b9dae2a12172c00b046243ec3a582e498e3185c8064c298cb2136c5c4d21b0c2a16ae8ba85ab24352dfe0ca862e966b19f433d820d161712dc031495f81aa16221afc77b0c9e4fc4694835e92b71cc451c47299dea002a351cb5524e505be35a816e86bf50741af44778cae14dc85c8b8884d31ddc131c7d11789046608c86b71c25046601c805720921bbc08c4125922e263a08cc3e315763e8455e403987320494062803900ea0c8488040398072049402b90490b3639a49c68657093a04641a28263166a1ddc37682691dba48ec1428b0a84d3069c63842638cae1a843ba41198072136409290490b3639a41cc81190e5a1d2c34b86a3001609a413281b3023e0c14395853b1c021efa08cc39918c200e4092865708ee1aa41a6849d09b2005432b904907320c7c376895b1a961ca41318303023111de01c849d002a08bc650831f1a9500e609280c500ae41242cd8e69271a195c1cc84770e9230a463086b1045a00e42879409069911de09280c500ae41242cd8e69271a195c1cc8b7f1852318435386b10d6e08bc116803908ee002c4af845118e32af450089c513062ae455d8ab114ee01c43c04c618ee20d32614c2b503fe1cac03a853709412dfe09280c500ae41242cd8e69271a195c1cc872d0daa1d2c0058b7f0ee212841a681ff00e92dfe32b839916fe0d34a04920896ff06cc32b83991a8a0974a004b7b88a20f6234fc7490e96002a092c1bf073241242cd91410a6e0d5486892f500ae195c34f830304ba093c12d86a90ac6049439686d70016067c0cc83dd25051a7e1cc847f26061a7c1a74729a1860b6c352c45100151a7e21a8657063e430c9b6469b95ae1804565459b80be017420e80cf22ba1caa23bc22f04ae351c005435f8ef60c8489885b284d70e0c51d4253834636120b7c64f21ad015e824805680ef1cc4578405780ae01e429e82531a4a14dc1cc86ef00ee0f8c204826b045a07fc32d835103ce1c8436b90b324761dd43bd816e84d701dc20483e300ae01e429e8d250a6e01d432c84a116f644c4069834b008609ac377923b02dd09ae1cc87770d6e11dc5e2416f98521e0449e893b17aa31443d489a3144227945798ae115ae2b2c7bf8fb306bd01de02b80790a7a14dc1cc834f069a03340ff80750cb212840b7869b0ee901d603a807682df) (ReplayFast.packedGroup 6 0x4d5c65e8e6886472bcc5658ae9286e2b5a16ac735200905163e880c989120b5424140b39b0a2b4a013c73508f5003638984330e2e39a437780db001a02cc0139247064645fc2d286af1bca002c15d80c914de2bd44f0899f143a2a145738ac9155628f466e8735099a254c62a8cd71f4e133c3478b810fd62d2c0e884c68193009c06d87130d5e39a4219800d0646491c2d2804303c61bbc0648075028a032c2f5858d0bfa19e4194836f26d63642194cc211f45032638b802722fe379400586af0e2639a421980db001a0c8c05992470b4a078c377832903b20322194c65106521dd2064c0430192317c1d88303221903261868ea11b961e047d1893d128630446978735019249c44cc89b90082290a357c433004e0c8c05980db001a194435780750efa276a357c77d1a5116963778af315e22a0c3c0893d17aa1f6c66e87a9152e29b41f181bd20be3ae44ed8074804f036c38984331cd21bbc2d2802715e62bc454186af14da321466e46af870229541be8383152e166c51d402781b6003421986af001a1c4c2198e69156a271439a8c8522c629dc37787a70e6a3ca44c48527004d262639a81570dde260c4c48a0f9c0a26624c4cb270f02250c697875b12da1efc73187c08d5f2a147108ae68b4b169455c40b39cd244f430780b30bd6144c33ac14500e916960068ab50e26036c21985cd1cd2055c3778abb14ee2af44c18a010f061cd449e8f5317aa1e9c794916e865302cc06d800d0ef902ce06d800d03c61c5c21987150c1e17ac3578f6f0165077e100925a819300945208bb514d102ce00a8edd216247ba006c4330ca202cc06481df0a221b7436a8329001a16943bd89db275e47ba2d2c00d046200547be877103ce19d426f86aa8653077c38b90b483bf02cc32881df22fe4fca0efc283079903260598e690ca245fc0648b5913120032064c71722fe39a492380b3002a194485a86dd0daa003411880c90b0a497480885b70b4a3df435587710cea079a064c651214e19e40ef81e681671c5c2198e690ca20324923917f064601d40a280cb0bde17ac2c68f6f216a429c6a48d230ee202ca191c513096a4bba064c0c900ea14042fe84330651032638b917f1cd205142f585ef0daa1c4c21987150ca2032483f867523de49bc7cd40c9828a17ac309800b0c1e17f41918771141e032405980fd22162d82507c01309be1aac11791ee8647002c3ba93af064647ba06dc7171cd2194406d8011002605142f5917f1a82183c30991af0eee1acc6a440db8e2e194406d80750a02144c8b98d41235e1ddc359912d0799036e7348a0f01b62fc48d78cbd81aa0a025f8c3210ca22d7a507c7170e2a19443578281235e1ddc35981df0ee9262687d83cc81b71c5c73485ef0bd645fc85a86d50bfa183c0058989235e491c06d82809313005411893f681b745fc21980db2656475c7079260886710cc73481470bde17f428986dd064e2fc41f04327864a0c9a4c2d12b228d0b5616a82ac81df0e044a1893b00822d1c58b8c5121a632f407787670ed23dac50788051a2901be02b93e680772ae42e3932514da01bc54b803b15a628644ee899b0b1202d47848af30f9643aa01dc06f13124c942e3803b152e10fc6c28a6d143227744cd8779188a3cec2fe8af30b5a2dac2aa87cb0c5901be7018e130ef22b1c4c2898909462aa401d8ae51c322b4c05890a70dde2b74390806f0e5a425a70cc779158e4c94536898513120c3c01d8ae50b8e15dc70c863b15ba1ae40228ceb8ef20ea46754e1995522b943bc8ac7099a1dbc74d88cd0e5a488c48188fb197a1ae452a498593124c94536830f155200ec57287cd0c6a376c4c28ac715d6488c5698577267533ae0df88e1286a4a124c4c5c70b0923ee78c88fa80df02c4037904e91f701bc82786e490d70c3c31d837319d517069a28fbe8077170401d8a6d074617247548fef008a262455c403b80761f4401d8ab91fe62a5c2e38a1913ba266c2c480b51e1100ee2e08e1911f62b74741836f07560e8c4cd89dd1432435454b8a6d061e29540fa886b15e62b1c9268b2500753a0e3bb8c5a9c331ddc6ef8ab89bfb0c3c0fa8e8291f71ddc5be93630d66193c2e388fb18373aac70c87ec8dc31ddc60d40f381e644522e0c6e11572170462446e18dc237f42e083a918263d6c55c4c35986a0cca370ca97232617043bb8dfd0f3e493499091d50dc244c48c451d5a3fa1a4c0799174a32729b454b837121aa0c3c2e08777143227744cd83ab14aa464c32791fd15ba03cc0fa85b310d61a4c6958af2a3272a5c1d585c10eee493490984db2313311c2d6486b853a0fec4354ff38f962bca79dcea31e113bc635e89af9fe630e4390932d135d279e68792a5174926be7f989af07560e8491e49af935e3fcc2e1828126561e843cf87712372454405489e72496462494e84b100e9279e7f98ef1265630e493587d10bda128c84f830f13ce3c642f485fd01ff03fc3e149e7a36a360c5778ae115e64754574889d1882164c79d49af987249ac7f98721265602c477885ed094646d44d78ae123aa2ba484b8d4a935f30e43908ff3265602c414091b922a2053405489af0db20e841a592c720e2464c2588611008601d462f800a935f3fcc2e18c390e424cac058828124d646d41f180b522a23cf4778909f0f520c3c4a989af19ae))) (q (q (ReplayFast.packedGroup 6 0x9c5418751073a0e841b78a87043e1acc32792431982360438b88f09b031d441b783a1073a009c543821f0c9e1acc6608d290cfe12dc2e1895f00c534a62e183490cf2163a660c67d041a08146a042ef807a193c3bb8cc304322de469a421f948629cc54182f514521d3c4bb89f5137229f484890c512a625544ac88f910a234bc3f393151ae63d142a48cc124860bbc6948f15164e00f4582821f198534a62b68a74998310f40d484628ea3009c53a8a8314521d3c3bb897713ea26e42e18f8f1b32304c3ce924314e6131c52187cb05ea00f454390910f8234a439c873b12a625544ac88511a5e1f9c8038d7308c63ebc2b6911e8e9f29dc4bb89f513721d3c3e587d1150e29cc3a88a5b1e12288e05a82808ea3009c53b85c30ea231241af802714ee1d443a787d124861f2c54188d31502195c831847b0e5a23ea412c9df00e91d4653c874f0fa229cc0138a770b863664521837915060bd492187cb150e1ddc4bb89f514ea4c945149205007a1d442c4932b016a128c08688251046312c44c8e5d1f5e0bbc2b68eac8e9f009c53b85c315061ddc3cc8b7d0f3a29d435b836f14861d3c9928f8f145229cc01e8c0b240a33042c780b501aa395c0868197150e20942b4909114453306251803d12be16240cb80b50ad233040864c0b8b863e3c831895f032e21be29c85548e9f009c53b85c30eee1e6435b8a430f3a0dbc5be8a7d1506296c84a909318163dbc83180b509460cdc3a7886f16762f7c72c8a810e0640d45434c0b94f229dc2e1802716fa29f452d87770f321adc849909514861e741b78a8318162a1c6c08a7b0aee203c54090350f6a29cc92183e3267d302e53c802714ee170c3bb87990d6e290c3ce836f16fa29f453a8a8312ee27d44dc9091232a3d0c539840102d63d6c5149205007a259410f8edd0a56149c6058e589dbb2c9c756901d1f4e2364582887f1fa139e62e387e491e3234c54048458b922e8a3a7c5bd1486296c5399195150e1f2c3a78a810f6a364c7f390df162911d6261868e804f29dc54180271cf229fc76e8a431506088c23a8ef114ea170c4228f91265e29e439a8a7b173a133430088f09cf329fc76e8a431506296c7f58a731de228a439a8373212a088c23a897713ea26e42e187d114ea513401e8a791c7e16148b0932f096a31bc07c8a7b01c202544fd896510ee21ec0f58ca117c62d1c3ec87c104961a3c9308beb1cf13bc676e85c7008a33ac7014027804e29fa76ecedd074e3d5276ecedd14fe2a0c3e880269b8b16e46e24edd88ea1ae42e187a09d73194c03a4eb38b124834995447594fe438c5438a7f15061cd453b84751d571f2c2e194389d37171c3cf46878ed21a1c1b44e998aea01f42ab90ac9d2b05e458a4e838ada13da70cced706a51f8628480948e0f3f5c4f587e087ef1c1c1fb81f71e7d36562218d949c0b1cec6f2c4410f81373e1c4878317ae2c3a694d0910f4d348e2558a7489533a2c334866703de12a224fc693093d34867348b34981f16dc607860f211a476a4c8ccdd1322477a682c0571ea133e62c480d11d3e258488c93b9018d32f60d09122991b17142c48c859d3e031a2aac5750aaa18542d64c5f99da17443d34c1986f24f7a5f8c02f26d10ba61c882e88b830dc42e0410586fe041244ac30f112916962c885a4976b0dc460c4b598656373a5a5cef103c5276e00a90ba86533414193415386420ca2066d0c1187101d606680748287050c03a4149829201d2061c0c300e9031e0638074818b031403a414f829e01d2055c0ab00e902a60548074812b025403a40138026054a0aac01302a90046008815281f3004407c49cb95e6296454d88a51559236e51f8a59180e2ab23f5cf6f02ea432a065c7eb0e262ba438b8e6911b616dc7b78e9f006a032c0bc80750e8a459246dc71315791fae3898ae90e2600343f54019801a1e5400c80368fd72b5c5659335208d1e5e39a84b997ee1fac5474037956a00dc5574177864e258a00cc1770d7216f43ca871317a64e443bc80b30e2a1bbc32884b90cfe07a455e938912c60c3467c8018897316f43bc84b90026125c84e88db0b651e560bb86b90f2a4e44a0947959cd2491c059800d1cd21c5438986ef13960c8c3ca8a63158e2a3421f82d48f2b35543008d7714c91876532802514f5121e01d8a3a82ef05dc3ca8e690e2a272c55a89cb1d661f020bbc17713b610d43ca80b31cd21f440de92810e2e1c5432890f11b9a121471683071f6a0b448f586ec82ef1e54059800d0e2e39a438a871302ee43c40de87d11c221e5c4c44177886a1f440bb81bd1c220f243cb830700fe4a3c7c541778fa205dc30e84870f2e449431b85570c611876183807f00f615d431b8f810b7a18724edc7951cd21c544e5c7d10b8626260de8d208f2b1c4c377800d01664e2c357924321aa10d42e594270e6a10fc3ca87eba08e2a323cac7171d9a37346a046af9d0e4e9c357899b13ba2864572803b14da295489382230b811abe9c482d59aba03843e185fd0f82300c16a40fb94ca3a6453d40af815e03ea2d2d2790b3a32349b244c7939628ac1bf8a44865308140f341459a52275c03a40b3828a1944194800d1d2a02cca138d550c02439a219c62f0f2a18ca059c0b317422a4c8028c44828b1944194831f26ee1c548388e69073a2f7496f81448653) (ReplayFast.packedGroup 6 0x2c4208dd18f007604042de87790b22045c16a82dd0f961e743c58f8906de475408d8417004e4254921851914ba29044da89f105ea3a1444187b507c625a41df889910f24e4c7ed8b010c4b2feca19451991ba009a20bc7cb0b7a1ec47d5938d25da484c26d921b1bae128430a851882371f2c2de87791ede046c31b886f20c50b7608b82d5231e0b7435b909f061e16f43bc917b06e210fc742918f022e0b5416e86b722f6105c21f909f06e200ec2de877917aa3f3c84e85b10986016c07080f5195e21ec43c8b4711a64a6c77492f30cba135c005828524ce1bb4377872d161a30b220bc2d5231e0b7435b8c31022e0b548c782dd0d6e427c2de803b0ef2490c8bd8371189a1c0c56c93330f810b7608b82dd014b009c8f3802501490b7616a81170d7a16f48ea804500761de461d84170f3a2dac07a8a0315222a245228a5d0e0607d41b987291e86484c89183e31dd2136c63f8fe11d26183c31282dd22d204bc1ee81710331280e2de9213188e31fa20bc36f0b7a045c16a86bd23aa30ec01d8779082e46d46b68a030e5210fc6268e8c8e5327e44bd89bd148a29747378a9503ea0c3c19e8bdf1b023d0a20bc5bd0ef2484c77484db243645d42fe86170e52045489182dd1f3a4874801841698772a6c90984db188e486a16ac1170b7a1de45e986470f3e4e4416a8c3b17e6485c23a8ef8987716f408b8bd30ef2191c3cf803b27220b5461d8d6d06de30ec1ae8a031bf229a47ac84751d1937e661d830f189a45ec4fc897b137a291423a81f522ba2a547a18d27067a36062018c0912423a145e4875b0dea112c7984c4d861e31326b6c36f0ef2299c5488ae125b6313621f8eff161930ee8da8475242e1c0c599ca911fd62b6223acc290857195c90942d586de00ec3bc8027212a490c8f38eff25ee1c0c2154117807616f43bc8c1505aa11d43278b8909ba26dc59987790b7a1e7c3278c29171213746c3811701a2031c30b91190016080c11891d11a6a35a40134b3385aa1de42de803b182a11d43278c29241230ea357c17907b9045e2de87790b62045c21944758ef216f43238bd31ace11d4307931e88eb4e2c90b8deb1ada1abc2e594271e2e10fc9b38f011f6e240c2e78ec485ab1de42de8c15008a00ec59987cb0fa21e4c5b580e11b021acc99793890cc216f43bc82d50862392c522822306e60c3c23a42d5a42e313421f82d51ada376e74f81769b031acc9c5447586d2355443d85fd168e11d484e4d6da3c61bcc5718feb1529313601391e7004a47e48e04b6b989a16c2599c6b30ef216f43ce8df91ada16c42d991570c2a2dac2708015166618dc08d900327152cce2ba853b00c22cca6b6c7790b7a1e7408b8d6d0bfa18c26b6cdf90d6635526b3c027004a4e2263ec5f50ff1217e5628ac31496190c42f86f322b6473a607c3e307e20f640134bb98aee1f1a58ec7030fb52a8e08d93fc936f31f42ba424397722ada09ac37306fe289a07dce1b0fd9029684f877b14ce29b4520870313e226d44b983b71ace26fc97b87a9136e0fd46b68243212a11143e88df90f3a289c1b78e8514c230241db90631b0e2a8c2518f19016a1d9c320863f0cda303c07d85f3026a2c7407180a4848729b46b38a670e061ea41fa89b7137e427c3bd8a6f14c2290452f8e090e0627c44da8973127a250c0388c091a5e312c5328ead249214ac2b684c30cda1d9412184f09adb16dc5304d6792a630046b387810b7a29ba6b3c9531802359c7048a6e9acf25643f38bd5076e427c3bd8a6d148242546dc844514ba1f443ce836f1d0934ae0128a5c9547302433384a320c5280e5518a471512280c52f4d238aee180c074859c986f110c9d249b9830a4e5a48fc5f5123d24b63bd89b88d4718544964313817e0c4a079c77b22ea16b407a80f30d452ea63058fc683332ea40cc8010975302b40cc8012937316dc26e85ac900f02ec40348f1993a020c0fb866c8e8730dc3a18ffe9177405c0d741e38d6a078a448c377061e3f6a3a8c30f06ee100c45d8c968e9f10fc67f41858c0e0612196c63b18122f544668bf5065a1ea227dc18d0f85101e3e59060843f1724695402794ee009c27d86b30eee503410f8a5b150e101c539875114521d3c4bb89f51372224227dc40714e61d44514821f14b61d3c4bb89f5137213ec5438891a7ea2d846b38e4914f113ee01384fb0d6e22363bb940c89f729f43a8821f080e009c3bb9093075a13ec2e18ba889f7101c53987511452087c52d8a8709f6254c4bb89f5137235b453a48738f96395a27dc40714e6087c52d874f19062a1a203c7511452087c52d874f004e115c47887a30f9a03346ed8a830f6e29ec5408a75148600f41c58d2314fa424c5ef88f511fe227c42b8873049209341788a5b071625dc4fa89b9212a086c1998337017a02e42038889112222344158b21165e391c27d85dc9a47009c3bb8d2291e3009c3bb88f11a471acc5e8c5c317a123c6541802711e230d61d385c31fdd23c653e821f1486424c84a87511452087c52d838b150e1c0c3a7897713ea26e43d38c3512a6100420188f9104e19b4334833701723e346918c9c8ea3009c3bb8e0314e6009c9038a430b8e087c52d8a8305ea1d4454387cb16fa424c73d8bb48ea31d3c4bb89f513723fe210fd325043e2a0c3a8839d0f96418492188f0843f)) (q (ReplayFast.packedGroup 6 0x21a618f8b5f05021f3632c865b00e918d609992230eee1cc42e1879f06de2f44737895b05162bbc39c873b1d1e18d44ac87e7247a1f1c2f987cd0bea4e5c21f90a48f9b110c0d4912e8c6b1cc41458aef07f6488c3bb81330e5a2c348e486ef0eaa383c3278b3f098634d433e93a3094609440f48a53114a00f4434428ba4f604cc4469222826704cc911877724f6255c73787cd1bbe0a2c4ad84868517488c31a927b0266255c7378c390f8e1adc605873105162b143008ac50eee1f346ef869320f50a2e09989571cde49ec14592229817488c3bb863524f604cc61c87c70d661adc60549578c6a49ec0998c390f8e488c35986b70eee255c3988487181729540528693158e009c551c6011a392676653901c92af488c93d813318721f1c3598777014a2b14300869319a6009a349c5c30f961e749db87b51cae163c55190ec8c6b04cc61c87c724461acc2bb927b12ae302a145c5b90d6e1ddc31a828b281e48cc26d86932425255e398813318721f1c91186b324f615dc0528ac68f8f2b4c3988ad08e7f0ea462d4127818e049a0f9c57706ea0c3c3e341ed99a22ce2099d2230d6604cc390932d24f504ce91186b3236a1adc3bb813303da2bbc52981f314723d6c93d41f395d62b6c56881f314d607d41c5873b0e723d0c20184010e7e1e9c4a98ab718aa02943128ac48e7f17cc9cb8ab7014a2b14273c44d17d907ce7c785c324f507b62fc813324461acc35b87771ce21cc42438a5515a607b447a8b1718a22ae405281f3158e1ef468041f3890e170c0528f8f158e233c53641ed9f2629b44ce8f8e82db170c7c74133a4461acc35b84e70bf239bc91186b31ce21adc273863d236a30544ee899b1432121c5548a5515a61d0439f8c2d12a6255c47c8d2713c6416c0c28b1d03da07cc2538d15193a00241ff85f5035604cc05b816c985b28644cd89dd0f4e40b42fa85f3163a327260ad2230d661adc39884e79ce246d45758aef14a62b4454a87390e76139c3d3902d156e17d42f980a5272e365456244e795d62a9c4a98955129a23e462a8d2f113e35cc2b684e70cce19b40f98c150bea26e260ac63f0ece28544cb89d9030a4e5c3f18b0511863a2c27f81330bc5139e55384e7156e382c605c0a515892e8e2e1932d0f3d2e362de8779213a16cc30b9322967f1acc703455d967e4b5c2f585ef0aba002a59fc14d167d08ae03f822b236d2dae3989074963b06145f48fdf178524de49b8350940702fc001927693670c7c06f8281265617ac8c39255015124dea1e8ed68aab1554394c96101aa109c2c68679096a38622aac7290aaa23dc340834b0f7123de32a8eb88e5316342aac4b7256514663b98f7b1dad0b769c482d58aaa35f452e851914de29b4520877b05ba1554513938f13e226d47ac82d521ca1cb4747873b0e72195c3c38943128e2f8c3f3818500da210c52f803d114a401c66181fd043219844d942dd8a3229bc43f894705b918963008d008aab14645378a5d271e29042aa8b8d144e03ac53782d514ba3d644f88973136a14c4872836b0ed60c6c16682dd127631444718d97160a1f642628a5e8aab298c3bd851914de290452e938f05aa3d6451385550cae1dd452f830d0e5a27c44b989b5007a1e244a1893b128e2f8c6258b170fce1f544028fd1200e086481d84c309b613d427983270a92149452d8b0527920ba22aaca6f271e29044f889b514d61d0439f8a5f007a1e244a28c050f8645544054519875a4e2428c8a6314c216e460980a48a3329847ac8bed0b8629946098a6d12f23a3216ecafb14b90b567ac87c0832f082413340a585aa065c3e8811b0ef2418c7b782dd092e12ec02f8f61014e300c63794210bfa447405293c51791029683182dd092e3dbc08d82d50976017c7b080a718de065c3e88c030ef2418c24b87cb075a24dc34980a50b7a484a16ec11b1ede16f43bc909d0b66185c81b4197823616f43bc819705b9127e31b91530aa9065e6c387790b7a1e7471f82d50236418c24b8e4d283e413c02f91530a721adc349819708e61eec90980a4885f2bcc7f18aee85ab046c3bc82d51815105e76b8774831f16f43bc909d0b66185c81b9323031d0b562de811b0ef20b5416ed09d0b66185c81b8f6e85ab046c16a9063283e3dba16ac5bd05aa30a476b8f6f230e01d216ac5bd0b0a046c72684970a723b5c16a8615093e46a216ac5bd12be1de47c78c03268e3e0208dc5bd0236312408d8ef70b7a1de45d187cb0746463c01d82d50cc23054754915f008a105c0138c3105ba00645b5842f040a083497980630a1211ec39687351ce61ba452883eb04de4a2a217d18f023616f43bc8ba30f960b54754915f082e490c16e8019085e0e8c328834d0d023b5c8f58afd092e499c84e86150ea510be217820d1cbe0aa48f592ba882f3aa416e831f0ef2258a16ed22327550b5616e811b05aa463c545843f11ee0fa632b933085ab0b5416ec5bd0ef2046c5d187cb24d10b5608d8ef70b7a1de45d183a3231e2a2c35b804505aa0de452442d58d6e009c3e5803b0b7a1de416a91bd15c2370416e889885ab0b5417a8a59163a254c16ec87905b90b5692181010b220b541f583e913ca288416e88791132118c5fd896d202e3b6a16ecd5301c22daa16ac45f1132225c43c8bd511062c744f28a21062e354c6cf8fdb0c4a) (ReplayFast.packedGroup 6 0xfb65ea83f10f563374297849311060c4440a881b10561f7414b8ebf078611242eb813c83c7304418883f106722f543d5816919ba14bc00e8d790dc2124c46681e3071e02e44f08adf1f1a4af20f1c31117aa33744e386c318220fc419c8d790dc20cac0f1921915bd078e5ea83f10f5605a466e852f003a124c441831119ee35fa051c6e10926220c6088bd507e20c4466e87ab12023f4c29780a30bea078c6bc8339003a02d459387dd165e206c4308a03071e27846b68ac91f4e3aec5f641e38146220c5ea83f112023f4c3d58cdd0a5e124c2fa801f165e21846c085d710860c44466835b07d9028e5ea83f10f5633742978fd3092630440f18dc9003e028c1c683ee8147078c6e48bd519ba1c0c1f887ab1fa6240444180a290bb19448b841e3876e0cac3d18bd50dc23374377870307e21eac2978fd31202124c4418c110622267c56a913715be46ac32881e30cfa07a46bc833902d21f74597881b10c22f2a051c0a302be49046c081c720022172051c01f17aa337438183f10f5614bc7e989010926220c18887dd165e2dcc418884310c223340fd8d810146071c93e4dc997aa0fc43d58cdd0a5e3f4c4808493110630441888d7906720e3c00e81691aff1f74597881b10c2280a663cbd507e21eac2fa8cdd0a5e124c4418311198e35fa6c0c3f106220efc92082c7183d35fe5b988cc9adb3dbc55d4c5395721c0c559461f8c3e314a584c9e1133e2c22663c5d71c8e071c9204b73854244841f649b3874e253a370cc1107e20c4437085c31e6e26cc3e886e10b86220c5ea83f106de1e843ce876f16e611148ef826f19ba472437786eb0dce4cac9968f0a96e7170c3e8836f0f3a1e8435c804519d6331a4d9c6e10b8601ac6088bd507e20cac54b8cdd12021c0c3778a9515223a7c3288b73004a1ae433e90a3040226ca5b9c32b16e607a433e86b91a55331e195813506ea289262dc4451d7d2f2e1ba8a028f8b2cfc9a691708dc31f1437091af0eee0cac3e88bcb15661edc359864f17a6306a5e5cbd517951f160358a8a8dc301ac54587c518221b841b783a716e607a462d8ab30d66193c63b8b65002a3a9262dce1f16e51b865ea87c50fa21b845598bcba49e2ae23e2d24500d60cac1db8a8b156647bc2168779006d0d1e3cf858906de3722035cbd51906220c21c8bcb02be2c3429791df06223afc2498c1107e2316c00e8099165e1fe464e884310c220644158cc715722c3c0358d79070e02fa035c1c703f6320c0af832b076e08ec9268347183e01ac39d813d0ba61f12663cbd5161a320c297888308722f2c0af83111d7e124c1f88c1123be316c00e87f910322cbc4218c9d013202d46c380bf070e2dcc0e3835b03f60fb438189dd198e2b1a62dc33506720e141c3801f038e121c5978b0f18b5124e6b680b5143228042498a1d18222f541f88cdd12021bbc3818a15141a19446bf8b7303d24ce433e4d7f86ea27a42e385889adb28042498a1d00d2019c032804b008e01246088bd507e20c4419a833906de07a450c837306ea27b44f485c7240e38f41ae8a0d19ba1ae44a786ef0ede19f2249cc1107e20c4424980b524ad198e3818c7e892728042c684a306ee1e0c4a18c4b18850fb633183ec892312442494d658bea325a680c9d700e933961f58c96994f3e740054c81a3ea39542f74c7f8f022e5e5cb876498b7210c0fd4b438ee60c345a14c5782c6059c08842b3856605e40314c55829e17bc974855c98930d7456b4c3b91024014300940715ad30c651d8a97198a2b1a400c801155d30b63288e890e26254433d8df50dd53056193877493b312d40bb49b98b1216140688b151bb9045608a8c6e9367031c2c44957a89235021e4c1b70791157e37386eb0abe145249ccd7f0ea5223687591ae8c6b0094013442d8fa22f6a19fc7cb1d564cac9db893885df1f2c99587b51fce14f47b1428b8742253a074c0e901ca2c22099c075069d041e09992230eee041c0e78af3281a49ea0e7d27b24461ddc09981cf17a239ba0e7d2230eee04cc2e1879f039e3a3c140833f0f9a2d7a0e7c5c3020e121c1c383fb08ae2bac3a08a191336277491187770d0a0a2c11d90d527ea3c2414e85c1158e02f441381cf045231345c593e48517115c083813324461ddc3cf832b00760eb2083d2230eee04cc398828b15de041c93d8e9b240e171c1d48a53085a39bc8ca82ef1ce110b6911877702664d2474742ef820e04cc7098e6f0e620a2c5778a15132e276491187770e5a193c7548d351d1e086478b85c0820f49ec398895b05162bbc50a899713b2488c3bb813317a2170c737879f06de10b40838e8f240225643f3843f1e123594081912e820f10b491187310b860a2c57781070c72193c32c865b1ce201d46728c80820f04cc91187770e622f4473785c30f3e0e8452982f51e2e10b41b7895b05162bbc39686a904320bbc8da87a712a6256442888790fce330c1b5810708c50bbe398813324461ddc2e1879f0742294c5e88f17085a0dbc737895b05162bbc66093a30dde0bbc62b87a6885b04cc91187770e62170c3cf836f17a239bc1458aef0e721cec31a83a11e2e294c17a888d112e2f5421685fd12ae26e44d98c0b87fa3c9a4dcc15707fe1ea48e486ef0c9e2cd24d9ca15132e26e475649578e1217cc3d48ad113663632446c45f1b1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e544c08c2517bd0ca650c81d5022227c402480690096019c0238065272e0d8c49188f91ac22f7c50686b3065231da134c0df141104460ea8269143a04441a8835306de0e741f189f926c2226c69783a2822309a450e81d502220e8e50c8363820e2662088c82f13d202d404280871246208c1bf811084d309a4510804900d2012c033804700ca07549cb8089011628643798c7e84d30d8c13480b5010a021c3c08945128e30143f3811113d20e8c1a6839b042627e21d1c3e3083e4d844fc436386de0e4c1a6841f13f10ca62518c4284d309a44f48397065228847dd835313f20f8c5b9432984d227a41cb81d50f0a24f45ea804900d2012c033804700ca4e5c1a983e312022862134c4f707360d420eac089010a0d8c0ea832904d228741c08783128634bc5f18c4b0746092c10c86ab0986021404584f513f90e8e044808b0e5a1d8c50c43858112022c331432993f20ca421b8a1c86531ddc4fc836306520dbc1c8879f0b9227a2194ca190eee27e43c98213887e4ad20eac32914420224034806700ca012c023808b009228640ea93950e061d944f881d5124621441b9898083ab084c50c81d513e20d8c32b808901161ddc33e8a1d0dde0e3410bcb970f05084e50c89f106c6195c1098217143a0e343c183851286086469783a30d51085e50c81d5065228844f883630cae022404582170cfa1cb4377876112422f54586856393f22f445004385811202141c68970842f07541b186570cfa003423b86ec84270d8c32b821704261aa210bc1d506c6195c43642138cae0d8c896823b03b907564f8823b00d2019c032804b008e01240f48951070a4e54109821703b2075450c832914420d8c32b808901161c0c39b8a1d0eee1aa42b1872d0e961d7c011892312423d3437089f916f627d21c2c1e9065228844f88089010e1ecc4fc83fb070a119444c882719dd1ece50c89f1047625443d981e9065228841b186570112022c39b8a1d0eee38b459f8e2b03b21bbc35485630e5a1d2c011876112422f5437087a913ea0f8c5bd47b383d219e439b8a1d0eee195c11d87df163e30543d947df8cae1b9c375874920a11ece01289f48e6f0e34362c783171e3a02194c6c5141a195c1b187130652286c74487130cf64d2c29a92b2865308ec1b186c5141a195c389867b1d1227c46168951120a1b9c375874b0a6a0d6c00589f50c260ca48ff91768d8b40d44fc83790d8a28743bb903513f2286404480870e6e00ac4fa87930872118a3c9c3630cae0224042889911362144697824b1766266239bd03513f22864330823b0112022c8e68be310a2226c49193611dca1d92362ca190cc208ec044808b0d8a0e043c18943128e34bc5f187e70eca26648e686ef0e6e1eca362c6c50f9e27e2362ca190112022c1c9878316e6250c1f18d2f197e1d9227bc9f9086f0e4c04480870f06251c3f3843f08c50d8e1b1881506c60dbc27b86650f3a10dc3e889f1070a27e2332c5c3140110de7c7837913f10d8e5e58a1d14320124025806500ce01a4023882b272a08ec1b189f1239a213c4288c11124610dc51090c113f225d43a689f486c72f2c50e8a190092012c032806700d2011c41593950112021404583630432092c4288923080e1b145104363979628744fe8a190cae0214045836310aa214445b892309ea130c74983a38e5a26621b1cbcb143a2864024804b00ca019c034804710564e54044808504963a041b183a303d219941a943a394320e8c6b08923086e288422ec7cb0f6910de044808b0d890e8e18f89f513fa195c042808b09ea130c6b48e9286c728641f18363063e0d0c4fa83a31886128c7f48a0087470f8c45888b917aa1f9c1d189f9083e36dc51043a38112021c21b845c86c707a450c8089010a021c3328351073a0e8c3c989f913d21f7c45c88290fce043c1b1845c8fbf27f432b8089010a022c27a84c31d2641843968db5144119964fe865701120214043808b016a2ffc62184f50cca130c5008e93264a1cb44f4875f0fbe04425ffc0b5010a021c45c8829022220bc4f44bcb905608ec3bf86c096e71e0c5ff93609407195c26d86b10b5a32f42d9482f81a6280227bc82b0eee1dec50e8a0509ee27f239bc08707c6107c39b89f889ef0e0411d808501161e1c4a1894517c6312c60291cd09ee128c500858d010e02d4069903113d120ae35989fd1056286450e8657011202140458787128634bc5f18c4b1d0213dc0f484a31b461a02415c6b3102b0e0450e479b8f821efc0c886c70f362c14504904714091e6e4e6904713911b1e3048605157d175e5f582f689df19449f44493813a0e345d744499dae01e21f7c39909dd0fb6182806287871f2c3cd42978cfa078e10082091a8106262898326813b027437080a315e1027605189dd06b60624051832b17aa33741f887ab0a5e0274150801f092630441888ead02d249620c4c09d17aa337415083f10f5614bc00f8493198e31f204ec49301462f541f887ab19ba14bc6088311067200740f1866102d20624388809d1106233422286c723bd06265ea83111106316a04ecc1106220fc419c8bd50f5605a466e8d790926220c04e83ed052e3afc1e181890bae04f4417881907dd0fb604e81690a5e00743ee881b07dd078e608831107e20ce45ea87ab02d200746bc81e3013a0fb41f7c375017d) (q (ReplayFast.packedGroup 6 0x5740c3403385a211fa018c48905623842017d01d06b22fb2016c9c1006227844e2802d005e00cc3c08943128a312c60284f3094602042e289ad0b1a02d41c1810c810316144e2406b8c2a24b2018c9c113ba271403589d5010a26b490389b10b8e1ddc018802d005e380c4de808118263aa41b789b5198621344fd4081810227944ee8085135a271403589d50eee380c4de92071362021c4e84081810a26b44e2806b13aa1ddc70185c7010227243e5869321d6490c5f689cc810f465499289b4810b271404089c9005a00cc08080850bfa18044e6932b0502128c27988b910ae021c77740858102272401780330b4223545f18085136a021e4ee89c500d627543bb8031005a05b42e189bd1b3226c41c88cc2810b00cc04089c9006237fa040c9c5014a01ac4ea86b30102430c4f24081810a0dbc03589d50d661ddc04389b511de21dc60885bd0f3202043e889bc8103020475189c4810f02141d089b113ba0e744de836f006200b4017843f06d621ec5f18cc2810b01ac4ea85bd182501ae018803300d618ec4e88111010901ae10983c1121621fc045806b139202240438216842701ac4e48089010e26d410983a1042f2f344e24213936a0f0448589b1010e01ac4e4808919c226b443f8857006200b4017837f042d0446485887f10ae01ac4e480890ef2021c018802d005e04444da8c671362084c10bc24903d20da41b58317004e2f7421f89bc8427021c03589c9011233844d6877918ce0dfc4d84111921621fc03589c901121de404388ef06de0dcc6dd89b081170dbc4774087810e02264f089dd194a00c4019900e810f021c4e889dd06ba1f2c4f24087810e26c4018802d00661f444ee89bd0e6a1a3c485885706f2330a043c06b13921a1404390a11369021e03589c9138a420c4f286b90ef216e46e289b306de23bc4de830f10ee0fec608834680d701ac4e68577006200bc01986010b4623545a380858d1e1cd44ee406b80d627844e08031005e00cc3c0894312762d1c628868d0ece344a035c685006200b401991af2656128c4ee87350d1e242445b8c5c80d346bc2e187cb1119019e18c938080cb0a1c13f8149027e1424031404b80f6351a024c6570d4e4c249ec89a8808f19fc24b8b648053022c50e8a190052281403580848053022c50e802913da011c0888a20808f00a44f6808b143a011c1d089f1061e0dbc04389f907f60d8c44c8827066a02d46c38a00808f02240458a1d0ef20194033804900d2011c025806b1c7a00a44f687cb0b7a288450c894f06ba4e52044c08b181a2872043c08b143a1de40328067009201a4023804b00d638f401489ed010e2884216939506ba2862043c02913da022c50e83a70ef216f45d5406b8116287401489ed00d627c43bb86b70cca2e9a035c02913da022c50e86b70eee158c10b8a05011228840458a1d005227b4043843f06e244bc109889701d601ac4f489f517da481c13442178112288401489ed0116287435b87770b7a2e9c4f8830f1402481c5e890a3143227e4626836328361bcc23a8a1484270dc444a4089805227b40458a1d0d6e1ddc1e1802913da022c50e8089010e0dbc1d083ab074e27c44f489f9087e0c3c231889910f214c45028111a82a2802045ca1902220124025806500ce01a40238217272a1e0c4a387e7128634bc044808b0eca1bc43818a151442084c81a89f8842f28640328067009201a4023804b042e10dc71e4217822200a44f6864f042e1e0c4a18c4b0d6a422c62142178dde286408880890116085a27bc09d1d0913d62c684b7096a3d8c70c42138222084a278c8f70b1910de088808901161cd45cc878287470f6c1c2c14300c50ca62e2911303ab034488c411186ee0e0c1be89f113d204444fc4119976e18ca088c02913da2864034806700ca012c0238049141e1cc439a8a15142240d408c865714424f9c1c29394805300a450e8381005228745bb8110805307545028a19005202164fe806500ce01240348047009638f4266808501161cd44cc9047124628246b091af2656128c27841d583aa27c450c806500ce01240348047009600a471e8f911fd627e20eaca1900ca019c0248069008e012c0148e3d0112022c194885103a90d8e1fd93608653248c81341d580ca019c0248069008e012c0148e3d011202141b993d682230194033804900d2011c02580291c7a022404293d6805328641d189f10652287408880290ee60124034804b00ce011c03281d5272e022404583630f061b144a181e91a5e312c3b28e7d18850ca61d189f1022200a43b9804900d2012c033804700ca07549cb80890116286408383630d660ca474081e918ee19f425186ef188624a43af43a380520c7c4fa804900d2012c033804700ca07549cb8e391431091e26d8b8c822310dc014837313e20de44fc8381143a1dc4863402980520e8c50e4029809201a40258067008e01940ea9397048e4e5431e811103d202240458a19020e1bc4014875e886f0dfc4f44247822207a40ea8089010a022c32789fd074628743bb86b31432041c194824704321ab4261933713310e8e08881e907021b12194c92b1331044608889f1065228741c6804900d2012c033804700ca07549cb8089011628641b1864f0f06250c6978c4b1886128c34086ef0e621d7a1b1c06900ce019402580470092) (ReplayFast.packedGroup 6 0x1cd44698beb058e159c6744957829e320203bc10700ed25463298655018907c60f884012081253e0ff83ee925705ac2b1492995da0ddc535491b938e1e9a03bc07715d9242e57a8cb715bd242625a817722a124161bb8bb091e31c0437f82688acf159c49048ef9b964c7452b48e7a5e616c246ac2051d910d861b0859e90d709f4031485f90d621da40fc009083d1de6531857714c91dde5a38242854b1f441d481bf1f3200c210bc23b18423f0202cc05904761dda02cc81f0ef2016415288011492069c10b47778eee0a9455a881f0ef201646d8804510ae17246754857949228bc557867d1539207e15293a90ef22abc02c8bed15611e5e1e782688f1f2b2c5f990e08edf292c6198a41144a291c4678cd125991b16473901c8cfb133411180eb06fe35c47b388d90ed23f2a177c987159620ac53142a580b21de43bb82a50cfa0bbc0338d54867f072c03142ef8cfa170c2c487cb05de1ec43da8e95067d19f615280590ef21ddc3b7867d0d720a5c00c86bd820e12e233ec2a500b21de43bb867d15861e5c563467d8eee0a9402c85c30ef219f435e879700751af63bb80590ef223043628223103d19f62e58bed159d0a9602c87790eee3aac152836f0f1e0e741d383a90d7a19f45618acf10ae3c843968107004e2fb44ab84351b7d19f63bb877900b2230433e87351d222b1c243944d155119f63bb877900b22304111877106461efc40f8a9f14623a84531803d061e1f0421a867d03d225441248c0f2036213a33ec7770ee21dbc33f867d096e00646ab87268d7b0a941d38eab0eee1af45288a4f14aa0d7452c46bd854a3aac1ce8777213e170c1b787790bda0ea40f080eb061e016435e899315ca2ba456c8acf0e0607d42bb8dfd1e86190431f840308021e84468901c8f4307d46048bd518223f6419b82d10172002235ec30f00b2088c1b4887710d62b34a1b8adc854b1af41528eab00b21ddc3bc806724c91af615281070b861f443d080590ef21ddc35c88570d7a29547bb8a4a90af2b0c8238ace8d7b1ddc3bc80591d56170c3e887a10d720a940228ceb0d7a1dc43b782230d8a215c40f937d0ce62b1c42f91190b1609bc67382b71db20f7c75046bd8d36470a152c2a50476170c3e887a10eee1af4152823b00b21f442e187790eee00640228ceb10ae2b0c5679005146e2e7468e9047004e1cb49b9895690af08ec02c87790eee1dbc11186c5103e261c55f8ac7153e28c4303873506fe00f446a88570d1637643b487c1086a112c22284cb004e038c343896510f607a45f18681049612dc17390f10901215e3b7885691ab088c3b7868f10af1f044858435088a215c0138249049607a41738681090212dc878481f973a18046558ad3146635c439a8d3e8d8b1de43bb87bf0e6a266c563848715524614075837f007a1b142c4881f20b90a9602c87790eee0a94460ca5514962934a1b8a50854b170c3e887a100b23aac3bc87770d72019c63582a480cf30ec2f6402d805a019a014c02916111c4601487108e9f00b4014874e917300a48b740e9805a00a407448b7805223c2458c02d00523fb244ac02d00522c72254c029005a12a2383c029005a1c1a2e0c02d00521702077c02d005203ba446c02d00523cea436c02d0052230242ac0292791020e0148082899700b401484ca909b00b40148a0a808300b401480408bff00a401685fe905f00a40168cfe85af00a401682d6905700b40148f0885d300b401482e8905300a401693fe902b00a401693f4901700a491c47fb805200b460c44d1805213423fcc02922d91f8e0148bf08fbf00a46fb47dd805a00a464942ed805a00a417647d980523f1217dc02d05f51ece014802d101515c6014802d0ae11e7e014802d12350a76014802d05391e4e0168f8c8ec300b40148fde8ebf00b40148e528ea700a47764071805200b403847378052433a36ac02d00523742364c02d1c8d1b16014802d1ef11ab601490688d1b00b482c4665805a398a331c0291ec916ce0148efa8b4700b4745456380523ab2078c02d005203c22a8c02d0fb100260168008891300b45904437805a00a4582441f805a00a468a43cf805200b45f443c3805a00a43f143c1805a00a43fd406d805a00a4036436b80521f721b1c029165d0156014805485a300a43fc42b380522c9a134c029193907960148e3080d300a45a240598ef21ddc02c87710ede0a0499585c300d245448dc814d04d200d415b82b505560f640f2932f1d3e3cf4054916903cd079699589af05be46840a791f522e617f422781e484d31de43bb8059265601a48a885c305024cb479e82691e320f3c2f4426982e23a7c88c93b9015101a63bc877700b24cac3b7826900d23c6467a406984d21ddc3bc917f00b2170c99580690ee214f439582b705661d4c36a82e3256248c2159c77700d209a43bc8059054b4cac3b788fa84d31ddc3bc917f00b24cac14087710ede036c99784b7052e2174660895105661b9c3a98df31e42009a10bcd0d004d084e39684b883b715dc68f41b3805200b426682ff01de1e1a0ccc5771545044618b8a84814306cc07a8128811706642d94089805200b44418317162234342228d531f3e3f6c2a880f100da028404f8861119a367c1e282950d91021e0ed80c50ca6084200bc41f1c2200c400b408585a20a92040c3bd078a))) (q (ReplayFast.packedGroup 6 0x29641b98af3032a2b8481f85c70202016454d8bf3273a0bd48f38657176a30541fc866f109e21dc44b824508c608649f78a0315963ecc3fd466f98223ccc19b4433861e217c59b42318cae01649958f0f22fe305424b9272832b01640ca84330d66193c55e82311d524ae43f68e2b096a27346478b5e846310cc55e8af3032a2b2c11886b30d36170c609864f17e60eb487088d30cde330234dc195159610cc55e823115e6193c359829717e62fb456b88d30cdf00345774617820e1f02219c23115d22fcc94a8231032a10cc8d7878e88670064328805908660a04997811d10ba2e8c1a48775052e0c9c8f34433832a0c8a169c143209508c61698ae9032a08c434d8059085a296455e8e0302da085a169c0590d662f4455e4231957a077e02c932f17a1065655e80590b7206545e8811b0fa2418c35991610cde31bc5ad8774832b06543599216832b26d408d897500b22f3c0ef8c0301f201f40ca89b70865077e02c8bcf0086185430b9413001644b4169823102a60eb488681de936b046c4ba8059179e010c2dc89b50c2a185c6c38e9f1a82002c03a923f09c20b4c1d682090a5a099a4dacc030b722fcc7438c29014e3dba4bac6510c9e478a16cc3e5004d077616c81dc92cb0bfc3c248bf8ca6126433d4321864222fa488c5011dad23866d487aa8f43216c21b461d8de624444a98c5e816726d4059455d8fb644e44a985db1025150e4a98d0a89af01043c34189a5ca051c7ae81890ab9134626b8db2880f0e34203445d86c6219a209c6c91199101e0fa8bac800f2b4c02c8413156205b430e8a33080e001c01384d1149a047c5668a8f20ae0e4422e85428c3b001c26893250c39150e56b83eb0df1120e71c8ad0880f0164203854308272994003802709a20092203c3e3000e009c2688a4d023e2b34547905708262b4c6bd88d311322b44413840712ea2992209c4d1149a2a3c1bc800720ae0f8c08f8acd15ae1be45694007800e0f8c2688a4d023e2b342098a6503ea1e8456b8ad30e060dcc7a1400789a229343d08ad7023e2b342098a6515a646545478483086a112c4708a330f422b5c2098a6509a2293408f8acd03ea2b4c1b9830f000e0d74567865700b2262c5508ab1007a170c0528c152852122c4b28871043602d405c858b0aa223ec396879a91c31f440df907889071e8456b841314ca1344526811f159a07d4569870306e63d0c200830f00b2262c24185bd1d0a30245ea8fd912561e9a241c7a115ae104c53284d1149a047c56681f515a61c0c1b98f430802100c8ca8a8f0fa2262c55f89bd146606fc1d48483008a114447049bd83ea233c43b8c090cd218fc1c546f98e060bd48094413823e001c56687a115ae2b4c1ae83e9159d0cf61f184131dea36b20a8c31f00b20e742048bdd218e05b40a8400780b2001c532833d151e150e0b68ab0867b047c5668ad10c7a1e8437c8ad709a229344c58ad3020e0bd465a8db5124624841fe88f917aa1e9c175d2af1255001e5688ad3023e2b343d08ad7076e1344526898b0e622f7c19e88f516763024486895512422d8c5b58d0b120233a448a852108060bac2a1826910b212fc138800709f91e8602c869315610e2e1c587690c821e823ccc739086d1346558811f159a01642688a332222481c5678ad30f963122268c101023e2b342e184d10f961f445698ad7151e1c0c1ae8acf1b322994a138d771aba039c70288b089a3170c08f8acd00b2262c3ce879915420e9c1d086b7151e29940528acf061e2afc29884cd09a10eae02c83ab1d3522361348bef079d205624e8a04823f280440a87d1151d02ce02c86b913b60e84105828b111a010c08f8ea919e645241aa8ed726de19fc15b84b301661c9a40acad3137a115c505881515ae01644c5872d020e1cd43288acf0d663aa43548a650432509c2e049bd88ae508a40ac457102a2b4ca138eca902b2ac4359864f102a115c2e18c13137a33041d649bd8b86304c359864f102a115ca1383ad1a5219fc25b89bd1a421c5c06a8d41237e50b488249bd93fa2b4a446c20b0d720e84779936a902b2ac402c92b90086282c56b8815137a299240aca33131620544468abe94171f2c500cad314022a3c8d18b7d0b862ac2504cb01004d28065698059156205b402c8ab11bbe28045048a6500b22f6c5268a3307162804567822315422ac4a2685c3157e161463784b501c205dc4fd93cb15a1282671180268e7f016439f4a0589ae49b2500c6b300b22f4455849fd91a62b42314c31f1f710d863b58b6f18a20d82313c6270c5203224fcce43096e01e2296cb55045a08bc296800b01ee300a4e5c9cb147d27d62fe921a93e3504463749eda08e298a4f4c9c509fd279625f826890e7016443949e18de22a4242ec00d10b927763288d2093ab0c848f649d180ea16224e6c07f00f635224e4c4b5064d271645e84369383034c1cf820b126d12962d89117094926f64da906e832f0ac40cb49b5841636641d08d250b0624da457caad1596337c5c088af1dbd26ce06a88f7262e018a4d8d1ad0d0126b60d08b5a9333197c37549819dae2da24b8c5b71595000600085678e6a436c3df4001913a000462c89108003159c5d081910786230c21b873519da4564000895319ae300465183570f0500063d487a702d60a5429085d10566000427e45678c86) (q (ReplayFast.packedGroup 6 0xef48f082c9031602640ad813c9127224c0038ad5071229ec18883e5127a304419a89470fce220c22b90570c16117c23091e102c21a3404c8eae9127334c53d4873800e1e1456a4325864a4b823cac3990f291fae02f85b70fd521c60128a4083134bb40c4832718a9217e3278d051382441a422c4f50b0623dc34047fb9dae0512169c6510b0612dc25a855f04fe0a1c16980628f5f27245a1418983121ebc08e44658cae41121c9cca927c50b364a387e712762c5c21e93ef08c1060e44883ce80370e4c3c182f51286251c6978be30fce006c40783b30306117c85284630f4a0acc65a8d73106e23242a4856f202e0b320c1c39305ea1e0c4a387e70766250c697880f17c6006c3fd8efd1e9e32d415987a5106e11940c181ad108a2324332854705961f2c2b7484587260bd43c189470fce0ecc3fd87be87670ffc1d947fb87261e0c4a18d2f101e0bd45f1801b08861fea407c7091291006e00d801f04991fee16783930f0624f45ea8739079e302c13442cd87261e0c4a18be3127a2f5417a81ad0fda0b343e547f585664c3a3f6c7550a921ea41e783fd04d11f2e1cb8e66814724f4051807114c91f165198a7b070625fc22283171fa222c23cacb71041650fc86b867f1dae12d424b804326b2274c39692828f2325448a441cf839e005a3c7c30f1cb51e2e17b869180da219a311c3a5120d0dc666b861d24c9047e0e78623061e4e2c2e180590f4645ec01280270c62047c6ed83708c47073c187938b0b860cac02c87a3152e45ec95c869b21462a543798371023e162431880b524e90dc654a8431152e2a4c4bd92650c022a3432185fd0c0e181430e85ad19ae204c26186910afa15fc03441cfa716170c0e789930c45073e9c581cf06e202942e1832b0f1625e4311803b06ba263a3c5c7a300ce31120e7c37127161e8c0e789af24ca029403341cf839e0dc44e38b0d12a6335c47c938b0f16338c52989e720a51e2e56d89e72321073e1b889c7161a254c56c81cf1e9a29420e7c371271626bc00387a3039e411c337c0a50bd90dc69c583710cde1a6e35c87950ca20a5a337c1cf17ed191e37091408c63170c02c932b12123a7c7fa814e86e34e2c2e1837107f60c3c21f8623003e266c99f896e8c473ccc415455b830a33f41e7439d92fe28d2179c55b27b1087e1798f8281931f448d787b701be01647c790c7073a18c410f80c90c4624449d646319fee1074285922a843f0d541a6821f1dad17266cb83ce8a03025c1b3404980b21adc6e98048803301643288019182a20545c643a98c02227c47182450bbe20b409d42e197da28c216fc64f0d662f4c1d44237861e10fc9a04235846a08dc16f82e11b7d00368d7864f001913a608387be827b04f41a3c82d086d003606f800d0f89090e6988006843f41dc02e8e3282ff1f948274017826a01643e5821f002e090c0bf8e57068d109644985391d310d1e53087cb20c2041c504417f8486005c09a817f004e0d1c99c935f08490d1e02c9339281905fe00b8243026a087c3e58059068e395c559802702fe10960838b0082ff009c21286c307ca0c4421c8457043e28bc557838726ba21dc43e887901d630444418c0511322fb458c8e2902fd109610f87cb00b2191c2de879d0656115c1d686b71e590d1e09a821f10e62ae2121c017026a1d34015c10717ed005e09a801700b21a4c0158243061e2982121c7cb164a01643498243151636c40d383468487016434991a700562acc545824314c10d1e015821f0f9601642de879d20120eb200bc135068e003c00b8c75014a2aca066c3671976043200bc135004e0d1c0078017019a001c10f8c7514ce28d4560837512fe03ac3fa43a980b210b43598bd11835005e066805902da3e3c1318f911b620ea41ce80590f9610b400b81bd12c23c921d4c21f146a2b044408d1d0f22293a007c0cd000e40d402c800f02da3e4455781070752009a007c21f0f96016472b8661019a001c81a8107004e1f2c02c8ab914c22adc00783110c7a090c6d885bd0f3a4a041d38e770cd223d419187c8848740d455b863d15721f2c02c880f119a292448183a70f6e1e742de8242868f087c1a343a98c0233521a3c8731515087e10f87cb00b217243ce83a9108a30e47d587b51fce364c58a81bb0c6218dc3088574843f00ec1a387cb00b21e2c2e4879d0752046c10f8f87108a001c212874d020e411c7a44425800e009c92188dd08490d1e3e580590b921e741d48f87108a43a45be8d668647243440885d916d50b660a483da848b0614475843684630c8c0d64135826a2af20cacd31153504d60ca80a5048a28fc0ca8ae100b22b2c1188a5905b205b45568a71207e04d401e80eb061e288c4384323878220e216cc5c315960c8c1228195273a2fcc5f68ad712f21b0c5f98059135643842fe82810a02275403a42318b862b2c1918245147e065402c86b71b322f445388bf315360c3c4678877182243844d7834704620b621d5c56f00aa232a191c3ab032a029419143ab832a2b84574863b1b36091451f80a52656337c25188af14b2310499585c300b21bbc8da80b1174e25e2122c19515c209149038ae90c760eac6cd8aad02362b2c1918cdb23e5091602c8e03048a4c9454d8a5915d2088c0ca8ae114e2326c2748aac87f30164701424580b2380c9928a71061e) (ReplayFast.packedGroup 6 0x158c74f81570922018488c4491a55a157a1d1c00715aa0b4c5328ad30fda1bcc5688703159a194424187090e16262c51983a307c643c42488ab1096e158c34081e9169a408a248c7ed000e325c56a43a385a6028c56987ed0de62b443818acd09061244558800715aa0b4c5328b4d0745124621a86a517421d2456743a38ca2373424884d7096a157c193827f0745135e340858d03d202d476c8337061a0f6a248c05f096e16343f28ed901560f6a241c7ed15a6001c56a898b09ad120623784718f9e1ec2237c00715aa1e04377846915ae2b4c051872d05a6299422b893d128611bc6048d2f037a2c544b08ad1159a2f7c44e88d30dfa1d7411f819105821a442eb446f8dde11a456b87cf15a6028c39689431a5e18cc2b4875a88d32b4c051872d05a629943f6800715aa33c43c1893d12862f546978fd30f52100c23442e385c6068c2b2800a870b354c7e880e300d10d1e1878f9e8147028c569425da4fe250a08ccfd91255028e0518ad71fba04642418a7a8233028c81a8ad681470b4c532898b08e20d1c49e80a317aa304453d825d1fa6046212ec7ed02ae100c3d587a902d21bbc3818ab106762b343d781e90ca2258c340944916150466238811905a6262c1a3893d128624ec0518bd51a5e2c5c53d8dbf08de1bbc3818acd0ca21b94373828509021eac1f1806507b60c9c45f850f15fa002c34081b72532097c12e847e80cb0a1413f80650016141485b83848903262c384856288df2f54604800715aa0b4c53284570f4e11a439c873b08de14ac2938ab1112201b44338f05000e2b547ec8acd15422e446468a3288df001c56a82d314ca262c0c1826888d3001c56a87ed13161efc3e0846f08d22fac3ae4471800e2b543f682d314ca262c56886f3068e1f1c49e894317aa1fdc6978fd31202342c469889d08060fb4163846908df149c3ad4469856619947a943ed8d9a1b3c32485210a96279427e43478fda21ca0c3c7cf08422d2424081bd07d904660038ad505a629941bb811915a5056e04e8bae8233056c2b4800715aa046456b843505a629944c58ba1159e21cc49e89431276028c6258b1714f61f0446987c317f61a943e3873b0aa615cc32b830f1fb64b8c55089a906ca107c45885990cc216547b884ed03a21244326415b82b6001c56a811915ae10d41698a65131611bc2388ad317422b3c439893d1276028c6088b1714f61f0446987c317f61f1c39d8657061e3f6c9718365083e10dc45880e104322e2c4e180ed0b2a23340e885a30c9a08a4245823b277602d419b8ab103d20c94063415b800e2b5421a82d314ca1e0c49d8b170f821f0c2fe8633061e3f6c9718805037e270c458411982b63ec43e7843508d204620adc435000e2b541698a6511120c3c3528a7b0f760f8c569914d0f0624f449d8883162e367c7ed896d17f64b8c0ad8347030d1eee3e785750a761eea352c44f0d4922263e7857308421ed226bca7b01461e12169c2d315a5123e38682b285a72ac426b8acf091e0b4c21a87c30bfa29ec227845100160c2c51988891b2e24b455f4889800e2b543f6878312762fec5f78c51162e262c458841f167203ac01684c51541123e0038ad50fda1e0c49d8b17076e354c3e280e1073606fc6348ab085a7001c56a848f0fda135c567878317de24f45ea832b08ae29ec46e8b130c5209fc483877b157e459c7d38d97079e222446f88e9000e2b542478abf1f4e2fbc6cb83cf063e262c37787030e161c24566826916e2055c5268ab1061644641698aa1146650a42c680b5180d241e53d84570656123c26b8acf11ba195c2048dcd063e0512474ccf10f5205ac20280530bed23760038ad50fda1e0c4a18d2f127a2f544c58ad10f8e1bcc4808d0b19d23d4c0b5829b0a4e1f62465c23f0f65135e0038ad5091e1fb45d087350f7e06443c18943168e0d74566898b17de388453d8b71149a135c11188af8a9a1eca292d3ef035d123e56b903515a231d45668ad30de218f40038ad50e621e049d9893d18121fdc6588b6b0d9a234c44e88ed0a4a123c27e82c7117a19923e2ca7b162e001c56a87c5062e3e7a19fc061067e161429a89988fdb1fb4558800715aa0e0c164489397c22742426c63b0e861c1a3f6c00715aa0ddc532460d8cd210f619787a885931b6451942c3887a10da00dc35d000e2b543818afb128634bc16182c9122a0df4581852700350b260038ad515f624ec58b893d18120df44f983190fa90b0e39c82c28037262c0038ad515f624f45ea8703161a1ea41fe837d160605ac4a18d2f12762c5c1648fa918120acc423801b16da1834114836508b210f43ae87ed0ec918360038ad515f6250c6978703196a35cc2a482c28593001c56a8afb127a2f54604837d0e061da416487a88587001c56a8afb12762c5c4a18d2f127a1fdc5ea8c0913161d4c1be84570e060b0c1ff83fd0c1a3814a138733109a1da4164c2c90cd121361be83651fb6213442ccffd083d1cce4f9831906c918363818d0b1a4e278c31e87330a5609a442c84bf1f9a1b440e382708037006c40542eb93e608a2164c00715aa1e0c49e8c09053e262c3b482eb16050b0e949893c827b0f941db800715aa0e2422b90571602334c5fd813d08c2117c80b82c3078223a416488930c190b260038c6515a904f61f283111132225c4138883066a)))) (q (q (ReplayFast.packedGroup 6 0x275c18f80af0dae0f7415b8b31050212c425a872a850316342c281791cf102be02c806703120f844eb80af05023fa425883c700c50a0602c806703120f8405789d7063e047605a87e500b2275c18f814303121cb4349811d1c06084c0bad047000d02be02c806703120f8432e81430e5a0a040bc80d102ea0f7405782852656160c0f9800b17b206920f9c5650ab218ba0c7d0470bd9050e0c4806700b23ba40f9818f02860f820c7c5b90b0a017c25a8497248e063a0f9c2ef00b23ba40c4806703e6018c6c383d307aa0f8619386df18290f5602c82ef03e6018c6c381890e5a275c32e84b10a120c7c26892670fca002c07a8bd918050f4e05489d70cba142434a41f385de016477485b900ce09fc2c28d8703e60f1e3b9832709324852045c27f07b20f743b98327242a2c7c24e808a85df16e40c480670dae3b341ee82e31cd20292171c05d0069066e35185ac8313066c193818915fa4caa0c4c19b064e062424b932a8313062436e819b064e1dcc6679409002e1e8c47d421385de2a320cdc05900ce36fc4eb877512c6066c1ed85c313a2161468183c71226084c3e8915285b715dc419859c8427016423984790f39066e02c80671b7e275c05482808313019c6df80590312066c0f9c9d701520f820cdc18900ce1dcc18f83270dda12642c285c70fca3b64357418980b216344ec929e80cf01640c483d307aa066c4eb81f30152258c0338ffb0425019e02c818907a607cc3ba865713ae053c4b180ad01520f540338213a53e1632033d0c1086a1cb41718c0300ce1f220f9c0591dd1062602c8ee900b207cc16d89d70cba0f440c48b671ff61bb424c90628313016416d89d707a219740f9818907f2084c37643f985b6126499542db85b60f1e02c869285b707cc02c8c150cae05dc16d8505026907ce02c83c703e611ac233881c878f1a9402c89d70cba143c1e886ed05c615642e187d108d907ce0c490c108a21a9416d8059064e05dc60a83df0c72195c13f86db0dc607cc82583f91b0e03f20f9c007086a341c05380c700c607cc2ab80590a7e160c3e891ca83e7300c84f81e103e617b216dc059063e275c16d8409104a488216dc059063e275c77490451a6e2094825819f05b63fec229827f078e40f2229cd510dd2436483842db8dc6354483885350b190626787852108a6062416d8d5120e2142c2f74521a70a1a920c4c0591dd2062409a85ef0a2605dc60a86570a0b047c84f43258cbe0c92280d07127f113f608f8a6089eb009c542446988d2162222dcdf31a8d0e8e2c684f5096e19e4959431d8cbe285a18ac663062a0e8a04dc09b0a01022621c868d08b620b415982910639000e5fd83170112000c07844f1896e13c2276c2730101135e3298f7a89071dec353448197de10da169d03901010b26345868f0c8a134a108c44b18450816204831f06a60d3c1cc821082b31c4c10292b3096e3b0a09ec1a901ce042a051c5b72231006e1e7901f0ae1001e0518a8f000e2b544c5837d087e2b4c1648acd0f06006c49e893b128e2b5c4418b170fce234c568813d14ca0b4c58a92e514364acc1f18a7b0a36118422f8d9f062e2fec7ed815905d90b4e09e8a65000e2b540518a8f06fa2b4c1648acd0f0624ec58b8943189624f44418aa11562262c0ab80d51ede2afc1698a7b16c20c5c6a989270b3203b44668fd50c7e1f8a169c0a3151e2b4c1648acd00362b5c558813d14ca03547b78abf000e2b5421f837d0f0624ec4698ad100be4acc3778b17059a402c51981e90a621da4594413d81462a3c0038ad5087e2b4c1be82c9159a1e0c49d88d315a22ac400d8ad7162e24f46088c0905a6262c09e83f7195e29ec070848125ca0b34a1485b71fd63dbc2d78acf09ba445a166c05f0b8a03442c789b90975025e49d8b17195e0c3c4a387e7127a30446048461066a0b340818097035a12a441b448192762c5c657830f128e1f9c49e8c1107c643b42308335059a146c08181610fe90b260038ad515a6028c547843f06fa2ac44c582c914ca04f4187878314f624f46008c11105e234c56b8ad10ca21c4c76783e321da0ccc25b8b408593001c56a8ad301462a3c21f837d1562262c26b87530f0629ec5d0848112860c7c56783e317c61f043e382c91cd2035424142c98c9e0c7c55080071562028c54793e7149a0ebc17a81e91fe20b2226bc00715aa2b4c0518a8f087e0df45588ad70db21e2449d88d315a21c4c50d87c489070d4c1a7820b251112060038ad501462a3c21f837d1316120449e894709062f543f382a30f51120e49e87e917aa40642b14481800e2b541be8c9688df0a143288da688d326e406342d38146311c54742bf87f6170418782be8147028c63682d2874715ec466423f8e1208fa169cad301461cb40038ad505a629944c5848115ae1fb4234870b0e12120c23782b307461f02237c403192d0e8e051872d09022b5c56984690de62b4423783a30e161c2424184ed159e1d24225874b001605f421b87bf0d8e16fc26b44ed8fda2b4c0038ad501461cb41698a6508ae262c5d087830f7e325c0c88943080634bc5a382b304d221942258665079e1d8c2a682230bad135e39687490016112c3cd877b21091246030805f0b8a4462241c46f09022b5c23483a305a62b4c3818acd0de62b4432884830e121c2c4c58ab10b8a) (q (ReplayFast.packedGroup 6 0x36e21c811680cf012c00c8027011210e401d80db00ce121c5548105007a121c2e18019004e0c5c0758589016a033206dc5910032170c06d8f690ca2257c69040db8d664cbc4604067a64a164400c8027002e0fac21c84c7062e35ec44c88791eda331471c8bed0d66193c033800701b63302025c1070112170c00c8027002e0164926804b1496290437082368097006401380170112191c531811b224e00640138b1b009629aa083d3250032009c0448439098e041c563804b0c2d041e2e18019004e0c5c99284c7002e02241f5843900b2041c525804b1d0a4a8c52941078b860064013895f062e00ec99284c7002e02241f5877f1af6252ca0d8ac30d66193c5808d2100ed02260838089000d041e54b803b0b8600640138589265e009452e895f11ee348471c8a94811300ec2e18019004e01640448a8d0236490c9d380250d66193c1238b8922960b52044ca450032009c30085771a564c9468e8a2a8077006401380a500762a345228d2b264a28ac0cc85c300323acc003403b8076041c0528019004e005c21c83eb0112001c8178a4b0df22b02044c0190b863aca01dc107014a295401d8088820f00640138115020e34aa08bcbed000d045600c802706f221c4083d325098d0416243839114a9037e29782e8811300640138017152e0fac4cd9243158e30c443b887917aa220c44c87db218a25a42308d9517da14bc0b280888163005c3d18504809716f4052811b0ca2012c4af8d210d66504a025c019004e005c01280590a82290452f8a5d223629b401e82f50872117c44c885119862c0410c872d1a6a3a42015c5b90b12418c08a941280470dcc18789fb1fa21e3c10d881e803300ac0118059002e047c3e88019034e0e9c40e401981be00ac19580190162170c025923b0b11012e011804b020a401400c84e8820b001c0118017009600640828577158a292c6af8371158d041600380230056037c187832b0096006408388c1042e2efc30086431589037e01580170046047c187804b0032016470180df034e36c48ce9399156a2efc524402b8056041452e8a8b023a4c9408b411d802e00ac0828a8b0b8629743d1802300b20a2c8bd41178056041451580231526012c5468a45022e001c2bb867d1511045e00b802b020a2a2c3d180230c6245ea082c04b00460064042810514c629ac5348a610b86343c2fe8601000e3bbc2c441058046012c02c816d01be069c6d88857156903ee0eb93d081f31e841384067a64a28e2025c04b014a012c01180170f4649a2025c04b00ce069c02580b181be001c01180190161019e02580df000e008c00c80670163005c55b8ab5233a292455c939906e23362033c04b0046420c85084fd0269012e02584b520c5012e011806701624c9402580f900fa06842709108809716e402540b180ce16e401181170b0a31bc4f880f8814f03447b740678b72019c053858880cf16e4011804b80b247c2011c0b10032008c08385c301f6019c02582df18260eb408b84b8809702c400c8023020e03ec03380a5000e27b4003830f0f7e411c4408e6d158a292c563804b17bd02c601180590d2600649958631264247d44ab87210c22196424b80b1258503ee434802280cf008c61a8066815f1adc5e8406780ce02bc01185b90d6e481c00c8043014a091c327852d052e072c0cb8726815f006408384b9003249aa033c023282a006461c86bc8047008c545802b803200aa011c023034e292400c8ab701be001c55c87d10b7a3e445be8a6115660c3c5ef889d0c7a012e19188f48047037c00c8ab71572200444e401980b2019c06f80230ca20064359811d0096069c3e88bc517a603ea025c0671516019c06f8007015e008c00c86b308ea019c06f8007087e012a057c43f006f16f4025401980ce008c06f938b010a006401b40858fa21cfa011c74d00ce49a400b80670046069c545843f1306195c1f48a610b820864859404b97da2aba011c01700ce2acc02c8a4902862ad455c80230fa22a2c8ca81708047005c0338ab31492050c55a8ab90e06195c05787490e96008c0428105063e0544545804b05ea0cf2082c023002e019c5248ab90e06298473b8373232a3d0c54583e30d4a06dc7ca8485060e0184857408580ce005c0a18ab5015e1d2c3a480231566292455c87030cae02149988a611cee0dcc8ca8f4315160f8c35288b4815f019c0a18ab50cae2acc02c8105050e0a140ee80af0d52019c0428285002e292455c87030cae01649988a611cee0dcc8ca8f4315160f8c60a877509b20f441e48022820b005c0338ab31492037c0a18ab515721c0c32b89830e9a1b9c376939b0a6e42e4596872b1d260a3c1588a9d043205d41b9919503ea2a2c7a182a5080628bc01e810504924084334838b109d05d6033805902e31194530414380ce1d3496e411d8cae0a147ce8477079903fe36b9430815f01647f086a680cf016477480af00ce30540a1814f0312001c32b81770e5a063c86084b8815f019c02c89d70cba0f5c05786eb09323b54033805913ae0f5c32e80af0dd6126418f85c3023a162a057c05913ae0c7c03380af0b1a16140b88e78815f01644eb831f096a02bc58a85c30b1202d43f28e03063e04d402c8ee902860624396821302ea3c3c59e917f001617f43a580fe815f019c2e182e280cf01640c4806707c2) (ReplayFast.packedGroup 6 0x2a277c465246e001a274ce55160e462c22944d983c61f0a268c65b0cb2031a039c10504c601ca263c65b242512e636482d089530ef41e28855026e10da24eca9713c22a5224dcac7158a1bcc565428d826a047437880b083cf0a340f34499826a1bcc08e44878b6e376a242c0ed0aa10de61be837902d9120e3ae85290ec511e630584fb19710bf62eb82fc86c31da41b043cd89b60f32077c4cd01dd11de35a885e804f0c7401340018de6000223ac77b140511ce3b88f5688db4ebc4c243738ef60dca235c05d0f1900462e680108027173400941558b9a0552233c5cd0a29001e2f7800688cb17a400344538bd6001a0a7c14f000d114633a8006885b143400344258bce001a0a0c141000d051e0a38006829b053400344198a0e001a1fcc61b000d0fde309800687d3184400343e18c1e001a1ebc511000d0f5630c800687a7144c00343d18a16001a1a3c377068d0f3632e88148793245c25443c7a4b204721dac5570c3d0ec602f898887130e241fb43af91b6046a119c233020d0eb66c7811a874f45f408d43a1a76a046a1c8d30501610dee3bd8ee0827b0e5c63940e986f604f2026c04d01d10e2e1cc9404870f007c405406f8c9e01ba1b9c659225108ae03d822a86e31dcc72843678a6a126a1a2c5c5288d0c062278300867b195c77343238cae0f32032c28700c90c1e38b84ee82a719540a942f38ef64772177c64f27cd0b8e87c811485bf4aa408b42d9a43202c216ad2a7020d0a964ae8150852f372c0b6428b8be2001a140c657090509c61c18a36801b00344944263801a2be2124c00d11dd091e006890a848700344be4111801a0442014c00d005108de0068e4e846300347754217801a4a1a109c00d18f5078e00685a683bf003494641d9801a47120e7c00d20a9068600683ae831f00348d54189801a45e20bac00d076905c600687d282db003452b4151801a267a0a1c00d153104d60068aec823f00341d8411d801a2bc208dc00d15e9045e0068aaa822b00345644107801a2aea082c00d14dd040e0068a3c81bf00343be40db801a1afa064c00d15cd02ce00686ba8163003456f40af801a1b02055c1ff24b5029617986a68113003488393eb153102160068cd718021e0c59140599b061e0c49e87f70d9a294c56d8f9714d5012e25189a680570c9c16c40278dce019437240198786247200bc00d0fa61092007c00d18c62b22006c00d002e003c02c816c802f0034007804b0032009c02c8f91218e2abc517801714924a0418b8de306fe0d9c43e883b202a407455a80071572234c55b86570191005e00b87a300b2003400782630d6e10b4934400f8032003c00687d100561edc8f7406781c61542007c02b001a01640578019249a003402c800f06de43fa007c5c30032003c31a8a40801f003400c8089001e022400c8027026a26340428a6300ce003400c802700b2380c2228e3914d62fb44bc80068113019c53380190c690216052806780560b7c006402b80ce00ac8d7800d00b2077c70185c312f1019e01591af001a01640ef8b4b17a100ae033802b002e1e8c00687d1003201649348bdb23dd00ae00687d100562f32033c0670fa20032033c007001a0064013806714c629845348779010a18042e18a27217e111468e876e80cf005c003800d0032009c02c809d11a2019c2bb860101122ad46ef85a48113001c0338019004e005c04e88d12052012a033c019004e005c04e8877001a01645578ddf0b8628c43ce844506ea0e9c78f404b953a012c54f85b9001a00640138059002e3e44701909514be28b4222837509ed012e0068019004e016400b87d11c0605b42e1879d145a425452f844506de027437d4049868a340201dd21b135a45d201bc8991f5e118c5fd81850461003600b87a30032009c3bf803b151610e4006804b14c20e8401b86b70166366420c85bd16021f0c39680770092200201bd1af000e00dc00b87a300b20a2c934404b801a00ec4c18a8b039e012c8e98a2e8097005c00c80270dc2225c43b83eb08720e1c23083871aa6040c415400d8032009c00b803b151629240068a610dc2225c70a8ab8801b00ec00b8a490032009c54583eb0872260c195804b153a046c5178391007a2ae437c82f51266214c559845f1132225c44d885117aa34bc6618be51202203c0e28ab703fa003442180070bea0d8a025c03b14922a2c1bc803b149200ec00b8019004e2a2c1f5843900962ae437c894b15663aa455a404b862e2abc54583eb0872260c9ae8a2f10ee21e45ea888311321f6c5f28ebf17f6365406f403b8b860064013801700b200ec025806701561ae495c9243212a428c044941b1d0a1b8452e8dc105ce010c058864f048e14b40f18266816300ec0258067002e006401385c30156425492180592572428c0448e850dc215045ea87a30d364f02055c03b0096019c2e1801901623fbc903924306de0294044c017003215043d18027151a261c5318a3104261b843ee81031a11019e2e180170f4601646cc828b0cdd012e01d85c300320164025828b1d66006401380170f46170c02c803b00960a2c6cc80db22f5012e01d8019009602c49218117240e170c4bc89ae809700ec00c9243022e078c42e86168077170c00c802700b200ec044804b004a019c9268b1b14d61944121858910ba3a7c3ba81d90155))) (q (q (ReplayFast.packedGroup 6 0x93e26485a0833f4f0c2ab8104830f30245ea843d0cd902ee30a84dd2435028605d80a10492098c0c381bf0b7e067c12d4187849e02ec0508187023a041416c86ef0492098c1b7811b0e4207640df85bf05aa01ac2b9854f094601ac2df81bf18e218bc2c7800b0bfa0c0c11787c308ea10d417280c68a9f1d9c3338b3b12aa31c492787a9001613d41f183030d4a11fa127c0bb0142061c08282d90492098c1b7824e86db0db4005424f823a06fc2df825b0d86067c08d81d9020e01ac12781cb0e550db687d8322849f1bbc1478061060a0adc23f85ef0d4a13d4927913b13221f0c4a98bef17f6062c67d87a104e5067e38d819e8177098c0c38457049208ec05082d9020a04541278117061e04740a886ef02361c840ec835d0cae0fc42a78b1718a2365c7d38bef079e107c21b8863171602ec19781ef03ee1ea411482fd12a636b41b688130af215ec014436d8ece168c076836d0f7a167205dc11d1f4e0f3c43184370236045c0a886ef01763a9c33684010806302417e82b3124215b43b240bb879e237c08d81170dde128c08384ab094e02ec02785f70b4902ee1e7815104d2100c3d4895311f2209c33483390c8205441e78029017609a22d2c6ef02361e9c4a9882708020ce42c3c0b50b0d153e47a894d19ee1e9c3d4832f0cda12ac495453b8e760bda1f8c11b061e04740a883b10be617d41f8894d19ee139e15990470e761ce4273843687e3314401743b18c0215dc361811b023a1efc7ba89a10e5a1cec39c863f09f226a46cb851b13d1096e0df825b0e410dd66048bd50c19096e3e784230e4a14ec2d240c3828e1d140bd80c307a6001a0c3c187049f092413181bf0f9e108c308819f8f9e16941d8853b00c5061e308836f04c609240508377037e061c3df87c1162217f421a8a5b0c5e14ec39590f125f9061e16f878127a609241bb873b14e225cc05082d90dde08ec1318457127a250c6048bd51a5e1e9c3d4816b02521d94377837727a629c4050893d17aa1ea43d382632736061c14780630a7a153c16a41878a4e05ac538897308ae0dac3ec88e500e217da094c29b0fbe0bf482d84ab10ca19049e6866c814309240508377030e003416a93c304b6098c1b793d3037e1714094871d0aea1692094c5c5037e29c49be800114d21ad43279119060a0adc91393a108fe08b425a8c1d033e031c094418785aa02849e192471cd1028608e810506ea040c12d824904c60dbc0df80a100160c0c127847f086a061a127c10506ea040c12d80a10016092408e824f09ea11140c3424f84c604141ba8103037e047420690f11cd214ec006889d046f17f40d1c6110c5d061e3e187c10bfa1cb439a80c90d6a179c11781150d56180409fce2508c9028608283750206098c0df818702360474187825b0dde092411d817d034602841f187a912a621e409f87151cd243c40b984f5088a26443e1896d1c422fec2fe841f034a2e2c070903906d904fe0c380a1056e04141ba810304c606fc08e800d0e4e227429d85fd046d0286131824904b604141ba8103023a061c08d81a3037e0dbc97e80a11cd2018c006853b1c72227427a85fd0ab218bc69685bf02290286131836f020a0dd408181bf0492096c08e81870236068c23f807b26fa04fc2df86a3222e028209fc115027e2c44823855909e904fe39a80c90d6a1cb408a865107e211143de84f5027e4dcc1ed802b0ee2274c6f691d7049e19fa1f8c7c317da17f40a08452834705f418786ef086a1a940d184f507e2337489d89910f86254c46987c117f625b47108827026a1cb41e08437019239a4418885b0bce055c60f81150672180473041878e26061c21a8504830f098c38e824906de061a2b9c53b0ae9108e18282b71f31096e124826306de096c9e193d3037e0b542e292471cd2003488c8305056e1eb423f425b8492098c1b7811d020a0dd408181bf04b639a400680771e22108c0318573046f08dc317442380c20c142f787c084b7098c0828375020606fc08e807d04920dbc02f805d084631d439385f1022a096c84486118b8a0b5212dc26104b6095430880c9286e1732308c6510e921aac19480468be304141ba81030b7e029c16a40f38d6a13740794423820a0dd4081824904c617c43e784230c4517c602f805d023a1c9c1b7826300be04141ba8103037e17bc12485f1022a18445f683e88c2304545f6860f87ae11922f8c6150be21d242f345f1974203222f7c435088a11fc87884f48bd70f5c37245e980c6051c22945e78d6a16fc179877b1bda08b447345d78b8a029a2e6c3d70b8f0fa423240a7814e44622e1c40b081a44622e0c5bf185116f63bd86a300d64fea2dcc3d108c9169e3818fa08b4b1f3c31b4599828e001a1c6cae50de62ba214bc32b071a0a5a270c6a309c215d40058b7f0b5d162e0a784528acb196426d84a08abf411c08a424b807a0dfc1254559829a0fdc229440f881e3eb22abc375020514162828134851b0a34296c135023a078c469428d851a126463a811a8a530d3c1a9820b02e91486111931a8a2b19546c4451384de18a207cc2c701f1144632984b50cf5143e71c84f48a1b193c35a87fc8a172fb408a4507829e412a07dc34f069a036407d450591a6047227ec1e30f8113ee969832089ef13e423243f9913a047207dcd5125ae03ea1eac3f907aa) (ReplayFast.packedGroup 6 0x1ee439491f70db21bbc3c4893d1276302458b812504ce2f24304860b0bfa0ac423284531e322d5c29b858d056a490c443807d0a2e122c24e88d31c0a0ce420f449d98622a0a15ac26717921824305831f1a8e50bc03f82bb0a2e107c24582b511a60ce6016930c856b28ec0168530856318045e44267958a34ec5634239a28612742db85851ede035402187b90396413c19c8015092e0ad4158940f0ee21dec0d080b304ce08e4932807f00f617f42b990f2893b3dbc06a90f4892305641df855515222a543dc863d0dde1e0c49e8c090fee199c2518f2f151a2a5c5e48b6b1a5a11fe2fe84f688eb3d8c20a871d096e13c44d8858c88e3224c03141598db205620f9c0151dae4b9406a8353069e07fc0ba41598a5a41840f18159087a03549728b15082a3d8c1a191ad038204545f683d109dd07062db858511263c6432f89df0dca1dec49c9251038207ca21ecf6f022a2fb42c4858d0877188478c84648747275c412835282b314b476787130746056420a8f63235a211444943f18f6a2d4c20a84ee877f1b64044437986f20bfc0a1424f8c12093a1bac19119650db61f190ed08be118428d82ed83560bb21acc3571db2001c229853522690d5e2c4858d0c4214d423240bf813602fa161c43b05850d56548849d0ccd0ce6392833180c616240bc87b8865f4b3c1df8a78864b001c5ab83dc85ef4b9476792c0832f035417786b51a4a12dc25a806300ea08b40cb42e59dae440403a41338ee6197c32e813285b34d2c277835484c30f443754257841614644fc419d800e11940ce8d4e8493009c589422799aa13d20eac1b10229068e1e9865d0dc9067e32d8d3c83170f4493640a18ee619740a783de801b003413180a108e1061e07a83d12192001c232819d06d902ee1eb86a4814b193c68c402f9bb200bc3228008805f37643458689044e132a006c02f02360474082830f02a202840cf824904c606fc006872d00ee1cd439d87390192061c16c8703014a068c0ea85910b7e02ec11b84f5088a493c89d87c30316254a11bc5bf1f3a103a0eac1a30236195c08e87030dca0dbc08a8e2507e21ac401583d104ae1b9c27a85ef04de26420d1c11b023a1c0c32b877b0dce045413781a2814b046c32b811d0e061b940c386e704de02943bd811503470fc401581a2814b195c19e80a50d5208b417241a389ea11144c841878cae1ad437281a3030e47aa0d1c6570cf5061e2e285890a1a0752006c00d033e098c0df802f0236045c08e8105030e068c200870b1b5615a411b87be8347067c13181bf005e046c08280a104920dbc5f787bf0f822c442fe84f504c215a40d14261886a0c940a881010476115c17b8260864b06fc28d90f1020e4bf419442f7880617d46d582df051909863ef85b305661d8c3f98923007e22ca0c3c00d033e098c0df802f0236045c08e8105061e054416c870304c236ac3ad8331065e10042018923124234bc47c818706ea408425587670c821efc3e0892b05a2174c1ac87ff001109862b4826084cb2fbc3df86650f81098608387bf0b8a3802006c02f0236045c08e8105061e05440cf82490476098c22b82610ad615b400682d90e061e9c3e0895312aa112c22688f9104e34bc03683cf0eba219c17b804f08020a6445b83390946161c083400d8f7e00bc08e800d0ad2067c13181bf0bfa180408a85bf0c5d00362b5802f02362c4427a819f04c60284124823b08ae0dbc16f800d051a342c44e87c112aa17f4225844d1a5e2284036886719d20bdc14884f70d9d098601781050236067c131811d014209241b7826084030804116826485cf0804116832485cb16fc35185c10ef6239a130cb1109ea054411d84571a660a3438180b105be2fbc3df86070c0a0982171c305081609fc98c42df8ca206fc2e686a505be102c97e42df837e0b541e890f10186018a16ad26700160fdc23242619a661c2c384806d086e219c15982f7080623843b14255a52e1a3a015cf9d0cae0c7437283d707a60f44352800b21e200aa104c73b0f3103d632b87490bd500be1bb80f514b6082417283e30492067c131836f037e0b542e282bd08fe0c0c01785bd05c500be1b782630492067c17283e305aa06fc1bb820901ea296c15e847f06061e0449d8c51005e156400585910b8a01f40f9908904c2095435584c31c4a15847058464857b10d4352806b14c61f0c2fe86010f8211941eb8e8e857310f437240f585aa0c5c1248377088a0824050819f0f8234343968e8f0bfa195c07a8a6318b22fb44428453057a1b9a07ac5c50ef601ac2f3921b0b62136c07a92f321f60b9a104c37714d24f4c748820905b21e044a18b4706ae309a104c3771d2229a40cf820905aa0b7c3c0894312762d1c62887c11a2e175c171420984920ddc74882e507c60284131830504120ae423a800d04fe4cf223ac3771d2229a43c08943168e467c1abc3570f8110f61e8806285cf1ba478c8e2e85cb0b9c16c82e506ee098c9e98e8f206a169c538418b831610dc45881390bb6168c409440f8d464fea173c2e504920ddc17386b51d210b9e16a82490142067c2888515018e444a172c2d5033e171413181bf0f02250c697837701420dbc5888a5b081e29c43df87c10bfa10d4317856927a61d8c48a82e705b211fc24890f084b7199c3368641053e0e1a050c0a1033d)) (q (ReplayFast.packedGroup 6 0x542e2804d0212019c0aac0ff1d9e364c3898651288617148898331018e09f4a1686e6821303fc006878312762c5c49e804d002a1714080810924862d843e085fd023e2fb4303800314f1047e78d846482130b34059d2e521da17142348097850e0cfa03fc3d106ae3834063404d802a1714026806703e60552033c58519f212dc33990ee809b00542e281f30b0a3c646ac8464806b0c9c96b401581fe00d40f1804d1ede16dc1338585002a3a7c25b817f1d9e19443898157066100562c280b501fe0474081814302a2047c00680150f720f8c0bc80730fca06145fd8c110976225c1b68d92802b02c40828043001a413c00a8497042a503c3bd80c9016610cc9b5816c809b03fc082830f023a040c08b8143022a233c075887710f621f443c8bed1822220c625883b1132093c4698135009a3b3c328871307c6090c27a83bd1d822c02026c0ff020a0c3c08e81170286054400680b1009a0f8c2308335035204242558e82809b03fc082814325ca1ed4026843d09ea02d41f28072806b00d403f80671ede16dc2c280971d9e19443898e9f096e05e4031815785521bac6a68466812f161405a804301fe047c04b83e302f21f947b084bb21ba364c21580b326d60b741878b58812f03fc2c284a30086047c3d192e50f72413c00a8497042a503c3b8877b01664dac16e8d55004a17f433585af213240da033c07f006a019c76783e30e26194407f800d0f0a24f44418097212a490c23d8bed0e5a440c53c4097801a1e144a28c0512d6251c3f3893b18a224f4462815680cf03fc03f803500ce0f8c0068785128a30144b589470fce24ec6288b17127a23140ab9243121e12745f681c114c62a3402980510e0a025a0abc3e321da2cc428d81c121aa43f4873851b076e1b0c2bb90470c022ea439682cf04124dcc6aa88bd0cae0b5c3f086e480cf03fc0068785128a30144b5893b18a22c5c49e88c51822302403f80350f464b943da87b902ae1bbc0b98067248508e62b68f5280cf055c033817321aa1624315817b0262439c2bb90470c022ea42ef82091dc6235c2fd417396a20b845f68d850f861f045318a8d0c0e08241c492e301c60f22033c157001a02d476c87451a0e122c03384351eb243541ed830d066a0cdc14f90e70aee411c300901d1ee22ea410485030c821544159809f1dc5019e0068b5105c22fb46c287c30f82298c30382092066019c971407f806a03fc03f81f31ede16dc2c284b702e643b411c4173806a01fc0f980ff1ede3b640b98239a48605fe2db9225179201ac3bd85fd094905ce2db8585096e3a7c9d8832727064fc496b84e080ff00d407f800d03e63dbc2db80b50b0a01fc25181890f720f8c187914c80ff36740bf403581fe00d403f8ecf0ca21c4c1218b6108f617f439684530dce05cc154842880ff03fc03f824316c217f422984651db24afa03fc0350f6a4b940268b610bfa114c17b8464809b16640a38f19226a114a01ac0ff001a099c3c2893d110624ec026803507c6090c921807f12c21ec41448131065e490c58b849d11a6097a03fc17902e608e42c64035809a03fc1338043023e00343da87b906b2258438f82891db2051c01a858d2486188425a86730cf2119428b807f061209b43c4893b162e451424e428988a608e489a404d81fe099c8d9893b162e01341219243093a234c12f8ac4848743b41ac8b531ebe3c4c003404d81fe46cc49d8b1704ce1ed43dc86ef0486490c24e86d311a6013456242679ede0f8476c845284870d64392828f0dde0edc8d9893b162e24f43fb800d048629745488a8d15122a5c54a8e6f0c7a2ca40f788911f4e013407c8b628487099c8d9893b162e090c52f8a2d01d64b9a121d1b312762c5c12f83590e4a0aac6ce86ef001a090c02684351eb250bc192830d1db2453c21d8588809b46cc49d8b17009a097e5358a3901d63c5c9714243a366250c697804d21aa11649cf875c809b46cc49d8b17127a30245a889e30c7a1f045fd88d3094e2e543a08e8f283228ec0f7804c83b7040c27a81db022903fe36c80fe83cf10e454141c19b0a0b8487e81a917da2a320d4c45f08c206a4176415995ba2a0c5758a3b158e0c5c31e8bb881ff03fc0f382431ec61c6423a851b084e10540ac83bf04be3dbc8d683430381097e9218789127a24ec4a28883162e301424e896b17da2e8412f86571585097e3e08bfb17da1cb439d8a8d14f224d4596826f0951090e7b1841507a213bc12142518ef627520aac1550b11079e07f84152486489407f81e71ede1dec1a187cd0ee9079e07f8f63082a490c0ac83bf0f1224ec58b83390486055427783f1235a0d0c3e686210832114c03a942b110e086403d81e6848716341ab8dd4847b2e6c3364239800e395422941f38562099c546415589de13a42c240ff84723b3c3dc90610db24b9406a8f6f0dde01740ab805f02b20efc19581f30b121634826862b0c4219c478c849702f611940aa904501fe037a0aac13109461e2449d8b17128634bc49e88c51812490c24e815500f60a2494f872d24c61d743ad866d0e6650ac14c8667047a0e1c3b3851d0a4e178a07fc31f0a0246fc121825104be03fc355442d99a639d219cc339152a2a346968a9686730ce45628ac7163629e219cc60117da334c9168d2d15050ad621685c6847308e42488159077e) (ReplayFast.packedGroup 6 0x250c697888318120ef60b5870307561da431e86411fb60db4416885b1116235c2fb805304e6101422280811aa5090e2228fdb04850e2601e838887772c0c3818783127a2f543d4816b21fa01c42f9824d0fb209a47028185079d09363c1894317c634bc49e8c09053e0bc43368765049a13ac78a43ab82d619a4957829f0ac50e264a28c0505660b4441b8819117603021bbce05186e0db21abc357020d0db621b820911da24521accbef27290d5e5598a6115720ddc00a8abd14c2373c545870313062c0c3c1893d128630245ea88c5013a20a45f18cf70f5229dc20181a7149239dc7ec8f971cfe158c15982690ece1da431f879321fa10dc25f8099880e13fc04c86070bc90d563c18c010e9d07de20081f71e8507963c08943168e27ac3a1893d17aa33dc62584cd059e15e42bd8c2b0ed611e438383cf0ae207940aa87f1071e00fa02ac5790af601520aac403192e05a48a6405580aa09a44538489095a0552154ceb10f85089e1f085b0839f11941e9858a83730f4c2b241b19452189453c4015836200543e781b9022a073c03b8107055218046fd822685b7180416d42ed825e03220dcc1b1020e16dc176412f9c4213d2067c39b0372033c0974351896a11421a1c41f0d921eca1a0c3d5065d0cfe32b877b066b1dd405784728667234c39884350a262d8a198c7cd100509c6710827085a7388470e8d53062e1114169432f8c1e114c0a6800a861b0f4c1e684a086133a74145405b88ca114c02d921085ef1dec32b842b0eea00ee26d803a85db00543e7943881af2bac57280d714a90b2e5f582cb0f9506c60e781b085bb0d6c0d48e1c85271cc44f78cb116d6234c44e8b6327aa071c1638293077621b2167c30f1ee106c60d882cf05ba3adc55b42dd83622ae2167cfdd00290ae63c982688563227423f8b6a839f40d400a41c18f0a24ec4b68b171fb611146868b111aa622c410480ed0b2a07020acc0ed203904fe6868c4f0bfa04fa0a5c159056238e40a58601158906c600a87cf036216dc2c281cf096e1fac4b09198839f06c42db858509463dbc00a87cf1bf640d415c800d039e16dc3bd82cf221e0b32167c1bf093d0b363bd806b0b6e12920e7cf39039d05661358158836306c463a801483db07b463141b1855200543e78dfb206a0ae484a82cd059e06c484a8e39059f29f45408a790aee4f52166c00d15ba2bac5418ac714da18f42bb92d516e90ae68248014836306c456242b1950234b453c4159950611140ac42a9802a1f3c6fd90350f6231d43da82b726b6108427790d881f70c7c0ba80fa854f2ad4524919d0e7a2f9a152cfdb1161097612e878485333b5c06283508043008400e801f210225ca144c2a512e5097e18883e5132a327a121cf9f0f3d0856319819308a5083e56181b114fd075e1f085ac8377118c2cb8460835307441144189890606a207fc59301fd05fe08e808381921cd427e4015802a020c08340f18ada14bc3b24083810600545454083887e020a052c3f70015020e0bf8189002a020c3e086510e261cb439a86e50dce47ac761867b03d20a9c0eb8ecf01e206ec0528a7f01b61e04105893d1d22304464f40a5a7e202941a0820e83770f8c50d83cb27e2410474840f18e26194439686e70dca47ac76182a71d9e0f8c0eb87350f02251c3f38e270f8617f40788bed1586029452540f18ca21c4c0d180f108a2114a041c0830f8106a61d58762810705fc0c480150105044e0ae85e281e32c5415c40838e6a2ad432b8ab3153a260c39c837d15f624f44a1893b128e312c58b87e7037616443bd808314ee0c5c6278fdb098608240018fd50429020e39a8ab50ef61644604865715662a744c1873b0e721cb44068243083e0f3c5c5825f051209b43b3857f0d92044c078873303521d5c041816308c50a264c18769005a129c5a7426d86ca23345e08dc3047602ba12fc3e104bd06ee6288b1706fa1cd455a89830e5a2abc5f681bb14ee0c5c6a989271b2a233407682678b4608220ddc657101a097c2fe83f707d237c40058a2f050a3e748668b310376030a12fc46507a20f4c87680630b16051c3a24243830a0f840da845307a2051c87692e4803300643a3421590aa06a20e0c5a31ee106d61f08464831300548d8417f802a2ae20bccab7157234b4557417395222b6c69d8adc82af078c5f6410b8172038c085415583de1f5a089c705199503fe4548314818f001424a86d48167059c19940978ef6486c2d884db098e4bca03fc65d0a121b92033c58d1e32001a026cd8517da2e845614015802a03fc026814303c6141403384f500fe04547868e2f01a24b9458a84291b260aa40ab865125921b9a03fc04d002a078c282806702aa171488985851e322fb427740678b8a26e403f81151e1a38bc03380d1018e025c25d407f8b8a019c97685c513720b349728b1521da2fb403f404d802a171407f804d1e1a38bc068811325ca2c540598d9308520aa40ab94430ca21bac6a684670aea0f8431781b508a5055e78c8d030dd5044e00a8157248603fc0268e2f09463c3405a8173096e17145b092250bfa01ac3bd8575022616c20b9d095001a06240e7914d07ca4c444698a9482af00540268e2f09463c342e280ff001a019c3c1893d18122f242fe81571b06489421f835482af134490d8497242504261f0811e809b))))) (q (q (q (ReplayFast.packedGroup 6 0xaaa0b3c8911099015631d81e500aa0b3a08cc0150042427a084c55b04d2024e1ff8d6480b302cc0108059138e360c3c18f97127a25bc4148a5280b3271c0108a6914d6290484d878301261efc02c893d044208746048bd50fee421c4a087a916ba1f041dc886c816700540108ae90c7629646cd8be6807f0c3c0598c3c8043060c4c78167032a042411d803f0042009c3c1893d128624ec5ea809d1a5e2c5c7e98a7d0ab210ac3778cf1161a1ea420188b925b604647a94183832a042411d803f0042009c6e7870316061e0c49e8943127630245ea8d2f162e04947e987a9080622e448a87650e761ce417e818310c5059e084803f032a00840138167131e39c400a91b50f0633c47a9893d0a4e2f547e9892b2391059e00a91b50476373c5818783127a250c49d8c0917aa34bc58b81251fa647241d5892b0ed2149c48a81198eca1cec39c82fd1fb61a42084c015007e065401080270212195c08c83d3056a119400383f70d3e002c37286ed27360a147a04119802a195c3c1893d17aa3f4c0128119131e29f42ac83270d3e10ac3778b0d19e21ea4548892b0a36059a08cc0150cae1e0c49e8bd51fa6302401287031606245c08c87a91256146c2938fd91ea6290c3968415064e059e4d4872b07ae1a946ab4109802a1e0c49e8bd51fa630248da91c912360494201892b117214ac7a9907d1ce100fe0108195004e0d5c0b3825f02123e9c01f4109802a2b2c4b88108807f005411d8ae10f0624f460487f7127609943618b1711063044342803f153638146ca806d10962184126855908561bbc1758c9a807f005411d8ae10f0624f460487f71276099458b89431896268c342830f17de3f6c0e0806d086e0f3c543884b0fe2105437782eb13f603ac076803f0b462ca40f78cc90aa1099600a8ae115de46942178b6b113a234c163854b20da06444e2425f802a2ab2126c01515362a1c917825e82cf00541ab819500422b843c1893d181224ec4d1802714b240fc8f38bdf0ab22bbc21586ef074239644ff82650ece1da44b885c5080e238c51f8aad02ce02e4255824d0571099600a8a5915c20d5c1d08e590ed2128c71d8406846f09943b1419b856621940cd4195832a0084013833d1b9e08da19ec021032a0a1c0138783127a2f547e9891f12762c5c87e898f04d24b6c5f78fdb079d0a1e38485f319e108de3c1893d17aa3f4c48f893b162e250c6978c0921fa1c0c58182ab122e17cc41482b304d2219404c819b85fa1d744488208813312fc3c1893d1812245c4a18be3118a07d47cb8e7f20421d9c3b4879301320f3a0cac0150f0624ec58b802706ae066c54d8195159625c43bd843f188a2ef4971419b802a00843c18aad05260f6c570893b18a224f4013835706ea2b2c4b8877b00d610ec54380f703961d2c34b819a839700541ab865711f608dc9cd82f70396025c89a842300c508de035877b1f3a08dc35182cd0b1d03de3bd8c29067a0c9c351800b0b6203dc143916a88772c5c22289190f850dd600a89a30c023c0c1ba4293802a2b8449e87f718122bbc5b5889d0bb20a4a1edc015155a2b840108783127631444a18be3127a3024600802706ae02bc52c903f23ce2f7c8108aef07b6272c54d810107f70bd4702843f006d0f6e00a865713460dd4565897100d630a42d586a5064e41041f183db07b237340a4828522390dd62bb904717da22a41ba901d090a0822155c783127a2f547e9891f128634bc60490fd1b9e1c0c58189170be60d8c15982d110ce2324451856f1b4224543b281f50a75008600a8af3004e0aac54b83fb00421e0c49e8bd5013a1ea48e48a8308671bbc2ac842b81ea329a214c01517e6483a15fc43f057d10861f085b7023d04663c18cf1127a30245ea8917161a33dc3d4811914890aae56e80210556009a192c4451c3a2fec399885885570f543c1893d12762c5c1878f9f112200545ea8cf71336027454184210f4e1ea4495851b07c63024342882907562bac3cf8639082a10d49cd872b0ab2373419282ab0d3e053c213c3d30dd9108637789c7082b00ac7ce869f07ee0cba010cadd00421e121f8ca9721aa0a72010c3d5004e005449e8bd519ee247c49d8b17013a30446048357004220a45418aeb0cae0d1c44883f100d616dc20a87a70be60acc21b86050f7e1cb447d8584882b1dec377870d1f3a0acc00586a3086e16b42d8860509b64dcc07b43f18d0a0f96563801998a215dc300904711c62ea44758018832b00540ca43d5802a2bca1e5c1850ec2379444a41a581ee069219dc16902d60cea013c0150d0a29c44b98a6707aa08ec53687030f0624f45ea87a905360f2c22b843f188a4dc42a087c10bfa195c396846508a60cbc1e883d3028e053c0138b2b00c50f2e14d8b030e061e0c49e8bd507961ea214dcb030e061e0c49e8bd50f5205ac5f789431a5e43f42f9829b05660f940c2836c85372c0c2f9878312762fbc58b89431a5e24f44628c090e060a7c14d8d2716521d743b387690c7e3f6c1b6841f117a168c5c584ff1b860d941b487bd1bc10f963c1893b162e24f460482b30fb2211c18b84451c3a3e7c399822887ab0054533897314e229043c1893d12862f546978a6d0e062c0c1dd87a902d60f5481688b91ae50f5600a8a71160629043c1893d17aa1c0c3d4897307760f2e49d8bef162e) (q (ReplayFast.packedGroup 6 0x1a600d8a3b14da1e1449e809d128a301449d8b1712862d1c4628c1117aa266c5728457061e08444488aa90d060a840e98cfd19420f0420f8437106220e415985250be6042c67880690276148c2f0401b94da1e1449e809d1506006c0d340bf874a06fc16f8e69081a030a00dc10114da1e1449e809d150624ec58b89431896304402a823b15ca2aa43a88211112202fc5638e97230a006a05fca6d112208442e283a5037e040411d836519fa029c2e1806d07824bf4421881b086a02fa1b6c60b1c810d961f081bf014e156431784650602154c00542a188021ea4150890486c7036c6f5435b9506124c52a4237990a3c320fdc2b30fbe08da05fc30f001a015433080bf06ca0f1c61e8225080207ea1abc375066f1174155432594d229b47108a5a81df2b8c4cb8ac5154e294c07787868137247c04d42c197da0932158c375084509760d3825c81731e1449d8b1712fd008e1278c070172008a146c30f0a4109d63fb84f70d950976524825d156d07de04e8877062211140facb111fb6201445841df9586328c56241d38b6e016e1f0805a81ef247c791809b80e60d1c448876117860f3a039c8f1211e09a200ac055020a02c408d80150286077c08e8703161e07dc4a9895512b223e441388791a5e1f9c1bb81e300e6026c8978161079102561ee8ed91edd005622b8055020a02c408d8151012a045400a828d026a07dc4148921023a01dc696889d1f4e1d743058beb079e218c17e8bdf11ea2434158401580aa025408a810503b203dc0e5811b0162047438181f70cae054418780150be617d427341cb8cae15642e6869f00161a94498848881ef015408d80b1020a0474381835d09ea0c44927809d06b6254c43b88f912da3f6c192409588ae015408280b10236054404a828d026a07dc4148921023a01dc44e88d30eba24542a38191058219941e7811710c61bd417e82b303ea100c7a1409586ae16dc02a81050162046c0a8848f03ee04740ec806b084212441db86a501ee05b40fa8f4307c637341878bef012a100c3d3895312aa253447c882710f234bc44f86691cb20cdc7ed876706da20b4159851f0bb902561db84210d8616dc2f985f506c609a4168886104ea072c3c98095015e30a20e5c30f03ea19a46fe88ff0d92086c0e940f786ae01ac2db847f01ee1a8c90d8697039512463bd811d020a046c27a924f08762532247c0550162046c381811c89130a1419183d31829121639c878a88ff08bc3a5844f050a3e921d8c76110ea0f3a00ac01507610e3600a838c88f7005424d4479802a385a06ec01501b9005e00a8016848f00541234475802a25c2234c0150bf1119e00a8d9a88c3005447d41e1802a07821d7c015075d117600a919688b300545f94443802a45ea21ec0151a9510be00a859a846700541194423802a483a1d6c0150759104e00a85ec874f00541d34407802a4be21fbc01526f90f6e00a92688767005498341d9802a07621d0c01523690dd600a8f7e86b30054917433d802a479a19dc01513510cb600a89a282e300540b842f9802a2bba08dc01502350bae00a8a9a859f005453842c7802a28fa15cc01515790aae00a8ae8849b0054565422b802a1caa10ec01515c107be00a87208337005452c4167802a2a1a084c70f091d015600a805515c2299c0108ad915ba1e0c49e809d14fa2f547e989470fce30444c7933300021efc56d85fd02ce2a448e38e05161a1c2408484650ac60cbc22983d307660cec0a791bd03d2197c1154167802a2b6456e933317422b843c187bf032217f40008adb086a24f404e8a7d17aa3f4c0958287123e43f41ac412b88ca0cbc1e983d1050a087205dc7830f7e33c449e85d11f8501a6034802f0f7a0d9204cc0bb000d01664488e3c80ab005401080590476026484f8783127a302460b819b02ce06ec02a812a82cf18ec3c1893d17aa33dc604870316060cb45fa87a9255e07bc0b584b91255015600a819b0f0624f46048c171052027406e893b162e250c5a3835d15d6059c02a822187c20d042328285089e0f4c1e8821d864e4e1a02ac0150f0624f46048c170c7617b402a81550ed60b3a02ac35d0f0624f47eb8bd519ee01520cdc0150f0624f46048c171052027406e8bd519ee250c697823b15ca2b8c6e78703160604ac3d4816b0336158c1d588b90a3618e448a87650e5a0bf44d4886307a60f5c3c986a51b7e02520cdcae516061e0c49e8bd50e061ea40b58dcf19ee302460b893b162e250c697823b050e066a0ddc78312862d1c4f5893d1fae18ec6048bd5032a251c3f381e5202e110c3f4845d0375079631d874313d6213403683ff10ce0be464b41958e1e1ea414f86688307181c22687c282331e0c4a18b47127a04641fa8d6482332f544df863b0e861c1c07fc4452049026600a802114e20054574863b0f06250c5a389eb0e8624f44d180ff0b222bcc6cd8ba10f7e064404c841e81ff0054574863b0f06250c5a389eb127a268c5658af31b3630bc5d087bf032203fa059cc51162e4b146d240998f660c3c6ec841280b300541ab80210166016436181190f0624f46048bd51822305c04c835d14aa07d45c984a303063cbc2f6416798122f5467b8c17123e059a0c1c1f51fae0d745ea8cf71812305c4248054813333dc5728a510e062c0c0fa8fd90676158c13490fd0132) (ReplayFast.packedGroup 6 0x22445f7818c80bb0e9435a8c8d04020c14194401981ee0062009c00d00260174059809712e6289c04a8a410f0624f44a1894517aa2f8c6028bef14be00f409380f300b217d40c8409592e6006c010878500e2296c0d3801b0d6a193c2db806b0b8626dc04a4097812e02ca04ac01b0b6e01ac352877b18e20254896800a8167017400d8113016629820c8cc57192d049e38582f10f520a7c6c540f3a02e27da059c01b00ba044c0098785127a2f547e9893b162e3044144808b11222fbc3a88a2f14922a7404dc03d01360acc056c7090ada33c42958b9081371e144a18c4b041210dc79a87be81171e1449e809d034e29da02ec0130036008402e809b12e61e0c0388a5b0116298204dc05d012f01ec009408b80d6004435280b280f71e0c49e893b17aa304458b8fd3123e00745f7889100b1017600d80210ef616fc0eb84db044e4bcc26e840f00f606fc02e809723dd01ee1d286b50606080202ec3e10b7e38bc437862e8027006c3bd8a6d13360c3c0c88013157216dc0458a830f0a24f449d8bd5162e0a8404d82f715d5004e0c8801b004203cc9268ab9002316fc0df877b00d6029c2e180450d4a103c02e827700f60f740088013015a049a079c5bf14da006c010877b074a03cc55c85bf037e029c045840f06022a0a0c8ca6d003616440fb8a83012e044c55c409787c216fc04b411387c2042e1668f6e81cf1dec2dd843b02ce02fe7fa823681170c3c04e84451d09016687e82870f2d006e00d8059058e022c12682ab059e0e3c3c1893b18a22c5c4a18b47127a0cb4233845d0f7e064407583471bb236bc34383148117006c15582cf00b20b1c1c78783128a301449d8b1712862d1c49e8c11065a115c23387bf0f82064418783471bb20ae40e98cfd194210dc1e78551106a042c71481631175016600d82cf00b20a5c3c1893b162e250c5a3819b05560cb423387bf0bfa022c020824c811716fc111825513f50166045805900360f5415582cf065a119c073824d001a1e0c5d087bf061e250c0c8844b0c1218045a3841f017e133c6ec800905f215ec87b40e78036022c02c83d505562e8421a82b9016716fc2e1823e8117003402a405986ae006e006801b08ae01644b98a690f063a440008ba1127a250c3df8bd5118a34bc5a3819101160a1c87e82111bb210dc20f86c9117a2bdc00282b319b217d43228c9709fe044a002c78304220f3c4638863086e22f420f8943168e376436482871a5e24f44628001051a0bf42fa8763192e15bc0ae802f0bc6001427f408b80b229a400d8e9101162e8421a800114d61efc2fe812a80b30c9400d805901ce0c94561808b00aa006c06f830f02aa02cc52881f117de3e9c6cb8e3d04722ad41b192228167006c02a8325061e05540738ac3011602cc3df860b0c122fbc11c8e3d0e16100439142398e1208e455240b3861e2b0c91180bf146e325449d8b1701662ce4261843506b62ad4193836587a6333a1adc72d244611bc16f432581ce006c1ad8324803b007400f8c3c86b71e0c49e8bd5123e0a1c7e98735174250dc87e87bf0322261c4464325864a006c073808b00021cd45d087bf086a17f409580ee864b006c11d8783127a2f547e989431a5e304422b8735061e08443a88b8303f61c2467888b90eb5039e00d80e7064a01661878783050e43f40aa893d12762f5458b8fd317de0162192c0e700361e0c49e8bd5123e3f4c60882870e6a43f43df8607061e08445c18796847f16dc0df83a525fa029a073c5910116006c1f080e70f06250c49d8bef1a5e2c5c44888b1086a04ac11f425d881637342c5423f95c6259c1c688ca831b08240fd40e78116015400d80e70f06250c5a3859100021cd45d087bf086a08fc0c681d2847f064490f854d08961eca0c6c5bf07c204ac05391d9191a080c31c8de681cf022c02a80e703a6069a073c3a50b7e02fc1b2825c81170c9400d818d01161e0c49e8c11013a2e1453f8a4314f21cd4020408b831a006c073808b0f0624f44a1893b212a304404e8b4718a232845c28a790bfe29d2073c23b0036115c04590950f06039c0aa893d128624ec5ea8c111a5e2c5c7e98b851d2e3f6c146873517de1e2c241418d803608fc3c1893d12762f54608809d162e3f4c5c28a7f14860d6c48f828705664254111920b13f6063467e848086b71e0c49e809d14fe290c4a18b470b221cd45d087bf0322088c5f788ae847f006c11d823f0116425422b8783050e055449e894317aa30446978fd3170a0a3639a8bef03f508fe11d85910036115c07381f714fd039e84a878302aa24f44a1893b17aa30446978b171fa62e145f7926111221cd43d9823f03f5022e0ad8a7e80372b94536801b052e1e0c52a893b162e022c51d80e7051a2b1a16fc5590b9a002a073cab90b22022c51d8ae514da006c14b878312762c5c4a18b4717c6295449e899b08ae074c187822303e232844fd80e701c633f4108875f083e0bec3b388ab0f96497a045ca6d00360d6c0458ab914da0a5c02a813b991a037c7fa408b95ca29b400d82970f06250c5a38a5500aa0d6c1878223241610d455c85bf014e170c795806980ba09fc38b90430115006e0068a6d0f0a24f404e8a83034e006c51d8785127631444a18b4714da24f404e8069158e18945418ae5155246145d28aeb0b9a1a9409585fd2599))) (q (ReplayFast.packedGroup 6 0x1dc1798281033e4ebc26e911d0d461a940db8149034901a601280150036004c082818f09ea075408d809d10ee1ad4327877b16222ecc70e40258026041c0098015004a01dc0348135023a22742fe845308ca051c299808b1db2163425b84b521e2018c193858b04f63242045c1bf0b8a18ba042c77b0b6e02fc08940698026085a012c01b0396004c012811500361a1408e81050236063c27a823b0622027443b836d12da3e9c03683c1109620c46868d5305ba0b4c2ca876c804b005400981050236164401281f709e90176328871507a2173416a402fa5ae0b7a00dc0130036041a012c3e1004211ac1e983d70d4a0972010c3e10b7217a200dc01303b2008408a801b004a05b409d802e807f17f413a402f8026040c0648105289a045a012c013022a006c0ec811d01921cd408d8117027650dc3df85fd08ca114c27c81471db21cbc2c68135096e00fc031402180260764064811d020a046c2db80210b8600bc0b6805d03a6009409a830f0446022c042854280bb004c08e80c9005e05b40ec85b70042170c2c887350236029c1118bef0f8210d42268069093204d404285671a1e18743d9402f8042004c0ec811d01921cd408281510236045c187802303a6017424c81350c86159c0458d0b0f7e1f047ba89530c0e112c2bf8cd7005e107a045c6431a1e173c409861c80bb16dc2e18024807f1c5c17140258b6e3dbc74f8ed9064e1d141ef8d0704fe4462011c5b70b86326411f40218026006e176811c803310348788b2d1cd212dc4d24013801a004c1ea801903361e0c49d8021049a3e9c1678b1711222fbc21b88bd102e107c628893d118a3044012832d04be006c300862517da34b40ac8f0305ae002402883128037004c00d825f07aa00640cd8783127600841268fa7059e2c5c4488bef086e0c3c4a18d2f127a304419e832d03960be423487bf288a1bd437b85fd0566114c01f813103d615442bd80ed100d008600982b900260f5400c819b0f0624ec5f782cf162e224418785911286312c49e833d0036008433086850b6e097c011801121fa0b1c21b841f007a37bc4558e450ada0bdc17c8e3509aa12bc279402381ce044a00cc01b0042004c00c82b90026093400d83d50f0224ec62880230c4a2fb469682c706ea025c17c402380260f54126801b04be1e0449d8fa7059e2c5c4488bef00da212c21b88bd18a224f43fb86b50476193c342805d058e0ac41d6842301d6072c10c82291bd2131417c81d12179006600982b90026006c010878312761dec35a864f0b6e30a421d921302cd004e00680190116004c011897314da298c5138a4114be00ae3c28945180a250c5f1893d17aa049c01e802b18ae1eac0b281690279008e01180130032056a04acc5101ed00ae7d3803d015a00ac15980b280470064045801b0026115c3c2893d128624ec4a28bd5182234bc58b8c51180a25ac05e81cb00463f4c04d8fa7012a22445f78751086e0acc3848cf10a4e1d6c9d180ad12b5026e3c2893d17aa3f4c4a28c0512d624ec58b8c1114622a7c525830f1fa22fbc3a8809a80472b1c51d8a5515522bac18780eb288a008a05ec785128a30144b5893d17aa00949268ea1148628a453a8fd31f4e00f401580ad01660acc20180bd0f56059409e40b392862f8c104843705961f02015c785128a301430582a88033006c0108013005600644b98a6d14c618043c187bf00e23a3c52d9373191a298200cc02b00f600ac00d80130d0a266c5638783127a24ec5ea8b17003100ae0158a61005629b40098a630f0624ec7d3801b004224f46cb8bef086e216c4168b171106193c2e28589191a03440e19119051e080c05982bd1bcd02ce536909514b6111471c84ed1aa500ae0df808b00360084009812b0f0624f44a1893b17aa30446978b171fa60074187889117de02cc01591ee81671e0c49e8c110ea224ec5f78b17112200745ea8fd31286312c0228025037e006c010864f0b8a16242c28c8d016a034425184b7187a018c0f480c30ab2379c059908881873a845218a751f4e10dc15987090ada2f1c63f402b955e3e9c21b81550566146c38490f119e2149c3ad872d24f600ac0618e68825706fc045801b0042193c009924d157217140228c8d0ab2422419482031bce02ce8e883e91f91022e009808b0166298c5138785127631443128a6d14c6289c3c2893b1f4e314458b893d0fee25cc00d80210d6a08ec327868517de365c075897f00da107c1e18a5b1096230c52f84c5005a2ce41b48435043208a46f481d1039a1efc65685fd025629aa059c08b002602cc0adc7851276314403d80f7958e189451d40b38036008435a823b08ae02cc07b81cb012b1e1449d8bef162e224449e8bd51fa6250c6978c1105121d440ad80950e1215b43ad848518fd0256159809482b72fbc55393a30de6342c0fd85271ea503de3c2893d17aa3f4c49d8c51162e250c6978c1102b60a24010864f212a28a453c92051f3e3f6c4678fa70d0627ec03684370432219c1598de905fa120a059c01b00421ad411d864f0d0a266c5638a3b0f0a056c49e893b15062f5460887f7162e314418780eb1122233c1a38683054227ec10c8de90f7e182420f806d086e2e2c43082b304520b140e88e6503962baa045c08b0036008402e8a60812f0b9c646408b8036008402e808a812b) (q (ReplayFast.packedGroup 6 0x1b941e886e70276018c1d9827d01520d4a0a0d38d0372105a09dc1a3028239ac228412d801a195c05986e70346287c76b91e901aa21ac03a412b862e090a08cc0d701ed044e27d800c82171e0c49e8bd50f523024092893b162e33c470e8105801e1e0c49d8b17128634bc49e888318122a0c53e80ed97de0ef2073c3f302d61e1449e87f7156e0376398889d11a60ee41f640d79276314403881b081a301c461f8d52818700d405c8a2e817f02e451d40b38cae01840c3405b80e22ae2013c78317ae472200cc00f14fa06543ec400380b6009c02d9243274e000c4c98a7f0ea62b92001c05b24864e9c001866117422a0c4cd8018815b114c299808b832618ca02dc05b06ad021600685b712be021203ec00d037e0e6c2df812c80b7022c02d807d088a013203ec003015a030c02f807c815b0034045805b0006037c05980ad1fee030c6669203017e3b5a061cf39011502ce0598f38817f0f4c277409d801a0f4c16c407d8ca202741e8807d1cd249b203ec07d07d21fbc14540ad8f0a24ec58b80ac80f7003425b84b50cee01ea05ec00d037a107406a817b0b1a0c841a840b3801a19444ef85cd0ff613941b2405b8116016c9aa40ad956a4a0497f409d80c2194473483d12191016e006808b0006016c2db895f2232083420d800d0f0624ec0098945180a027406d89dd01ae25ac038409d801a0e64630843a813700341cc820b126e035473482568117022c3c1893b18a2250c5a3809794f229fc53a8a830e6a345c5d0408b94ee00344bb8a7f08ae000c2db895f22320a3c02d8cfd1506498439a80010c0e0014540823b010b036c4ee407b9dae01d48f4405b8b6e004c02d40698e6a2bda013c2ab06b2117200ccba10f06339449e894700322f543f387db1d8e0a8c2978710803310e43f44003800600641558167043a093431d83170f0624f449d89271199006600c932715b100660018019041e01a400cc019156a006431d8783127a250c49d8c0917aa220c5a38c17032a1d0c0138a768033000c00c820f003201a63c1893d1812305c08c80dc8033003400186d9003229fc56180b9146d006631d8783127a250c49d8c0917aa220c5a38c17032a1d0c00c8027806a0db438383f5002a1eaa00cc00d0db2000c514920514f2314458b8a75277e4b3426684c50f7a0d843fc4003804e164400c8ad914fa263c3c1893d12762c5c0018035888a0c5c58b81f48033006455a80190b221e0c49e8943127630245a38b17182e27ac01a811900ab4a0418b82a4806b29dc00cc019004f0aac10e863b02ce0cb42c88783127a250c49d8b47162e111c3a183171a1a38747ed88cd044a0d0a00ec00d040e07fc23840198f0624f46048c1712762c5c06e84210b2201c4572800381fe046467e9263062e111470e800319420e1200ac15f1b3d004e8a1800c801f0cac006c00d003204740078143020a054408d80130d0a078c00a830f10560a74330882710f20afc44b8bd5161a320c7e98e0517f63f6c38481690f2d00660068019001e29b452e82cf12e61e0c4a387e71c0a009c52082f5003a298c6ca8fa7078220e452f8f5900561fa49f0401d801e006452e8a6d004e290417a87831c0a251c3f382cf12e616447ac87e9214a2fec3e18463202e0072013c01914da003c52e87830026009c1678973006a3d646be87c10f861cdc74785fd14b60b9c0e740358026006400780270d6a29b452e87831c0a251c3f382cf12e616443bd8f590f821fa48528bfb0f861cb49d7846d033e44740be801d80b21eca00cc0190572006400782630f0624ec58b801d049a003c175843f188a05c42148bed0bfa11942e29328803b004c3bd8019001e098c1ea80550f0624ec58b82eb087e326c3e088d304321cb417c83731bda05dc19e40198032003c13180550cc2004c3428783127a251c60887e7003a0afa012ce0500b100660078a8b001e098c54b807b001e098c02a80130f0624f404e8a73152e2f547e9893b162e0c3c0aa897b02e22fbc44880850ab22a347d38019086e39bc159842b05be1c247348723028e16641f183d30069004e007801302fd008e1e984648033003c3df90470bfa11942298533277a18b2009c00f004a2a2c009800f04c6008c0348018804b003c13180230032004c0348025001e098c5498a8d08624e9c3c1894312762a245a38c511a2d0096009800f04c6008c00c85b7004a01a67f5899306a9004e0078263004600644cd8c89002500960078263004600640b88a9708621efc03d85fd26521192011c00f0037116419b4019801e4e22009c00f07e100460158f450311003e0068013020e00940098011022a411c0118015003601140098117004a004408a86010aee05b4034864f023a041408d84570e5a01dc39d873900320c3c0458103007a03ac00781ed133a234446c844d17aa21fc1e7891f106a1492045cc8d063a1d14734916706890046009802300d2009400a801b020e004c3bd864f0b6e004409a80ad0bfa16b426d9212802316dc00882f6804701a401280150036004c0118115208e08ec342811d020a01dc39d87390116025c083408b822a18042bb830f020603ac0078bed05b62364226887f00da27ec42581a88047004c083801300360054034809b026a02b42fe808b0046042a056c01307f1026e3bd8487020d022e3bd86b50e5a) (ReplayFast.packedGroup 6 0xf8c018803981a60c846464031802a1b0c01d8003003200c43c1893d17aa4c040118017128a30144b580388063003435a8d250416277425a80d5006100ee01180150f0624ec4a38b170fce490c08287c317da1f043858bef0c0e1d5c01d805b00e20fac4bd405b8f06251c3f3801512ee29cc7d780588077117c00b8a8c807301c40954023991600e4011801526021ea47838d8c8073003400180190046005437782ef0f0624f45ea82af0f4a479421686d3128e1f9c4a28c050db2005c929896b08f60db430480390de600ac529403981162bac54b8a550e02079c1744023801a005400c924300461bbc73480d50b1a12d433c80319dae3ef2011c00d0006006400a864f05de02cc07a803b096a3b5c9f887c116c2137c39685fd0dce077435586770152114a00ac06f0f0a24f45ea805b00de260c3c1806f002a1bbc3d380230f5200c408f83f301ba2ada018c06f1571008e00a806f0032000c73487170e2a048c3c2893b006a011401180c30255008e00681bd083a0e6c88580cf00623b5c3108022806b0034734841d0c9e1ad401c8794802b01bc3c1805b00de4604006801900060bbc3c1893d17aa00543d4811f07e601bc4c1893b162e1b0c08287a702d6250c6258d2f006a09a454e8a49250222e429580f10482371a00ac06f002a035c8f240158f0624ec58b806f0d860414384870b002a1e9408f89830f0624ec58b8105127a2f54356803580de1e0c49d8b170069048e006877b07c24fc41bd80551dae16d41e9830880ab00343bd837b0b7e075a01ac96d250201547d985c8802b1e0c49d8b170d86041449e888317aa01bc3d58983023e25b401a836d1f4e0f3c00a8268823f01bc53b40dd82d624f43fb80dc82332aa452a8a3b02462b1a037c0190172000c3c38945180a25ac49d8c5100de0464085c00d0b6e0d7a060c525018102fe00690650cf61a042c6858500ea26cc1a4834b0a12042a05cc6d9001901be0068019017a1b643c1893d127625145ea8c0512d6047c3778e6919e21ea40b5806f0a7a02fa037c00d0032000c037811f0dde33c43c1893d17aa1ea40b580bd1cd21b644a28c0512d624ec2c285b702560fcc45c80b882571e0c4a28c0512d62a0c53a8a43145200ac53c411f801a1b6400c800300de1e0c4a28c0512d624f45ea893b017a193c59a812d01ce047c095906519e21ea425b816b017f018c14788b9027e02e605f8f5312b602e401a40bf817e00d209fca8324522a02096c00d0b1a162433b84b5130104ae0068003003202f43c1893b162e1b6407391e51622354c01a80eb12b602fa08fc00d00ea01ec26b8e9f13660d241a584190217189c6b140e7801a193c59a80b309de00ec03183d300f609f4412869d02a5022e38486ff15d500ee00689b30b19006604589c7004e1e0c678816b127a250c6048bd51a5e049400c8d8d26021cc444e840715ee1d6c2e888b880331e0c01d805b011600ec3c1893d17aa009c60484570032271c0928cf101ce2ae206bd27b162100ee00680d700761b64045814a81af022c0138783127a30245ea845700320fcc4e3812507c633c4001810b1256146c08f80d702aa46ea08fc00d0f0624ec58b839900f2356c3b8813e8217022c0138783127a30245ea845700320fcc4e3812519e2000c03585b7125602bc61485850a3612ea01dc00d000609448a185b71ede274401d833081af022c4e38787127a3024092893b162e2f5422b872300320f8c08f808b138e33c400186850256042c06b839c823f003406989cf231a163478c819c82171e0c01a893a81af1e0c49e8c0901a318f41d54019938e049448d87a902d62a0453e863d255e0062045c0d10116000c3c1893d00b6005c604893b0d861a141f2814100e2035c0968a4281af000c3c186850d86022c49d80d100b6005c1f2823b0215005e00685b722863dbc00b858481a3034408f405b80b629da068c0d10f0624ec58b808b0d8604140068783127a30240a086d901ad05065cf8124825b003c4bb83bb14f9016e4c1805a82171e0c0858071088a2fb44c3410b801e000c3428977053629f2068c10b0f0624ec58b808b0d860414007878301a225dc53e83bb1485042e085811f94ee1e0c49d8b1701161b0c08280d192762c5c068410b800601ae00685b712be007403583990ef6450c2c2804310de31c4005822f22650416001868502562a0a045c783127a2f54082810b0dde302409293010722022c0aa8a768117042c082817116c217f408f860f08a617142b9808a82171e0c082893b0d86000c342815b001a03d40b880b30aea1b645b085fd042904163c1893d17aa04b437787a70282115c0ac87a900063024092810507e624ac28d816b117202bc49d8b17128634bc32b86c30d0a04ac3ad872d067638943558219021505660068783127a04b43778c09024a24ec36180030d0a015c0ac412d8f0624ec36180030d0a04b40adc98302b329dc58b812b1566055618b81c0813b003476b83d3013a10740ce412d801e000c22b8783128634bc49e8bd502aa04b4396926321562c0c381891515ee1ea4293816b16224c2a0aac00d02aa000a0a0c00d0006195c3bd81590282003402b833e82b30034001877b0cae0cd400680030ef6195c0ac8417061a0d9c2604159801a05561cc813b8cae02cc7fb809d089102a600681a31dae)))) (q (q (ReplayFast.packedGroup 6 0x2b1202acab500022ada00cc00301a6171402a80190b1e12dc08f40558b8a034c02280550066000c05982ff0f06163c49e894309462f545f187a907c606e40f4823d15ba2b648de8f85149d01160228003016607d402ac05900660154020c9651492004c4c18aaf156a3ad4020405980aa0114009803305fe036c02c86f301de064c1944059802600cc52a899b15ca2b1c0d98aa880ab01143778013000602cc04881a1013a06740d881410d0212cc8f58781018a250c7068776808b02e41ed40138006004c022805503e2021c01981f705fe1e0c545893d15722f543d483fd00b107de0f88003002602cc0facd11036d07c602280130dde000c043803302f60bfc3c289470fce015455c870b03e2325c02cc0331516260c02c41f195161e9452493a91c4d011600180330026021c9c54025830a0092009c01303e201140f8801303ea00cc55c823b0d0a2a2c4c18ab306fa07720fac01307b501660c283ff17de01620f8c03302e20f842df9329036907b605986ef0742008413f80a90142116a0f5c6ef08560e820f3d3a91741028632f80a0801f003c1dd41dd801e0a6a0ebc00f07110036198800c83ab0ccc00640fb81f600320e8c00f04b507361d1800c838709240064133826600320e0c251001906fe172800c837b14a400640ab815600320a2c145001906e6503800c8093012400641b7a79e00320d8c791001906a6449800c834b0814006416f82de00320d1c94f001906864e0800c833f18a4006419da6ea00320cbc3ef0019064e183800c832323dc006418f88e600320c6c9dd001901d603a800c82a7054c00640c5818a00320c4ced70019061e6ad800c82ff257c006417d966a003202bc057001905ee177800c80f301e40064179a87600320bbc8f30019059e82f800c82cb1404006415f801e0e1a0add045001905669bd800c82ab003c3ec408f811e00320a5cd6f00190506679800c827f0c2c006413ba3d20032095d1bf001904a60d0800c82474344006411fa0e20032082d073001903fe6de800c81eb2dc400640f197f20032076cd250019035606a800c81a7034c00640dd9626003206bc00f0809033e00781fc8187003c0fc40c186a60032059c31f001902a6208800c814f102400640a5841a003204ec20b0019026e0ff800c812f0e640064091873e0032046c00d063e194411a937b0289021e00685bf01a644fc05384b72541020669b800c80e302e415c405f824a2acc80683aa806700341cd8003063e1024038834f279e4dd4030834d010e2354062830b006606fc02f82a724f605e426d87bf0b7e27d202fc00d00be000c204831f069a39a46f9807f055a1cb46a24033801a0e6c001831f081201c41a788d5018a06fc2ac82b50d4a002c019862880e30034001830b05720034038800306160204022cab9001e260c5248ab3008a0eea040c00d00e2000c18584570101022e0a0899a8103260c559804515721e0c5818703127a250c49d8c0917aa220c6978b170f52003c0764071801a000c18581a680b700347d0808d172900c6221839503c1000e001803100b500de5248397145d00c601b8031000601161c08a48806f00c40018d9100060dbc0188045001a06fc0484031800600c401b8031010208ec22b81bf011601c415c408b801a193c01186b505de349410580470ee200d4217853d08da419c1c5407194ee260c55c800f0f0201c44b6893d17aa3ca46048233153a2acc3818fa107ea04a445c8c7e8063003400780810476115c001836f00ae11dc05c804323f600c413587030f0224f44a18c871f42302469783e307ea0fcc48b896d1ab601c42b180d11172146c3b2807902520274553408180060d5c040803104e209aa018c03100050206040808b156a1e044a18b47127631449a980968117000c045836f0136488c91290ab246a00047f2409b801a16fc1058791037e026c03087150d0214e425983710c5e0a6435182830155026e006820b1fee33347a58c611dae39a4031838b079a09e4129845481170f6c040c00306de02e4037809b24460204588821281030034105893701aa16dc88c80611d3e112203ec00d00ae04ea037c38303c101b60cd8397058d016e02d800306fa2a2a02dc3bf0019013e51a83951521010e1c182c680770fa405240398cd2464201bc383145d00c61c18a28804700341cc816e802b003417780570061000e00a816700060f5401c837500460b043c1800f17f625b407f83c3115a0f0441c881b0f821cb421b877b062e193c12f8943127625144a38c0117c6312c58b8c050fce38746a98c4f0432130c6f6819b008a086c01d82eb05ea00dc71383e71a3500ee00780e10b221a1422b807d058e00f472287591a36013c0604023807609343c4893d1276220c58b8fa712da0db44698e1d1aa60f04036883110c2008a01dc00d0ef6193c1bd9290807300541ea8167065a000c10e8783127a24ec4418b1712da0dd418b8e391a1a2c4470e8d531fb62fec39683c100da107c418884b10c2008c5f6824d0ef609b42ed86c9039a0f12011c317010207341398295009e3af200cc0390019005600c801520d600643c2893b162e00543618105130629dc3a98a8a803300540118019002e0ce2018c00d05de34944e083f70a7a12d402180631dae065c15b85288033003400c86c300761e0c49e8bd50f52) (q (ReplayFast.packedGroup 6 0x3e0088685002636443c1893d12763024628808b01ee01bc0098d91001e077202dc051000602cc0088d390d86004c02d805f2366022449e893b19e230245ea8c510bea022c3d480f70082019e1fe802480bf195c05980a7012e068c03c805700e205140d481bf0b06142403f86a10941016e008868500261e0449d8c5107ca1c0c03740518006004432b8013009a01446c88783127a2f543d483e30396000c00980b302ea04a450f943108b61bb41e8816480a3004400180b31a72195c009855905be1a7c07e82850156109c03a8506809f015c20a404d8cae056c37781eb082a3e740a68007865e001c5fe83d102ed00360088003016600347b7404b9812017a01fc003014e02cc01f80b50182163450f8f19033e1194227803a807f004c3c0893d1812049401f80d109c500fe00984bc803f1dec059815b001a070432c814f00cd00660cf8a1f0181004601f80111b06271c00c8013009a0e4c027804b0f0e33c43918b95127a250c2f985f507fa007c5a38269010e0f2c571403f8022360c4e38019002601341c98787127a01446c189c715b22b6c7b9803f1a1d01460098003016605d402d404b8032004c1c9804b1521013600880190026115c6c8878712862d1c8c1804b8f0e24f46048c1717aa360c4e38003076e33c47d08195255e00860b5815480230f6c008801303c21b0c00c80210726110c3c1893d12762314025841318a2348c2bb8003076e013480e86011c16238c22080e5048a031c36a88bd09fe01442f983a88097005c010c0110026078400c8d910f0624ec62880210c4a104a010c01108ae00640098d910f0624f46048c170b6e16444a18b4717c634bc4628bd503c200845728a51001e2b62010c18319fa08441e783c3107a22b40108a4f15ba4ccc11180691e3a0b240678bba80430f0c45684370c760d74025819514aa0bec08482230bea31e41258c9709a605742be84950bc500461ed800300320084050801303c2104c3c0893d1812305c5ea83930886250c697801115ca294456c87031f4e00ac76840118032004c0f0802108261e0400180a10886365449e8c09182e2f541c982df05763a5c1e780111fae40b4054826907fe325a008c7811d2e251c3f389431a5e293c56e933305ea087c00840a9928e1f9c4a28c0512862d1c49e8bd5002607847eb902d06ba158c0f281ab02d204f421e40a18166029c06f815b039a287c0504021800602cc048802107c202a413f80a108b60d040da8b2b039d02461108002810f06144264049938e246c0178ab2803300641ed403983da000a019c1a7000500c62278285033d00be2fa85f30cd206540af81c9038e20442bb85d50da22b1200cc0390066006411d802f1b06004c04491b319e224f44a1893b18122f545a38c170f5205ac09092af032a19a40af81c5039220441d5857703bd00be01c80330032004c0f0841300621e0c7d0893b07c6314431280030166037c4eb8ee9029e00ba01cc0491b06000c0cb81e9006600643c0893d128630245a3803880df28d43128ac08093000c05980a7012e068c03881bf0066037c4eb4033809200cc6b58add15b2000456d40498032004c001806f0f0624f45ea87a907c601240438b3315b9021e0018019002601bc6788783127a2f543d483e3009205ac6048c170476021c5ea87a907c6000c2c8823b01660d0404892d7050a18e4a1886ed015610940e740498166025c0d18079032e01c40998075035201242c185090b521282027cd8300262b6c7b9804f0175012e3c1893d00961612048cbd50f5205ac6048669032a4abc0af836b0b02072446640878be607442518f2e8067000c00ec0b300390066019870315b2263c38589c70dde08ec009800300de4ccc5d0843f089a2a4400c90fd000901c60bc81a48067004c0198ae515ba01c43c08095127501c64cd80130476000c059826b03762a5c00ec097032e03fc2db801c8083004c5158625151900ce4e386ef0476004c0018ae515ba0064018899b03762a5a00cc0b3014e025c0d1807902f2069409981bf031637cc19784b11a85004e0388041002600cc08080030166006405c82591572021c4c18a8b06fa2bec6788287127a250c49d89470bea2f546978c510fce1ea41f183fd06d60acc41c8091156606dc0618a488123010401980190172021c545837d19e217d44c18ab9050e2bec49e8bd50f520ff41b5883905a22e2c42082b304d2251c3f3893b18a2250c697801304b2040404880c3996a0bd46b985490586118c0d681810c061672048cafb127a2f543d483fd12762c5c4a18d2f18120df449f8aff1f521e4c6e18a12810f004c5574045801e292200cc0410032180405c8c45010d006605c8087008a1c0c37780410032004c0198101158205ec17f8afb18022a341fd8a4a810f00cc54540458082004c0198a971a622b1a020c03300820bfc0438cf10172259449e8bd50f5201144a18d2f130605ac5458a49101e0ff42b140878066004c05c804105fe2594022870b0e12260c5458aaf087e38147d38d950fd21e5a020c0450082006400180b3012205bc11d80b9002600cc5458983155e2acc9d4837d15f633c449e893b18122f5458b87330f5240b43e08d9512560824295883f018619b2022c0b91571010600c8003016602440b780b918a5006600c8033008a010202ccac30002) (ReplayFast.packedGroup 6 0x24c0098783128a30144b5893d17aa006c0158aea80431e0c4a18be3127a2f540098003076e2a545158a451512008454b402b879601cc478902a804b000400180b30016003c3c1893b18a24fc401f4021850e240468581270041008e0058001000602cc0118457001e00240098783128a30144b5893b128634bc49e8bd5000a025414380251a5a240468587311462292c54f816b15ee075a012c013147200ac562400f801e0024037400f8002000c00580b327e2008c22b800900261e0c4a28c0512d624ec62889431a5e24f45ea800f004a00c401589011a161bcc398816b15ee22e47a9402b94a600ac55340318012004c3c18945180a25ac4a18d2f127a2f549298a3912b628b467887a90dea2bdc49540258f06250c5f18d2f127a2f540098a3108f62b145258a9f19e21ea439886f5024e24aa007c01315d62b1c52a8aa9023228ec0758d97001d006e0098783128a30144b580930049002600587830002002400d800500262514602896b12763144020809301ee00965c380248037004c001803102ea006c02e811f00c6051c00e4031816605ec003c7151cd2047c0a3808125ae001a004c00b000200143c1893b18a20024018803f80262abc3128a2e80630004004800b000a1e0c49d8c510006115c0098945180a25ac07b90fd050e02cc011894318962f8c49e8bd50cc200c421a82e10f821f0c5f6873b0c0e292c54f83c3007a049c0eb88a7125e17d43aa8cf08063029c32780b31b9a0514018803982ce39a2018c0b3014e0f6406e80651b9a008c32780bf0dca12d40a4869e8013000c00584150e2a39a401f81470131001600180b327e100060058003000a499400085fd01be00c40244001800a00e40058003000a1e0c912800101ea10d40048457128a301449e8bd5002602cc1db85b7005e05fc1478061014a04ec06d819102fa25ac3778cf10f5217d42f981548003172c78b800121a900260018013014e03740a381d301b2044c0a5814f00c610640da40058016000c059800501be258a002c783128e1f9c02580091aaa181c302800515720a1c54580931c0a079c028400580961e0c0048d550c0a181c4a387e7001601341438005012638147f580518b96429471e40058f0635543028607128634bc49e8bd5001610c4549897b15ee001411d8084809b194400190d50f8200bc39690a88013012c005800301ea013455c8ab513063ad487e8ba117de1134004841e809b002c00180f50109012e048938b0016194400980030166012c142804d023e06f46f980d51cd10136328871504c100265248013145e1e0c49d8b1712862d1c90f8be71bb21a3c322800901c61a1a025c341000500fe08f80b3007d012602c8ac6808b1064232403f81e20f640a392ac8073015455c40378026000c0598c3701d20f8c05a81bc806318040ad8ff50ca6162a017c5b702fe028a00dc061014a0412006c00301ea037c046400b801a0ae400683d50016006c17c845911a5006e006801b07aa087400982c700160bac1ca87831276314458b893d18120cb400180b31a721164126853101d60c6418d87c117da365c3b4876b0b3e08240268551091a199a00dc00b001a006a008c3d508b22e82005c011001600341ea8013058e000c017806d0f0624ec6288625049a11d417b8292805f0874001805f032e26ec17c4011801a0874155863b0016000c233802f002202cc0d181a900f100be23a860108f1002e00683d50026000c01781cb001601b43c1893d18121fdc132402f8006087415584670c76002c008cbe70335002e053801d0ab2068c0cb814f03d20ad41d380310015003e01e824f021e0ec40b0883511750036009800d0f0224f45ea801123920f8c007800301f6000c008800d0f0224f43fb8ab3156e075455c401d81664b5c01d84528023003c009800d0f0224f4604808b002200dc55980451571004600780130022003400e8175005e3e841f18003016600e416f828525ae109419140398006004c229832f08ca03647ce83d1024608aa019c745039d0076001801780620b7a007c00d0f0224f43fb8bd5181224ec11d8017001e00748068048803b00343c0893d17aa003c8e4801d1235003e0078013001a1e0449e801701123024045893b18a200cc62980f700823e8404980668067000c00880270cae02cc0178fa107c6073c23e869f05be0a1496b84250dd900be00184330021009e32b80b3013608b49704017801a003c00b91b0803b271c02540178026003c044823b002200343c0893d1812022c34280171566077455c40178022195c00180b300723e841f183410e9608bc14280ab25ae0dcc0a7400f806600360138017001a003a00bc02700a2005c0f98051138e005c11d80270026000c05983b708ae01e428d8781127a250c49d8fa118122f543fb8d2f18a2022c48d80f70bea055457b8e7112b600bc3128e6c802f000c00e8016804f01444e380110026000c059805b00e236443c18027127a250c1f18c0917aa34bc5f1808b007e05d40948173011e07a45758a39152a2b1452988a51f4e3b4201fc051002601c46c88027138e33c4008805b007d01c6008805100b607bc001806900df05c40098bc90bfa02b423240698166029c04b81a300f201c40c381a9037e160c20c853f09420ed4232405b803e000a028c011000602cc69c805100b6))) (q (q (ReplayFast.packedGroup 5 0x5b4053813f020600f4075837f0d8a2fb405a84350031008600780010036002c00b8143004210d4058800902da0de416f86f907c600443a580110166195c7ce828525ae109c376814f07a22cac1154021802200842ac869e8043004405986571b4e0a1416f400f8002041c00084f5022200440008009015e003c08a8445022e05b432b80b9020600f4075837f019a02d42c68d6908c1003e0088009031e34e2004c0110002002435a817b013a2494734800f02560354083400f80020044004817b006a078c0a1809d0d6a195c27a800f00422c045f6872d022a011c140402180020044007800902f600d40a180ed034212d40c493f103b500260008107002200040048021016634e408a805f02ad008600081070022000427a80090162008408884450046050c035850a8047002c00d800d160244e466981370272099c2ae40098002041c0008011001e013c0f18b790022003c02780270cae002416f8285084d003e007800b000213d401080230286334c89c85fd0262114a011c011012e01f2010c01b0016004400086ef0e0605ec05840118002006c04180010036002c06481d90e6a00840128135002203d4011816c8023000400840258036000401080c90e6a157c00081d90192009406d8193005e003a012c01b00020092010c0010016006c00680c9022e1cd40108135005605b46af890319ae2f544918efd0dea342c49589008057000400d8021026a076407a850e8043000406480170041009607a812e8047357c3df8cd70c390086000812f0037000408e40098002078c00d814f0011006e08f87c30bfa01142c54005801623e44118d27021a07a4002401580160004006811501d604d408b80b11236091c0b580d111ea23f46288c051b2e093c08783b10d31004e02b8068802338dc27a400f8002041a006c00102a1002e000811a801302cc96b80f117fa114a002c0b50181000e32880b3014e373401c81448003000415c800100260b1c196800b0012097c021800305d611643c483d5127625144a38b1718a230143f38bef17f600dc20f8005049a03ac29884c50059000e00080130086002c004825f058e0cb400180f5033600f41ea8789128624ec4a28d2f189631446028bef01e6003417c8469113a1bdc37a8f35079e09a400780eb000a0932007c25f058e066c01e810f02c20eba006c00300260b1c002824d0c4a072a004c00105560044000800b000603d40cd82ab08ce00248cd82f88013000c07a86510196003411a80bf005e056403d819280030004005800900260222004c003002603d46c84001804a008c007800900261e0c4a28c05001600044b580150042) (ReplayFast.packedGroup 4 0xedc22b889d0c16001c3b387690c92192c5f780290782239441c888f002a254c4118809021e02dc45d40158012002c00d89011a1605ac2fb805301ad001e00180110002001c005801b0012004c00280f502da045c05993f1022a01dc44e85fd08ca13e4305813f02060dfc075803d1f4e115c3e086cb04ea112c45088210782255408788391202058c0d740138002006c2878008800b0004001807709fa000408380110002001c0018009001e13d40538457016602c409f8103003e045400980eb02da0dfc08b803d002a00144a9400f803638e4004c003000204d2003c0030016000424c40038002000c0a18019022a34c400180090166003c0038011001e00242158f9d029a017401d811f0065000e00081070002004400b8019022a0024007865717da411c21a872d0006070a00bc017001100660088009016634e2004c01b0016000427a800f001205b408884450032050c1bc83eb05ea36e45f78ed31132225c1378879110643942a287d51b3e2fec7ed80e1043204c404f81530052041c245818900ea412a00cc00109ea006408380010022003c004816d0172040c0cc80218216045200cc001020e004400780bd1cd20634073812c801f000408380110002008400780b31a72045430084d90022000400780b31a72045401081170012)) (q (ReplayFast.packedGroup 2 0x1c4a9895511f234bc4508d27122a33a45b181830f82071c2b5829101f1001e00080090006003400d800b001e08c4058800500ee35d48e485f50be6055457b8f4703290016001800100ee13f400081070022002400d80010026029c00280f502da045c05993f1022a0074098813f02060dfc075803d1f4e) (ReplayFast.packedGroup 1 0x81070036002400080110006001405c8d2d0041000e001800100ee13f400180010016002400d800f0162001403b8457022e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474025 : (runProg 6 (evenMask 217) (s2474025,get4 s2474025 0) p2474025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  intro h27 h42 h44 h52 h58 h59 h61 h63 h64 h91 h100 h105 h110 h112 h120 h122 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474025 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3382,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z875,(R Z3993 u42 42),Z875,Z875⟩,Z1499,(R u63 Z2394 63)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3589,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z4085,Z1041,Z1041⟩,Z1635,(R Z2592 u122 122)⟩,⟨⟨Z527,Z3784,Z527,Z527⟩,Z1191,(R Z1878 u5 5),Z2762⟩,⟨⟨(R u7 Z691 7),(R Z3916 u100 100),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1384 27),(R Z2086 u42 42),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3433,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z905,Z4011,Z905,Z905⟩,Z1522,(R u112 Z2467 112)⟩,⟨⟨(R u1 Z383 1),Z3633,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1076 6),(R Z4104 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1687 u105 105),Z2637⟩,⟨⟨Z569,Z3827,Z569,Z569⟩,(R u121 Z1251 121),(R u6 Z1914 6),(R Z2800 u120 120)⟩,⟨⟨(R u71 Z730 71),Z3934,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1416,(R (R Z2195 u44 44) u59 59),(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z163,Z3491,Z163,Z163⟩,⟨Z957,Z4032,Z957,Z957⟩,(R u63 Z1543 63),(R u57 Z2497 57)⟩,⟨⟨(R Z446 u42 42),Z3668,(R Z446 u42 42),(R Z446 u42 42)⟩,⟨(R u7 Z1118 7),Z4125,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1745 u100 100),(R (R Z2699 u100 100) u120 120)⟩,⟨⟨Z610,Z3861,Z610,Z610⟩,Z1300,Z1958,(R u63 Z2821 63)⟩,⟨⟨Z786,(R Z3955 u100 100),Z786,Z786⟩,(R Z1452 u61 61),Z2259,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3524,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z996,(R Z4052 u42 42),Z996,Z996⟩,(R Z1610 u64 64),Z2541⟩,⟨⟨Z474,Z3743,Z474,Z474⟩,⟨(R u71 Z1155 71),Z4151,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1795 u100 100),Z2742⟩,⟨⟨(R u6 Z644 6),Z3897,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1336 27),(R u71 Z2002 71),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z834 65),Z3973,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1480 u125 125),(R Z2300 u61 61),Z3326⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3388,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z884,Z3997,Z884,Z884⟩,Z1508,(R u63 Z2399 63)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3598,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),(R Z4090 u100 100),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1639,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z538,Z3791,Z538,Z538⟩,(R Z1213 u120 120),Z1884,Z2767⟩,⟨⟨(R u7 Z700 7),Z3920,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1388,(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3439,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z921,Z4018,Z921,Z921⟩,Z1528,(R u112 Z2479 112)⟩,⟨⟨(R u65 Z399 65),Z3644,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),(R (R Z4109 u100 100) u120 120),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1699,Z2642⟩,⟨⟨Z576,Z3831,Z576,Z576⟩,(R Z1263 u91 91),(R u6 Z1921 6),Z2804⟩,⟨⟨Z745,Z3941,Z745,Z745⟩,Z1420,Z2204,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3501,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z975 u52 52),(R Z4037 u42 42),(R Z975 u52 52),(R Z975 u52 52)⟩,(R u63 Z1550 63),(R u57 Z2505 57)⟩,⟨⟨Z453,Z3690,Z453,Z453⟩,⟨(R u7 Z1126 7),Z4129,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1751,Z2713⟩,⟨⟨Z618,Z3866,Z618,Z618⟩,Z1309,(R u7 Z1968 7),Z2844⟩,⟨⟨(R u1 Z800 1),Z3959,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1457,(R u112 Z2268 112),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3563,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1001,Z4057,Z1001,Z1001⟩,Z1616,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z481,Z3754,Z481,Z481⟩,⟨Z1168,Z4156,Z1168,Z1168⟩,Z1803,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z651 6),Z3902,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u27 Z1346 27) u59 59),Z2011,(R u57 Z2927 57)⟩,⟨⟨Z845,Z3979,Z845,Z845⟩,Z1484,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3405,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,Z4003,Z894,Z894⟩,Z1512,(R u112 Z2410 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3603,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),Z4095,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1649 1),(R Z2620 u59 59)⟩,⟨⟨(R Z553 u44 44),Z3805,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u57 Z1223 57),Z1892,Z2776⟩,⟨⟨(R u7 Z706 7),Z3926,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1392,Z2170,Z3095⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3446,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z937,Z4022,Z937,Z937⟩,Z1532,(R u112 (R Z2484 u110 110) 112)⟩,⟨⟨(R u65 Z411 65),Z3653,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1099 70),(R Z4114 u42 42),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1724,Z2646⟩,⟨⟨Z580,Z3837,Z580,Z580⟩,Z1281,Z1926,(R u63 Z2808 63)⟩,⟨⟨Z768,Z3945,Z768,Z768⟩,(R Z1424 u91 91),(R Z2219 u105 105),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3510,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z979,Z4042,Z979,Z979⟩,Z1563,(R u121 Z2519 121)⟩,⟨⟨Z460,Z3718,Z460,Z460⟩,⟨(R u71 Z1139 71),Z4135,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1763,(R Z2725 u61 61)⟩,⟨⟨(R Z627 u69 69),Z3875,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1319 u122 122),(R u7 Z1978 7),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u1 Z808 1),Z3965,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1465,Z2278,(R u112 Z3309 112)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3569,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z4061,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1623,Z2573⟩,⟨⟨Z496,Z3769,Z496,Z496⟩,⟨Z1176,(R Z4162 u120 120),Z1176,Z1176⟩,(R Z1822 u52 52),Z2754⟩,⟨⟨(R u70 Z664 70),Z3906,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1376 27),(R Z2035 u48 48),(R u121 Z2938 121)⟩,⟨⟨Z856,Z3983,Z856,Z856⟩,Z1488,(R (R Z2328 u105 105) u125 125),Z3351⟩⟩⟩,⟨⟨⟨⟨Z35,Z3415,Z35,Z35⟩,⟨Z898,(R Z4007 u120 120),Z898,Z898⟩,Z1517,Z2419⟩,⟨⟨(R u1 Z373 1),Z3616,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z4099,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1673 65),Z2627⟩,⟨⟨Z564,Z3823,Z564,Z564⟩,(R u57 (R u27 Z1231 27) 57),(R Z1902 u69 69),Z2787⟩,⟨⟨(R u71 Z723 71),Z3930,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1412,Z2188,(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3472,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z950 u91 91),Z4027,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u63 Z1538 63),Z2488⟩,⟨⟨Z424,Z3660,Z424,Z424⟩,⟨Z1105,(R (R Z4119 u42 42) u120 120),Z1105,Z1105⟩,(R Z1741 u100 100),Z2688⟩,⟨⟨Z599,Z3854,Z599,Z599⟩,(R Z1294 u58 58),(R u70 Z1944 70),(R u63 Z2814 63)⟩,⟨⟨Z777,Z3951,Z777,Z777⟩,Z1430,Z2252,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3517,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z986,Z4046,Z986,Z986⟩,Z1589,(R u121 Z2528 121)⟩,⟨⟨Z469,Z3724,Z469,Z469⟩,⟨(R u71 Z1148 71),Z4147,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1784,Z2732⟩,⟨⟨(R u6 Z635 6),Z3879,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1328 27),(R u71 Z1994 71),Z2869⟩,⟨⟨(R u65 Z826 65),Z3969,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1476 u125 125),Z2287,Z3319⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3575,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z4080,Z1034,Z1034⟩,Z1629,Z2586⟩,⟨⟨(R Z521 u91 91),Z3778,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1186,Z1852,Z2758⟩,⟨⟨(R u70 Z676 70),Z3912,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1380 27),(R u57 Z2078 57),(R u121 Z3028 121)⟩,⟨⟨Z866,Z3989,Z866,Z866⟩,Z1493,(R (R Z2352 u42 42) u48 48),Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3384,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z878,(R Z3994 u42 42),Z878,Z878⟩,Z1500,Z2395⟩,⟨⟨Z315,Z3591,Z315,Z315⟩,⟨Z1043,(R Z4086 u120 120),Z1043,Z1043⟩,Z1636,(R Z2593 u122 122)⟩,⟨⟨Z528,Z3786,Z528,Z528⟩,Z1194,Z1880,Z2764⟩,⟨⟨(R u7 Z694 7),(R Z3917 u42 42),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u27 Z1385 27),Z2158,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3434,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z907 27),Z4012,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1523,(R u112 Z2468 112)⟩,⟨⟨(R u1 Z386 1),Z3635,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),(R Z4106 u100 100),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1693,Z2639⟩,⟨⟨Z572,Z3828,Z572,Z572⟩,(R u121 Z1252 121),(R u6 Z1915 6),(R Z2801 u120 120)⟩,⟨⟨(R u71 Z732 71),Z3935,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1417,(R Z2196 u59 59),Z3158⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3495,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z963,Z4034,Z963,Z963⟩,(R u63 Z1544 63),(R u57 Z2499 57)⟩,⟨⟨Z448,Z3670,Z448,Z448⟩,⟨(R u7 Z1120 7),Z4126,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1746,Z2700⟩,⟨⟨Z612,Z3862,Z612,Z612⟩,Z1301,(R u7 Z1962 7),(R u63 Z2823 63)⟩,⟨⟨Z792,(R Z3956 u100 100),Z792,Z792⟩,(R Z1453 u61 61),(R u112 Z2261 112),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3545,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z4053,Z998,Z998⟩,(R Z1612 u64 64),Z2548⟩,⟨⟨(R u27 Z477 27),Z3745,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1156 71),Z4153,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1796 u100 100),Z2745⟩,⟨⟨(R u6 Z647 6),Z3899,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1339 27),(R u71 Z2003 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z835 65),Z3974,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1481,(R Z2301 u61 61),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3390,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z886,Z3998,Z886,Z886⟩,Z1509,(R u63 Z2401 63)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3599,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),(R Z4091 u42 42),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1640,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z550 u44 44),Z3792,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1215 u120 120),Z1886,Z2768⟩,⟨⟨(R u7 Z701 7),Z3921,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1389,(R (R Z2167 u105 105) u122 122),Z3083⟩⟩,⟨⟨⟨Z88,Z3441,Z88,Z88⟩,⟨Z925,Z4019,Z925,Z925⟩,Z1529,(R u112 Z2480 112)⟩,⟨⟨(R u65 Z402 65),Z3645,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),(R Z4110 u100 100),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1705,Z2643⟩,⟨⟨Z577,Z3832,Z577,Z577⟩,Z1269,(R u6 Z1923 6),(R Z2805 u120 120)⟩,⟨⟨Z751,Z3942,Z751,Z751⟩,Z1421,Z2214,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3505,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z976 u52 52),Z4038,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u63 (R u27 Z1552 27) 63),(R u57 Z2506 57)⟩,⟨⟨Z454,Z3696,Z454,Z454⟩,⟨(R u7 Z1127 7),Z4130,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1752,(R Z2721 u61 61)⟩,⟨⟨Z619,Z3868,Z619,Z619⟩,Z1312,(R u7 Z1973 7),Z2845⟩,⟨⟨(R u1 Z802 1),Z3960,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1459,(R Z2273 u100 100),(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3564,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z4058,Z1002,Z1002⟩,Z1617,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u27 Z484 27),Z3756,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1170,(R Z4158 u120 120),Z1170,Z1170⟩,Z1812,(R Z2751 u125 125)⟩,⟨⟨(R u6 Z653 6),Z3903,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R u27 Z1347 27) u59 59),Z2017,(R u57 Z2928 57)⟩,⟨⟨Z847,Z3980,Z847,Z847⟩,Z1485,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3407,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,Z4004,Z895,Z895⟩,Z1513,(R u112 Z2412 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3613,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z4096,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1650 1),Z2623⟩,⟨⟨Z554,Z3806,Z554,Z554⟩,(R u57 Z1225 57),Z1895,Z2784⟩,⟨⟨(R u71 Z714 71),Z3927,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1393,Z2181,Z3096⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3456,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z945 u91 91),Z4023,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1533,(R u112 (R Z2485 u110 110) 112)⟩,⟨⟨(R Z417 u105 105),Z3654,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1100 70),(R Z4116 u42 42),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1725,Z2675⟩,⟨⟨Z587,Z3839,Z587,Z587⟩,(R Z1291 u58 58),(R u70 Z1935 70),Z2810⟩,⟨⟨Z771,Z3946,Z771,Z771⟩,(R Z1425 u91 91),(R Z2220 u105 105),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3512,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z981,Z4043,Z981,Z981⟩,(R (R Z1585 u91 91) u127 127),(R u121 Z2522 121)⟩,⟨⟨Z463,Z3719,Z463,Z463⟩,⟨(R u71 Z1142 71),(R Z4136 u120 120),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1768,(R Z2726 u61 61)⟩,⟨⟨(R Z628 u69 69),Z3876,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1320 u122 122),(R u71 Z1988 71),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨Z814,Z3966,Z814,Z814⟩,Z1466,Z2280,(R (R Z3312 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3570,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z4077,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1625,Z2579⟩,⟨⟨Z504,Z3773,Z504,Z504⟩,⟨Z1178,(R Z4163 u120 120),Z1178,Z1178⟩,(R (R Z1823 u44 44) u52 52),Z2755⟩,⟨⟨(R u70 Z667 70),Z3907,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1377 27),(R u112 Z2039 112),(R u121 Z2943 121)⟩,⟨⟨Z858,Z3984,Z858,Z858⟩,Z1490,Z2337,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3417,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z900 27),(R Z4008 u120 120),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1518,Z2421⟩,⟨⟨(R u1 Z376 1),Z3617,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),Z4100,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1676 65),Z2628⟩,⟨⟨Z565,Z3824,Z565,Z565⟩,(R u57 (R u27 Z1232 27) 57),Z1905,Z2788⟩,⟨⟨(R u71 Z726 71),(R Z3931 u120 120),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1413,(R (R Z2191 u44 44) u59 59),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3486,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,(R Z4028 u120 120),Z951,Z951⟩,(R u27 Z1539 27),(R u57 Z2490 57)⟩,⟨⟨Z427,Z3661,Z427,Z427⟩,⟨Z1110,(R Z4120 u42 42),Z1110,Z1110⟩,(R Z1742 u100 100),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨(R Z601 u5 5),Z3858,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1295 u58 58),(R u70 Z1947 70),(R u63 Z2815 63)⟩,⟨⟨(R u112 Z778 112),Z3952,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1439,Z2253,(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3519,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z989,Z4049,Z989,Z989⟩,Z1601,(R u121 Z2529 121)⟩,⟨⟨Z471,Z3733,Z471,Z471⟩,⟨(R u71 Z1150 71),Z4148,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1786,Z2733⟩,⟨⟨(R u6 Z638 6),Z3881,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1330 27),(R u71 Z1997 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z828 65),Z3970,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1477 u125 125),Z2289,Z3320⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3577,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z4081,Z1035,Z1035⟩,Z1632,(R Z2588 u122 122)⟩,⟨⟨(R Z524 u91 91),Z3780,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1187,Z1857,Z2759⟩,⟨⟨(R Z682 u110 110),Z3913,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u27 Z1381 27),(R u57 Z2080 57),(R u121 Z3039 121)⟩,⟨⟨Z868,Z3990,Z868,Z868⟩,Z1494,(R (R Z2355 u42 42) u48 48),Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3385,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z880,Z3995,Z880,Z880⟩,Z1502,(R u63 Z2396 63)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3593,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z4087,Z1045,Z1045⟩,Z1637,Z2594⟩,⟨⟨Z529,Z3787,Z529,Z529⟩,Z1200,Z1881,Z2765⟩,⟨⟨(R u7 Z695 7),(R Z3918 u42 42),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1386,(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3436,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z913 27),Z4015,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1525,(R u112 Z2471 112)⟩,⟨⟨Z391,Z3639,Z391,Z391⟩,⟨(R u70 Z1086 70),(R Z4107 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1694,Z2640⟩,⟨⟨Z574,Z3829,Z574,Z574⟩,(R u121 Z1260 121),(R u6 Z1918 6),(R Z2802 u120 120)⟩,⟨⟨Z735,Z3936,Z735,Z735⟩,Z1418,Z2201,Z3178⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3498,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z973 u52 52),Z4035,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u63 (R u27 Z1547 27) 63),(R u57 Z2502 57)⟩,⟨⟨Z450,Z3675,Z450,Z450⟩,⟨(R u7 Z1122 7),Z4127,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1748,Z2704⟩,⟨⟨Z613,Z3863,Z613,Z613⟩,Z1303,(R u7 Z1965 7),(R u63 Z2824 63)⟩,⟨⟨(R u1 Z795 1),(R Z3957 u42 42),(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1454 u61 61),(R u112 Z2262 112),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3546,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z999,Z4054,Z999,Z999⟩,(R Z1613 u64 64),Z2560⟩,⟨⟨Z478,Z3746,Z478,Z478⟩,⟨Z1158,(R Z4154 u120 120),Z1158,Z1158⟩,(R Z1797 u100 100),(R Z2747 u125 125)⟩,⟨⟨(R u6 Z648 6),Z3900,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R u27 Z1344 27) u59 59),(R u71 Z2004 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u65 Z837 65),Z3975,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1482,(R Z2302 u61 61),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3401,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z889,Z4001,Z889,Z889⟩,Z1510,(R Z2404 u48 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3601,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1054 u69 69),Z4092,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1644 1),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z551 u44 44),Z3801,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1216,Z1889,Z2770⟩,⟨⟨(R u7 Z703 7),Z3922,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1390,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3086⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3443,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,(R Z4020 u100 100),Z928,Z928⟩,Z1530,(R u112 (R Z2482 u110 110) 112)⟩,⟨⟨(R u65 Z405 65),Z3651,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),(R Z4111 u100 100),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1715 u42 42),Z2644⟩,⟨⟨Z578,Z3833,Z578,Z578⟩,Z1274,(R u6 Z1924 6),Z2806⟩,⟨⟨(R Z761 u48 48),Z3943,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1422 u91 91),(R Z2217 u105 105),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3508,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z977 u52 52),Z4039,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u63 (R u27 Z1553 27) 63),Z2511⟩,⟨⟨Z457,Z3703,Z457,Z457⟩,⟨(R u7 Z1129 7),Z4133,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1754,(R Z2722 u61 61)⟩,⟨⟨Z622,Z3873,Z622,Z622⟩,(R Z1317 u122 122),(R u7 Z1976 7),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨(R u1 Z804 1),Z3961,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1460,Z2276,Z3303⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3566,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,(R Z4059 u120 120),Z1003,Z1003⟩,Z1619,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u27 Z490 27),Z3757,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1172,Z4159,Z1172,Z1172⟩,(R (R Z1820 u44 44) u52 52),(R Z2752 u125 125)⟩,⟨⟨Z656,Z3904,Z656,Z656⟩,(R (R u27 Z1348 27) u59 59),Z2023,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z849,Z3981,Z849,Z849⟩,Z1486,(R (R Z2326 u110 110) u125 125),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3412,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z896,Z4005,Z896,Z896⟩,Z1514,(R u112 Z2413 112)⟩,⟨⟨Z368,Z3614,Z368,Z368⟩,⟨(R u6 Z1065 6),Z4097,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1653 1),Z2625⟩,⟨⟨Z556,Z3816,Z556,Z556⟩,(R u57 Z1226 57),(R Z1900 u69 69),Z2785⟩,⟨⟨(R u71 Z717 71),Z3928,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1394,Z2183,Z3097⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3469,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z948 u91 91),Z4025,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1534,(R u112 Z2486 112)⟩,⟨⟨Z421,Z3656,Z421,Z421⟩,⟨(R u70 Z1102 70),(R Z4117 u42 42),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1727,Z2677⟩,⟨⟨Z590,Z3840,Z590,Z590⟩,(R Z1292 u58 58),(R u70 Z1938 70),(R u63 Z2811 63)⟩,⟨⟨(R u112 Z772 112),Z3947,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1426 u91 91),(R Z2222 u105 105),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3514,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z983,(R Z4044 u120 120),Z983,Z983⟩,(R (R Z1586 u91 91) u127 127),(R u121 Z2523 121)⟩,⟨⟨Z466,Z3721,Z466,Z466⟩,⟨(R u71 Z1144 71),Z4137,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1772,Z2729⟩,⟨⟨(R Z632 u69 69),Z3877,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1321 u122 122),(R u71 Z1991 71),Z2862⟩,⟨⟨(R u65 Z821 65),Z3967,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1468,Z2281,Z3317⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3572,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1028 u5 5),(R Z4078 u100 100),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1626,Z2580⟩,⟨⟨Z507,Z3775,Z507,Z507⟩,⟨Z1181,Z4165,Z1181,Z1181⟩,(R (R Z1824 u44 44) u52 52),Z2756⟩,⟨⟨(R u70 Z670 70),Z3908,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1378 27),(R (R Z2060 u100 100) u120 120),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨Z860,Z3987,Z860,Z860⟩,Z1491,Z2339,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3425,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,Z4009,Z902,Z902⟩,Z1519,(R Z2434 u127 127)⟩,⟨⟨(R u1 Z377 1),Z3619,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1073 6),(R (R Z4102 u42 42) u100 100),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1679 65),Z2629⟩,⟨⟨Z566,Z3825,Z566,Z566⟩,(R u57 Z1235 57),(R u6 Z1909 6),Z2796⟩,⟨⟨(R u71 Z727 71),(R Z3932 u120 120),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1414,(R (R Z2193 u44 44) u59 59),(R Z3101 u122 122)⟩⟩,⟨⟨⟨Z161,Z3488,Z161,Z161⟩,⟨Z952,Z4029,Z952,Z952⟩,(R u27 Z1540 27),(R u57 Z2493 57)⟩,⟨⟨Z433,Z3663,Z433,Z433⟩,⟨(R u7 Z1113 7),(R Z4121 u42 42),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1743 u100 100),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨(R Z602 u5 5),Z3859,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1296,(R u70 Z1950 70),(R u63 Z2817 63)⟩,⟨⟨(R u112 Z781 112),Z3953,(R u112 Z781 112),(R u112 Z781 112)⟩,(R Z1450 u61 61),(R u112 Z2255 112),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3521,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z990,Z4050,Z990,Z990⟩,Z1608,(R u121 Z2531 121)⟩,⟨⟨Z472,Z3735,Z472,Z472⟩,⟨(R u71 Z1152 71),(R Z4149 u120 120),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1789,Z2736⟩,⟨⟨(R u6 Z641 6),Z3895,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1333 27),(R u71 Z1999 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z830 65),(R Z3971 u120 120),(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1478 u125 125),(R Z2297 u61 61),Z3321⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3578,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z4083,Z1037,Z1037⟩,Z1633,(R Z2589 u122 122)⟩,⟨⟨(R Z525 u91 91),Z3782,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1189,(R Z1874 u5 5),Z2760⟩,⟨⟨Z686,Z3914,Z686,Z686⟩,(R u27 Z1382 27),(R u57 Z2081 57),(R (R Z3050 u91 91) u127 127)⟩,⟨⟨Z870,(R Z3991 u100 100),Z870,Z870⟩,Z1496,Z2382,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3386,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,Z3996,Z882,Z882⟩,Z1505,(R u63 Z2398 63)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3596,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z4088,Z1048,Z1048⟩,Z1638,Z2610⟩,⟨⟨Z532,Z3789,Z532,Z532⟩,(R Z1212 u120 120),Z1883,Z2766⟩,⟨⟨(R u7 Z697 7),Z3919,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1387,(R (R Z2165 u105 105) u110 110),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3437,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z916 27),Z4016,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1526,(R u112 Z2478 112)⟩,⟨⟨(R u65 Z396 65),Z3641,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),(R Z4108 u100 100),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1696,Z2641⟩,⟨⟨Z575,Z3830,Z575,Z575⟩,(R u121 Z1261 121),(R u6 Z1920 6),(R Z2803 u120 120)⟩,⟨⟨Z739,Z3940,Z739,Z739⟩,Z1419,Z2202,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3500,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z974 u52 52),(R Z4036 u100 100),(R Z974 u52 52),(R Z974 u52 52)⟩,(R u63 Z1549 63),(R u57 Z2503 57)⟩,⟨⟨Z451,Z3689,Z451,Z451⟩,⟨(R u7 Z1124 7),(R Z4128 u120 120),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1749,Z2707⟩,⟨⟨Z616,Z3864,Z616,Z616⟩,Z1307,(R u7 Z1967 7),Z2829⟩,⟨⟨(R u1 Z798 1),(R Z3958 u42 42),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1456,Z2265,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3550,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1000,Z4056,Z1000,Z1000⟩,Z1614,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u27 Z480 27),Z3749,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1163,Z4155,Z1163,Z1163⟩,Z1800,(R Z2748 u125 125)⟩,⟨⟨(R u6 Z650 6),Z3901,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u27 Z1345 27) u59 59),Z2005,(R u57 Z2926 57)⟩,⟨⟨Z840,Z3976,Z840,Z840⟩,Z1483,Z2317,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3403,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z892,Z4002,Z892,Z892⟩,Z1511,(R u112 Z2409 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3602,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z4093,Z1057,Z1057⟩,(R u1 Z1647 1),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z552 u44 44),Z3803,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u57 (R u27 Z1220 27) 57),Z1890,Z2771⟩,⟨⟨(R u7 Z704 7),Z3925,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1391,(R (R Z2169 u110 110) u122 122),Z3087⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3445,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,(R Z4021 u42 42),Z931,Z931⟩,Z1531,(R u112 (R Z2483 u110 110) 112)⟩,⟨⟨(R u65 Z408 65),Z3652,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1097 70),(R Z4113 u42 42),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1718 u42 42),Z2645⟩,⟨⟨Z579,Z3835,Z579,Z579⟩,Z1280,(R u6 Z1925 6),Z2807⟩,⟨⟨(R Z763 u48 48),Z3944,(R Z763 u48 48),(R Z763 u48 48)⟩,(R Z1423 u91 91),(R Z2218 u105 105),Z3199⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3509,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z978,Z4041,Z978,Z978⟩,Z1562,(R u121 Z2516 121)⟩,⟨⟨Z459,Z3716,Z459,Z459⟩,⟨(R u7 Z1130 7),Z4134,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1760,(R Z2724 u61 61)⟩,⟨⟨Z625,Z3874,Z625,Z625⟩,(R Z1318 u122 122),(R u7 Z1977 7),(R (R Z2854 u120 120) u127 127)⟩,⟨⟨(R u1 Z806 1),Z3962,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1462,Z2277,(R u112 Z3306 112)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3568,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,Z4060,Z1004,Z1004⟩,Z1620,Z2570⟩,⟨⟨(R u27 Z493 27),Z3763,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1174,Z4160,Z1174,Z1174⟩,(R Z1821 u44 44),Z2753⟩,⟨⟨(R u70 Z661 70),Z3905,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1375,(R Z2033 u48 48),(R u121 Z2936 121)⟩,⟨⟨Z854,Z3982,Z854,Z854⟩,Z1487,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3413,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z897,Z4006,Z897,Z897⟩,Z1516,(R u112 Z2415 112)⟩,⟨⟨(R u1 Z370 1),Z3615,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),(R Z4098 u120 120),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1670 65),Z2626⟩,⟨⟨Z559,Z3817,Z559,Z559⟩,(R u57 (R u27 Z1229 27) 57),(R Z1901 u69 69),Z2786⟩,⟨⟨(R u71 Z721 71),Z3929,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1395,Z2185,Z3098⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3470,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z949 u91 91),Z4026,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u27 Z1535 27),(R u112 (R Z2487 u110 110) 112)⟩,⟨⟨Z422,Z3658,Z422,Z422⟩,⟨(R u70 Z1103 70),(R Z4118 u42 42),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1736,Z2682⟩,⟨⟨Z596,Z3841,Z596,Z596⟩,(R Z1293 u58 58),(R u70 Z1941 70),Z2813⟩,⟨⟨(R u112 Z775 112),Z3948,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1428,(R u112 Z2250 112),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3515,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z984,Z4045,Z984,Z984⟩,Z1587,(R u121 Z2525 121)⟩,⟨⟨Z468,Z3722,Z468,Z468⟩,⟨(R u71 Z1146 71),Z4138,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1783,Z2730⟩,⟨⟨Z633,Z3878,Z633,Z633⟩,(R u27 Z1327 27),(R u71 Z1993 71),Z2863⟩,⟨⟨(R u65 Z824 65),Z3968,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1471,Z2283,Z3318⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3574,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,(R Z4079 u42 42),Z1032,Z1032⟩,Z1628,Z2583⟩,⟨⟨Z513,Z3776,Z513,Z513⟩,Z1184,(R (R Z1825 u44 44) u52 52),Z2757⟩,⟨⟨(R u70 Z673 70),Z3911,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1379 27),(R u57 Z2076 57),(R u121 Z3027 121)⟩,⟨⟨Z863,Z3988,Z863,Z863⟩,Z1492,(R (R Z2351 u42 42) u48 48),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3432,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z903 27),Z4010,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1520,(R u112 Z2466 112)⟩,⟨⟨(R u1 Z379 1),Z3620,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),(R Z4103 u100 100),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1682 65),Z2630⟩,⟨⟨Z568,Z3826,Z568,Z568⟩,(R u121 Z1249 121),(R u6 Z1912 6),Z2797⟩,⟨⟨(R u71 Z729 71),Z3933,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1415,(R (R Z2194 u44 44) u59 59),(R Z3102 u122 122)⟩⟩,⟨⟨⟨Z162,Z3489,Z162,Z162⟩,⟨Z954,Z4030,Z954,Z954⟩,(R u63 (R u27 Z1541 27) 63),(R u57 Z2496 57)⟩,⟨⟨(R Z443 u42 42),Z3665,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u7 Z1116 7),Z4123,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1744,(R (R Z2698 u100 100) u120 120)⟩,⟨⟨Z609,Z3860,Z609,Z609⟩,Z1298,(R Z1952 u110 110),(R u63 Z2820 63)⟩,⟨⟨(R u112 Z784 112),Z3954,(R u112 Z784 112),(R u112 Z784 112)⟩,(R Z1451 u61 61),(R u112 Z2256 112),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3522,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z992,(R Z4051 u100 100),Z992,Z992⟩,(R Z1609 u64 64),(R u121 Z2532 121)⟩,⟨⟨Z473,Z3742,Z473,Z473⟩,⟨(R u71 Z1153 71),Z4150,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1794 u100 100),Z2739⟩,⟨⟨(R u6 Z642 6),Z3896,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1334 27),(R u71 Z2000 71),(R Z2882 u52 52)⟩,⟨⟨(R u65 Z832 65),(R Z3972 u120 120),(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1479 u125 125),(R Z2299 u61 61),Z3325⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3579,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z4084,Z1039,Z1039⟩,Z1634,(R Z2591 u122 122)⟩,⟨⟨(R Z526 u91 91),Z3783,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1190,(R Z1875 u5 5),Z2761⟩,⟨⟨(R u7 Z688 7),(R Z3915 u100 100),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u27 Z1383 27),(R u57 Z2083 57),Z3052⟩,⟨⟨Z873,(R Z3992 u100 100),Z873,Z873⟩,Z1497,Z2393,Z3380⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474025 ok2474025)
