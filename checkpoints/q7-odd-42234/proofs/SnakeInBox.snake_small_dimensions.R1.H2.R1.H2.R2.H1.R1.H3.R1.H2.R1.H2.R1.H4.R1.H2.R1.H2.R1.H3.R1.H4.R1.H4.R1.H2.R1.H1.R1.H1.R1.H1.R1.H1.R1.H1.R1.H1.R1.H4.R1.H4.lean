import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16175177957) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 15033475168) (lf 12013887651) (lf 12013887651)) (lf 855787295844155546) (lf 999917878962176150)) (node (node (lf 1302663) (lf 132507057856721) (lf 1302663) (lf 1302663)) (node (lf 3837174991453258285064) (lf 15301640209) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 17248526521) (lf 121510733455517)) (node (node (lf 47832447049751) (lf 141304359002337) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819243183) (lf 119859250413626) (lf 12819243183) (lf 12819243183)) (lf 15637995717) (lf 53332622835744)) (node (node (lf 4093878299) (lf 3244337) (lf 4093878299) (lf 4093878299)) (lf 30790016876566) (lf 14966972615) (lf 1071984270166999206))) (node (node (node (lf 172037) (lf 9298240007367613317292) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 10200743943) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665309) (lf 123709622493337)) (node (node (lf 1204243) (lf 141303956185305) (lf 1204243) (lf 1204243)) (node (lf 128104984289417) (lf 116558433779736) (lf 128104984289417) (lf 128104984289417)) (lf 13356277955) (lf 1826911)) (node (node (lf 7896026202252887867526) (lf 17249018081) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132503030849709) (lf 139652204838996) (lf 132503030849709) (lf 132503030849709)) (lf 1044953874766020744) (lf 9445746397716005126304)) (node (node (lf 14832607389) (lf 3211591) (lf 14832607389) (lf 14832607389)) (lf 31339772813353) (lf 132506252353741) (lf 132506789404901))) (node (node (node (lf 1122313) (lf 132507192058063) (lf 1122313) (lf 1122313)) (node (lf 25841275035683) (lf 15033171975) (lf 25841275035683) (lf 25841275035683)) (lf 69823216672815) (lf 121510733373595)) (node (node (lf 29139004465171) (lf 2072701) (lf 29139004465171) (lf 29139004465171)) (node (lf 102816082649251) (lf 123156577386536) (lf 102816082649251) (lf 102816082649251)) (lf 11953940561512599404548) (lf 105785658223678075989245982)) (node (node (lf 119307817394327) (lf 3260685) (lf 119307817394327) (lf 119307817394327)) (node (lf 12550824099) (lf 125359358771296) (lf 12550824099) (lf 12550824099)) (lf 5436448843) (lf 57181383196708)) (node (node (lf 12819095707) (lf 3285391) (lf 12819095707) (lf 12819095707)) (lf 16711622839) (lf 6174711828) (lf 16712081641))) (node (node (node (lf 1286277) (lf 62129722499121) (lf 1286277) (lf 1286277)) (node (lf 127005338443943) (lf 11274616849) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866543) (lf 68725718605909)) (node (node (lf 99516339658901) (lf 8523735135) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686309) (lf 136351522422836) (lf 11879686309) (lf 11879686309)) (lf 56630687948871) (lf 140202699579551)) (node (node (lf 10404369013426501156891) (lf 3162395) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103916265447589) (lf 138554572243056) (lf 103916265447589) (lf 103916265447589)) (lf 15906611405) (lf 1062975421309026468)) (node (node (lf 15100813471) (lf 10201636888) (lf 15100813471) (lf 15100813471)) (lf 34638710399003) (lf 1761367) (lf 130857723248810)))) (node (node (node (node (lf 1204357) (lf 16980484325) (lf 1204357) (lf 1204357)) (node (lf 24741763391523) (lf 15436128358) (lf 24741763391523) (lf 24741763391523)) (lf 33539064504365) (lf 123709622509781)) (node (node (lf 1695903) (lf 141303419314353) (lf 1695903) (lf 1695903)) (node (lf 101716168335525) (lf 16107044881) (lf 101716168335525) (lf 101716168335525)) (lf 17248493745) (lf 139103322218709)) (node (node (lf 87421443301523) (lf 17249067257) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 131953878499386) (lf 16040452267) (lf 16040452267)) (lf 15637995657) (lf 141302345490653)) (node (node (lf 4093878293) (lf 3309885) (lf 4093878293) (lf 4093878293)) (lf 101717107957911) (lf 1712209) (lf 1071983720075411622))) (node (node (node (lf 1220741) (lf 62129856897071) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 12080021511) (lf 125905692565667) (lf 125905692565667)) (lf 12685058221) (lf 16711950553)) (node (node (lf 10403094675) (lf 140754200363192) (lf 10403094675) (lf 10403094675)) (node (lf 8560081976655523119240) (lf 125354526933016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 53332690034719)) (node (node (lf 18143619768341) (lf 3187075) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879686313) (lf 126458199326806) (lf 11879686313) (lf 11879686313)) (lf 113813212455107) (lf 1876195)) (node (node (lf 4228128799) (lf 3162443) (lf 4228128799) (lf 4228128799)) (lf 66524279136297) (lf 14698586323) (lf 136905372803303))) (node (node (node (lf 6198790635083801870468) (lf 17114718439) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628003282983) (lf 15435874311) (lf 56628003282983) (lf 56628003282983)) (lf 12819325111) (lf 120410684874907)) (node (node (lf 46731190542357) (lf 68726725247036) (lf 46731190542357) (lf 46731190542357)) (node (lf 837765199746654370) (lf 136350717116456) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111747289283) (lf 123710025195679)) (node (node (lf 119307280490633) (lf 3211535) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538930286629) (lf 138553498501216) (lf 33538930286629) (lf 33538930286629)) (lf 6241755205) (lf 128108474425541)) (node (node (lf 14966841503) (lf 3162491) (lf 14966841503) (lf 14966841503)) (lf 12416622761) (lf 121510330785941) (lf 9150666052579048063144))) (node (node (node (lf 1679517) (lf 508967238280806448) (lf 1679517) (lf 1679517)) (node (lf 127005875298467) (lf 12214255633) (lf 127005875298467) (lf 127005875298467)) (lf 9371806279240076607646) (lf 53332555767837)) (node (node (lf 6641530511650192507012) (lf 69826371108926) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906218149) (lf 116560447045686) (lf 15906218149) (lf 15906218149)) (lf 14430036163) (lf 9371954918371161129118)) (node (node (lf 120407060603027) (lf 3244321) (lf 120407060603027) (lf 120407060603027)) (node (lf 6936804533563976614036) (lf 139654889193596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6376005711) (lf 60480119693382)) (node (node (lf 15100813465) (lf 12080685108) (lf 15100813465) (lf 15100813465)) (lf 105016045559987) (lf 5839044630) (lf 130857051963562)))) (node (node (node (node (lf 1335431) (lf 16980484269) (lf 1335431) (lf 1335431)) (node (lf 55528357404707) (lf 16644087928) (lf 55528357404707) (lf 55528357404707)) (lf 68723570810909) (lf 15101272279)) (node (node (lf 139273) (lf 9445818464107209818288) (lf 139273) (lf 139273)) (node (lf 128104984289447) (lf 16912449553) (lf 128104984289447) (lf 128104984289447)) (lf 1153025970829459632) (lf 139103053717709)) (node (node (lf 118208171548823) (lf 141304224751857) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 117661971955796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14564237449) (lf 123710025113761)) (node (node (lf 10537361557) (lf 3350935) (lf 10537361557) (lf 10537361557)) (lf 105015642841239) (lf 12396644407632502292496) (lf 57731273498665))) (node (node (node (lf 73735) (lf 69826438291503) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 12482723847) (lf 125906229469349) (lf 125906229469349)) (lf 16980091037) (lf 9150593986187843240088)) (node (node (lf 12013723795) (lf 1153058409375531192) (lf 12013723795) (lf 12013723795)) (node (lf 1400875) (lf 138548666662936) (lf 1400875) (lf 1400875)) (lf 15235375299) (lf 69825498701903)) (node (node (lf 252215324504653832) (lf 3326211) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 8855234388183685070992) (lf 139652339056726) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13758980291) (lf 15504007363)) (node (node (lf 6375596055) (lf 3342673) (lf 6375596055) (lf 6375596055)) (lf 66524279119897) (lf 14430134467) (lf 136904835915945))) (node (node (node (lf 368645) (lf 17114718383) (lf 368645) (lf 368645)) (node (lf 56628540137507) (lf 16643981319) (lf 56628540137507) (lf 56628540137507)) (lf 12819292335) (lf 990912328639266970)) (node (node (lf 83418980732527781374738436) (lf 139104127525053) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315267629) (lf 102266661453876) (lf 7315267629) (lf 7315267629)) (lf 15369609413) (lf 140202833862863)) (node (node (lf 7969822190145161576596) (lf 3326223) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 32989107363860) (lf 136354743648356) (lf 32989107363860) (lf 32989107363860)) (lf 13758980293) (lf 130307766132933)) (node (node (lf 53328528793625) (lf 3342715) (lf 53328528793625) (lf 53328528793625)) (lf 136901614280873) (lf 119311307415701) (lf 15906660555))) (node (node (node (lf 385041) (lf 141303419363565) (lf 385041) (lf 385041)) (node (lf 8486322024707362447494) (lf 14227767313) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 17248542909) (lf 68725718556701)) (node (node (lf 30238247673875) (lf 140203773386943) (lf 30238247673875) (lf 30238247673875)) (node (lf 3288719399) (lf 125356540198966) (lf 3288719399) (lf 3288719399)) (lf 15503909063) (lf 53332690051153)) (node (node (lf 120409073901723) (lf 3227941) (lf 120409073901723) (lf 120409073901723)) (lf 846776247694688404) (lf 7449862223) (lf 131407277777123)) (node (node (lf 23092294615075) (lf 12483338298) (lf 23092294615075) (lf 23092294615075)) (lf 103916399648923) (lf 122610110881991) (lf 62129722662957)))) (node (node (node (node (lf 1597603) (lf 139104396091597) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 17046741118) (lf 55528894308389) (lf 55528894308389)) (lf 12685107373) (lf 14564384921)) (node (node (lf 1187977) (lf 1859763) (lf 1187977) (lf 1187977)) (node (lf 101716705222821) (lf 92369177608216) (lf 101716705222821) (lf 101716705222821)) (lf 1153024871049330848) (lf 9298167940976811344028)) (node (node (lf 118209782145171) (lf 17249050865) (lf 118209782145171) (lf 118209782145171)) (node (lf 11215841098488869093392) (lf 126458065109076) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1044953874766020804) (lf 123709890896033)) (node (node (lf 12684894365) (lf 3260741) (lf 12684894365) (lf 12684894365)) (lf 828762948696850582) (lf 16174948559) (lf 66528037642341))) (node (node (node (lf 1122439) (lf 17114734831) (lf 1122439) (lf 1122439)) (node (lf 8412526037914533249156) (lf 14362001415) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1564735) (lf 122610379350219)) (node (node (lf 7748434236364146507923) (lf 1040475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745468587) (lf 102265856147496) (lf 11745468587) (lf 11745468587)) (lf 55530505150531) (lf 52232909938719)) (node (node (lf 84122774184073) (lf 3227913) (lf 84122774184073) (lf 84122774184073)) (node (lf 12148170899) (lf 131956025983066) (lf 12148170899) (lf 12148170899)) (lf 14698537163) (lf 1876069)) (node (node (lf 10805829783) (lf 3342687) (lf 10805829783) (lf 10805829783)) (lf 101717107974297) (lf 8043744303020015894674) (lf 132506789388457))) (node (node (node (lf 9887797121271134814212) (lf 1974385) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218610196643) (lf 17046683655) (lf 96218610196643) (lf 96218610196643)) (lf 17114325151) (lf 53332555817037)) (node (node (lf 117108257235091) (lf 1153060608667254972) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686315) (lf 123157382692916) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 122610245099679)) (node (node (lf 1269787) (lf 3277077) (lf 1269787) (lf 1269787)) (node (lf 103916265447603) (lf 136354877866086) (lf 103916265447603) (lf 103916265447603)) (lf 14832771277) (lf 1062977070778040516)) (node (node (lf 10805829789) (lf 1187845) (lf 10805829789) (lf 10805829789)) (lf 16711622809) (lf 990910679573217428) (lf 16040878251))) (node (node (node (lf 9961593105864873607174) (lf 132507192074417) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 22542605918217) (lf 14630469649) (lf 22542605918217) (lf 22542605918217)) (lf 12819243169) (lf 139103322218715)) (node (node (lf 47832447000599) (lf 1153061708313116862) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468967) (lf 138550679928886) (lf 7449468967) (lf 7449468967)) (lf 127008023109831) (lf 53332622934096)) (node (node (lf 981886983952629915) (lf 3309863) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638441930775) (lf 16040730831) (lf 131407143526599)) (node (node (lf 15235063971) (lf 14362386518) (lf 15235063971) (lf 15235063971)) (lf 105015911211163) (lf 118211661586583) (lf 68726792429613))))) (node (node (node (node (node (lf 548883) (lf 16980517101) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 15301640197) (lf 15235113123) (lf 15235113123)) (lf 846779546229620890) (lf 972895731106496662)) (node (node (lf 1433735) (lf 132507057856689) (lf 1433735) (lf 1433735)) (node (lf 3837174995301750325256) (lf 15302008932) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 12685025441) (lf 139103053766861)) (node (node (lf 84022336846697872777953286) (lf 17249067261) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040468655) (lf 123157785346106) (lf 16040468655) (lf 16040468655)) (lf 14564335815) (lf 53332488618016)) (node (node (lf 2214830101) (lf 3309873) (lf 2214830101) (lf 2214830101)) (lf 279253966913847318) (lf 16040714439) (lf 8781695141208057757862))) (node (node (node (lf 303109) (lf 1957999) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 10201653272) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021045) (lf 16711885013)) (node (node (lf 1543675923) (lf 141303956185273) (lf 1543675923) (lf 1543675923)) (node (lf 128105521160329) (lf 117657945423896) (lf 128105521160329) (lf 128105521160329)) (lf 13624713411) (lf 53332690034775)) (node (node (lf 7896026205551489900678) (lf 17248952545) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11879702697) (lf 119861129461846) (lf 11879702697) (lf 11879702697)) (lf 1044953874766004360) (lf 9445746397715736690848)) (node (node (lf 8117414157133615939732) (lf 3227975) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339772813337) (lf 16175079633) (lf 136904835916005))) (node (node (node (lf 9739988966106397196292) (lf 132507192058031) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 30239321546787) (lf 15033491552) (lf 30239321546787) (lf 30239321546787)) (lf 69823216672799) (lf 122610245066955)) (node (node (lf 46731190509587) (lf 8389501021) (lf 46731190509587) (lf 46731190509587)) (node (lf 11745452195) (lf 125355600674856) (lf 11745452195) (lf 11745452195)) (lf 13758931139) (lf 123710025195735)) (node (node (lf 119309428007063) (lf 3293453) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550824083) (lf 126458870415456) (lf 12550824083) (lf 12550824083)) (lf 5436448837) (lf 59380406452260)) (node (node (lf 14966579355) (lf 3309935) (lf 14966579355) (lf 14966579355)) (lf 101717107875993) (lf 5704810516) (lf 136905372803241))) (node (node (node (lf 1417349) (lf 508967238281003088) (lf 1417349) (lf 1417349)) (node (lf 127005875314855) (lf 11275477032) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866527) (lf 51133398294557)) (node (node (lf 117108525703317) (lf 8523735103) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685025453) (lf 138550545711156) (lf 12685025453) (lf 12685025453)) (lf 12027664488512300269574) (lf 9371954918371161194702)) (node (node (lf 102815008792731) (lf 3195163) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447573) (lf 139654083887216) (lf 103916265447573) (lf 103916265447573)) (lf 8707854109071898132676) (lf 1062977070777794724)) (node (node (lf 10805813401) (lf 11274616837) (lf 10805813401) (lf 10805813401)) (lf 4228358203) (lf 52232641372183) (lf 1071986468854513834)))) (node (node (node (node (lf 1335429) (lf 15906676941) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 16107044869) (lf 29139809902627) (lf 29139809902627)) (lf 33539064504349) (lf 14564384981)) (node (node (lf 1695919) (lf 9445818464107210014928) (lf 1695919) (lf 1695919)) (node (lf 92919941079177) (lf 16107315312) (lf 92919941079177) (lf 92919941079177)) (lf 17248493729) (lf 123709890928797)) (node (node (lf 100615582834835) (lf 141304358904033) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226791) (lf 136351925076026) (lf 12819226791) (lf 12819226791)) (lf 14564335813) (lf 141302345490649)) (node (node (lf 6241361941) (lf 3211583) (lf 6241361941) (lf 6241361941)) (lf 105015777091735) (lf 53331750412365) (lf 1908841))) (node (node (node (lf 1351813) (lf 69826572574799) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 12080701492) (lf 125906229436579) (lf 125906229436579)) (lf 12685058205) (lf 15101272217)) (node (node (lf 12013707411) (lf 140754200232120) (lf 12013707411) (lf 12013707411)) (node (lf 8560118005452542083208) (lf 126454038577176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14161600707) (lf 53332690001999)) (node (node (lf 13745439023113) (lf 3195139) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030833321) (lf 131955757547606) (lf 132503030833321) (lf 132503030833321)) (lf 120410416455883) (lf 15369789635)) (node (node (lf 6375612447) (lf 3342667) (lf 6375612447) (lf 6375612447)) (lf 66524279136281) (lf 14295916739) (lf 16175145191))) (node (node (node (lf 237585) (lf 16040911055) (lf 237585) (lf 237585)) (node (lf 56628540153895) (lf 15436144742) (lf 56628540153895) (lf 56628540153895)) (lf 12819325103) (lf 999920078253867210)) (node (node (lf 46732801155093) (lf 141304224653533) (lf 46732801155093) (lf 46732801155093)) (node (lf 1417261) (lf 138549740404776) (lf 1417261) (lf 1417261)) (lf 125907840311491) (lf 123710025162959)) (node (node (lf 119309428007061) (lf 3244303) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339638464533) (lf 139653010145376) (lf 31339638464533) (lf 31339638464533)) (lf 7315497029) (lf 128108474425509)) (node (node (lf 8191210140627843104918) (lf 3187075) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12416622745) (lf 117112149942421) (lf 16040960227))) (node (node (node (lf 1679533) (lf 508967238012370992) (lf 1679533) (lf 1679533)) (node (lf 127005875364007) (lf 12215001142) (lf 127005875364007) (lf 127005875364007)) (lf 12819341497) (lf 68725987057741)) (node (node (lf 7822122132367603810436) (lf 141304358887647) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906349229) (lf 117659958689846) (lf 15906349229) (lf 15906349229)) (lf 15503777987) (lf 9371954918370892693662)) (node (node (lf 120409073885339) (lf 3277089) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163571364) (lf 7449747535) (lf 60480119693350)) (node (node (lf 8264866511433774596240) (lf 12214255621) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105016045559979) (lf 51682885550102) (lf 1941613)))) (node (node (node (node (lf 1597575) (lf 139104396091621) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 16912449541) (lf 55528894275619) (lf 55528894275619)) (lf 11658617006051033448476) (lf 136904298930391)) (node (node (lf 270353) (lf 9445818464106941382832) (lf 270353) (lf 270353)) (node (lf 101716168335497) (lf 16912621692) (lf 101716168335497) (lf 101716168335497)) (lf 1153025970829459616) (lf 139103053717661)) (node (node (lf 118209782161559) (lf 141304224751841) (lf 118209782161559) (lf 118209782161559)) (node (lf 1450033) (lf 119860995244116) (lf 1450033) (lf 1450033)) (lf 15637979273) (lf 141302345490593)) (node (node (lf 12684861595) (lf 3178821) (lf 12684861595) (lf 12684861595)) (lf 105015642742935) (lf 12396716465226540220432) (lf 66528037642343))) (node (node (node (lf 188423) (lf 13503521126143398363182) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 12483354682) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971885) (lf 1794139)) (node (node (lf 14161207443) (lf 1040509) (lf 14161207443) (lf 14161207443)) (node (lf 32438747488291) (lf 139648178307096) (lf 32438747488291) (lf 32438747488291)) (lf 8338874188302428700867) (lf 69825498701855)) (node (node (lf 252219172996694024) (lf 3350935) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 12282405043) (lf 123159932829786) (lf 12282405043) (lf 12282405043)) (lf 14698520779) (lf 15504007331)) (node (node (lf 6375858207) (lf 3342685) (lf 6375858207) (lf 6375858207)) (lf 66524279021593) (lf 14430134419) (lf 15638257833))) (node (node (node (lf 368669) (lf 140203773452495) (lf 368669) (lf 368669)) (node (lf 56628540203047) (lf 16644104312) (lf 56628540203047) (lf 56628540203047)) (lf 12819292319) (lf 999919527894007962)) (node (node (lf 83418980840616371454885892) (lf 140754468831452) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4094009381) (lf 116560312827956) (lf 4094009381) (lf 4094009381)) (lf 15369674949) (lf 140202833862815)) (node (node (lf 7969822186296669536392) (lf 3178773) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 30789882642452) (lf 138553766936676) (lf 30789882642452) (lf 30789882642452)) (lf 14832738507) (lf 130307766132901)) (node (node (lf 53328528777241) (lf 1105925) (lf 53328528777241) (lf 53328528777241)) (lf 136901614280857) (lf 121510330671253) (lf 15906660523))) (node (node (node (lf 647185) (lf 132507192107217) (lf 647185) (lf 647185)) (node (lf 8486322024707295297670) (lf 14228267092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12819308721) (lf 105181121531399715726917660)) (node (node (lf 47830433718291) (lf 140754603065566) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228259887) (lf 126456051843126) (lf 4228259887) (lf 4228259887)) (lf 118211393151171) (lf 53332690051105)) (node (node (lf 120409073868947) (lf 3162407) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163456660) (lf 14027448523) (lf 128108608643271)) (node (node (lf 11208532131) (lf 14227767301) (lf 11208532131) (lf 11208532131)) (lf 103916399583387) (lf 122610110881943) (lf 68727060930637)))) (node (node (node (node (lf 873787397950718084) (lf 139104396091565) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894341157) (lf 1187847) (lf 55528894341157) (lf 55528894341157)) (lf 12685107357) (lf 136903762043033)) (node (node (lf 1319057) (lf 1728691) (lf 1319057) (lf 1319057)) (node (lf 97318121808009) (lf 98966247473176) (lf 97318121808009) (lf 97318121808009)) (lf 1597507) (lf 9298167940976811278492)) (node (node (lf 118209782210711) (lf 17249050849) (lf 118209782210711) (lf 118209782210711)) (node (lf 11216124826914795126800) (lf 131955623329876) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 972891882010476680) (lf 9445746397716005191888)) (node (node (lf 14832378013) (lf 3293509) (lf 14832378013) (lf 14832378013)) (lf 855785096552431766) (lf 132506252353743) (lf 62129454227497))) (node (node (node (lf 1237127) (lf 16175194319) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 14362402902) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 34638576148527) (lf 122610379350171)) (node (node (lf 1220629) (lf 1040443) (lf 1220629) (lf 1220629)) (node (lf 102815948431523) (lf 116559507521576) (lf 102815948431523) (lf 102815948431523)) (lf 55531042021443) (lf 69825364418639)) (node (node (lf 101715094462613) (lf 3178765) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550856883) (lf 136354072559706) (lf 12550856883) (lf 12550856883)) (lf 14698504387) (lf 59930162274341)) (node (node (lf 12819112095) (lf 3178861) (lf 12819112095) (lf 12819112095)) (lf 136901614297269) (lf 1744981) (lf 16712016101))) (node (node (node (lf 1286289) (lf 62129856946257) (lf 1286289) (lf 1286289)) (node (lf 100616656707747) (lf 17046757502) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309487) (lf 68725987057755)) (node (node (lf 99516339626131) (lf 139104060407996) (lf 99516339626131) (lf 99516339626131)) (node (lf 11611234469) (lf 125356405981236) (lf 11611234469) (lf 11611234469)) (lf 47834057990211) (lf 140202699612367)) (node (node (lf 32437539397651) (lf 3211543) (lf 32437539397651) (lf 32437539397651)) (node (lf 101716973740181) (lf 138553901154406) (lf 101716973740181) (lf 101716973740181)) (lf 15906513101) (lf 1062977070778040484)) (node (node (lf 123705863954589) (lf 1089553) (lf 123705863954589) (lf 123705863954589)) (lf 136901614182553) (lf 972894631594852500) (lf 16040681643))) (node (node (node (lf 1302673) (lf 141303419363505) (lf 1302673) (lf 1302673)) (node (lf 26940786663433) (lf 14630920282) (lf 26940786663433) (lf 26940786663433)) (lf 17248542897) (lf 123709890977949)) (node (node (lf 30238650327059) (lf 140203706269886) (lf 30238650327059) (lf 30238650327059)) (node (lf 7449600047) (lf 139650191573046) (lf 7449600047) (lf 7449600047)) (lf 8486466157489704943750) (lf 436900847076114464)) (node (node (lf 981886983818403986) (lf 3309867) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638307581975) (lf 13893198023) (lf 127008828350631)) (node (node (lf 11476983971) (lf 14630469637) (lf 11476983971) (lf 11476983971)) (lf 102816351084699) (lf 122609976533143) (lf 13429734148748914294828))))) (node (node (node (node (node (lf 548899) (lf 16175177933) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 15301910628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 855786745484361882) (lf 999917878962077846)) (node (node (lf 1695879) (lf 141303419347153) (lf 1695879) (lf 1695879)) (node (lf 3837174995301750308872) (lf 15435874321) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 17248526513) (lf 139103053766813)) (node (node (lf 84023517438318590189256710) (lf 141304358969585) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11745452199) (lf 125356808634426) (lf 11745452199) (lf 11745452199)) (lf 15638077639) (lf 123710025212121)) (node (node (lf 4093911069) (lf 3326257) (lf 4093911069) (lf 4093911069)) (lf 34088551759894) (lf 16040845519) (lf 1044962122311188646))) (node (node (node (lf 565253) (lf 69826572574823) (lf 565253) (lf 565253)) (node (lf 125905424130211) (lf 11274616839) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021037) (lf 14564368537)) (node (node (lf 14295127719955) (lf 136904835801273) (lf 14295127719955) (lf 14295127719955)) (node (lf 6789194545579406164104) (lf 119856968712216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14161584323) (lf 53332690034767)) (node (node (lf 7896026205551422750854) (lf 9482770506747171700960) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030849705) (lf 123159664394326) (lf 132503030849705) (lf 132503030849705)) (lf 1663051) (lf 9445746396616225063072)) (node (node (lf 1302559) (lf 3260743) (lf 1302559) (lf 1302559)) (lf 66524279136309) (lf 8855446076609906966672) (lf 15638257893))) (node (node (node (lf 9740061023700435124228) (lf 140203907735759) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56627600613411) (lf 15301640199) (lf 56627600613411) (lf 56627600613411)) (lf 11732412989545260630046) (lf 122610245066907)) (node (node (lf 46732801122323) (lf 8389500989) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550791339) (lf 126455112319016) (lf 12550791339) (lf 12550791339)) (lf 14295802051) (lf 123710025195727)) (node (node (lf 88520954912905) (lf 3326221) (lf 88520954912905) (lf 88520954912905)) (node (lf 6863008549520194945170) (lf 131956428636256) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 6241787981) (lf 486445941139210276)) (node (node (lf 12819095703) (lf 3342703) (lf 12819095703) (lf 12819095703)) (lf 136901614297257) (lf 50583239688212) (lf 16175145129))) (node (node (node (lf 1679493) (lf 508967238281003056) (lf 1679493) (lf 1679493)) (node (lf 100617059360931) (lf 12080021521) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833775) (lf 53332555767885)) (node (node (lf 117110136316053) (lf 8523604031) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906250925) (lf 139650057355316) (lf 15906250925) (lf 15906250925)) (lf 12027736546106338197510) (lf 8265145767599913156766)) (node (node (lf 120407194837147) (lf 3178785) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973625493) (lf 138555109113976) (lf 101716973625493) (lf 101716973625493)) (lf 1695823) (lf 1892455)) (node (node (lf 123705863938201) (lf 11275378728) (lf 123705863938201) (lf 123705863938201)) (lf 4094124075) (lf 6308945990) (lf 130857723052202)))) (node (node (node (node (lf 1597573) (lf 15906676909) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 16107217008) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860085) (lf 136903762043093)) (node (node (lf 927837191354318982) (lf 9445818464107210014896) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104447402149) (lf 16643981329) (lf 128104447402149) (lf 128104447402149)) (lf 17248428193) (lf 139103322218701)) (node (node (lf 118207768879251) (lf 17249067249) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452263) (lf 138550948364346) (lf 16040452263) (lf 16040452263)) (lf 15638077637) (lf 123710025179297)) (node (node (lf 6241624093) (lf 3277119) (lf 6241624093) (lf 6241624093)) (lf 101717107859607) (lf 62128917192783) (lf 62129454243941))) (node (node (node (lf 1613957) (lf 69826572574767) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 12214255623) (lf 99517413531813) (lf 99517413531813)) (lf 16980091061) (lf 136904298930329)) (node (node (lf 14161191059) (lf 136904768684216) (lf 14161191059) (lf 14161191059)) (node (lf 8560118009301034123400) (lf 131951596797976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15235342531) (lf 69825498701911)) (node (node (lf 18143619751945) (lf 3219847) (lf 18143619751945) (lf 18143619751945)) (node (lf 16174686381) (lf 136353804124246) (lf 16174686381) (lf 16174686381)) (lf 13893214411) (lf 15369789603)) (node (node (lf 4228112411) (lf 3178833) (lf 4228112411) (lf 4228112411)) (lf 31339638497305) (lf 14295916691) (lf 132506789404841))) (node (node (node (lf 368657) (lf 16040911023) (lf 368657) (lf 368657)) (node (lf 30239724199971) (lf 16107044871) (lf 30239724199971) (lf 30239724199971)) (lf 12819325087) (lf 999920078253867162)) (node (node (lf 46732801187861) (lf 141304224653501) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703013) (lf 139649252048936) (lf 3288703013) (lf 3288703013)) (lf 125908377182403) (lf 140202833862871)) (node (node (lf 6789122479188201341064) (lf 3260687) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661720085) (lf 126459138850916) (lf 33538661720085) (lf 33538661720085)) (lf 7315628109) (lf 130307497681093)) (node (node (lf 1318945) (lf 3219847) (lf 1318945) (lf 1318945)) (lf 16711622837) (lf 121510599237829) (lf 16040960203))) (node (node (node (lf 918828892453732484) (lf 508966138500743216) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6715398561535624495238) (lf 12482723857) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12819341489) (lf 68725987057693)) (node (node (lf 7822230220957683957892) (lf 141304358887615) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8707709976289488486564) (lf 119858981978166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14430101703) (lf 9371950412022486253726)) (node (node (lf 102815008776339) (lf 3178789) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571348) (lf 6375989319) (lf 57181517430822)) (node (node (lf 1335331) (lf 12214902838) (lf 1335331) (lf 1335331)) (lf 105016045559963) (lf 119311441748167) (lf 68727060930661)))) (node (node (node (node (lf 1335443) (lf 132507057823949) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 16912523388) (lf 29140078370853) (lf 29140078370853)) (lf 11658900734477227884572) (lf 123709622509721)) (node (node (lf 401425) (lf 9445818463007429755056) (lf 401425) (lf 401425)) (node (lf 128105521160359) (lf 17046683665) (lf 128105521160359) (lf 128105521160359)) (lf 1153025970829394080) (lf 9298167940976811344076)) (node (node (lf 100615985488019) (lf 17249050873) (lf 100615985488019) (lf 100615985488019)) (node (lf 62125695688745) (lf 123159530176596) (lf 62125695688745) (lf 62125695688745)) (lf 15638143185) (lf 141302345474265)) (node (node (lf 14832345243) (lf 3195205) (lf 14832345243) (lf 14832345243)) (lf 855785096552530086) (lf 14027448525) (lf 62129454243881))) (node (node (node (lf 319495) (lf 13503584176538181550126) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 14227767303) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971869) (lf 423388948615217178)) (node (node (lf 12013756563) (lf 1024091) (lf 12013756563) (lf 12013756563)) (node (lf 1342104577880981547) (lf 98967321215016) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 1613893) (lf 52232909938767)) (node (node (lf 252219172996677640) (lf 3178761) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 12550840499) (lf 125358956118106) (lf 12550840499) (lf 12550840499)) (lf 120410416439491) (lf 1859779)) (node (node (lf 3468267126628559306774) (lf 3211615) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 12416639157) (lf 14698569923) (lf 136905372803301))) (node (node (node (lf 630813) (lf 140203773452463) (lf 630813) (lf 630813)) (node (lf 88858040197222780681601030) (lf 16912449543) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 17114325175) (lf 1810525)) (node (node (lf 86321931657363) (lf 140754468831420) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234853) (lf 117659824472116) (lf 7315234853) (lf 7315234853)) (lf 125908377247941) (lf 122610245099727)) (node (node (lf 7969822190145161576584) (lf 3195157) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 32988905898004) (lf 139653278580836) (lf 32988905898004) (lf 32988905898004)) (lf 15906480331) (lf 128108474179749)) (node (node (lf 10625473221738958618640) (lf 1089543) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12416524441) (lf 990910679573217476) (lf 15906463915))) (node (node (node (lf 647199) (lf 132507192107185) (lf 647199) (lf 647199)) (node (lf 1384489) (lf 14362001425) (lf 1384489) (lf 1384489)) (lf 12819308705) (lf 123709890978005)) (node (node (lf 30238650343447) (lf 140754603065534) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449485359) (lf 131953610063926) (lf 7449485359) (lf 7449485359)) (lf 127007486173379) (lf 53332689952801)) (node (node (lf 837756402579759250) (lf 3211559) (lf 837756402579759250) (lf 837756402579759250)) (lf 1499191) (lf 14027448519) (lf 131407277777095)) (node (node (lf 11476967587) (lf 14228168788) (lf 11476967587) (lf 11476967587)) (lf 105015911276715) (lf 122609976631495) (lf 68727060930605)))) (node (node (node (node (lf 1089541) (lf 139104127590605) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 1105937) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16980091067) (lf 15101272277)) (node (node (lf 1450129) (lf 15168323762) (lf 1450129) (lf 1450129)) (node (lf 128104984289445) (lf 100065759117336) (lf 128104984289445) (lf 128104984289445)) (lf 4765294659) (lf 9298154428528259072156)) (node (node (lf 6715326495144419672198) (lf 141303956250849) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97318524526761) (lf 136353669906516) (lf 97318524526761) (lf 97318524526761)) (lf 1044949476048404616) (lf 8302034753247350751392)) (node (node (lf 12684861589) (lf 3342661) (lf 12684861589) (lf 12684861589)) (lf 855784546461073558) (lf 15101206733) (lf 66527500738601))) (node (node (node (lf 1368199) (lf 16175194287) (lf 1368199) (lf 1368199)) (node (lf 8412526040113757855876) (lf 14630469639) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 34638576148511) (lf 121510733439179)) (node (node (lf 29138736029715) (lf 745531) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234467) (lf 117659019165736) (lf 11611234467) (lf 11611234467)) (lf 55531042086981) (lf 69825364418591)) (node (node (lf 119307280507029) (lf 3195149) (lf 119307280507029) (lf 119307280507029)) (node (lf 12282388643) (lf 138553095848026) (lf 12282388643) (lf 12282388643)) (lf 981897982156300482) (lf 59380608049220)) (node (node (lf 14966595743) (lf 3309933) (lf 14966595743) (lf 14966595743)) (lf 12416639145) (lf 51132995510293) (lf 136904835899561))) (node (node (node (lf 1417361) (lf 62129856946225) (lf 1417361) (lf 1417361)) (node (lf 127004935774371) (lf 10200743953) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309471) (lf 53332555816989)) (node (node (lf 117108525670547) (lf 1153060608667254972) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992683) (lf 126455917625396) (lf 12684992683) (lf 12684992683)) (lf 56630151012419) (lf 140202699612319)) (node (node (lf 32437673615379) (lf 3227927) (lf 32437673615379) (lf 32437673615379)) (node (lf 103915996995749) (lf 139653412798566) (lf 103915996995749) (lf 103915996995749)) (lf 14832738501) (lf 8707908163813707907236)) (node (node (lf 10805829785) (lf 1187973) (lf 10805829785) (lf 10805829785)) (lf 9150418326558640242840) (lf 990909030104334484) (lf 15235375275))) (node (node (node (lf 1433745) (lf 132507191877809) (lf 1433745) (lf 1433745)) (node (lf 2066251531580122365960) (lf 15033171985) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 17248542881) (lf 121510733455565)) (node (node (lf 47830836371475) (lf 141304359002361) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879702699) (lf 116560715481146) (lf 11879702699) (lf 11879702699)) (lf 14027382981) (lf 53332622934048)) (node (node (lf 981886983952621714) (lf 3178801) (lf 981886983952621714) (lf 981886983952621714)) (lf 34088619008038) (lf 14966972619) (lf 131407143297191)) (node (node (lf 12013854883) (lf 14630821978) (lf 12013854883) (lf 12013854883)) (lf 855787295844221098) (lf 999917878962176198) (lf 13429788193594314162220))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16175177901) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 15435874309) (lf 1351717) (lf 1351717)) (lf 1548349) (lf 999917328870719638)) (node (node (lf 1433759) (lf 141303419347121) (lf 1433759) (lf 1433759)) (node (lf 97318121824421) (lf 15436226662) (lf 97318121824421) (lf 97318121824421)) (lf 17248526497) (lf 123709890928845)) (node (node (lf 84023517546408279781031942) (lf 141304358969569) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226795) (lf 126456320278586) (lf 12819226795) (lf 12819226795)) (lf 15638143175) (lf 123710025212113)) (node (node (lf 6241394717) (lf 3277117) (lf 6241394717) (lf 6241394717)) (lf 105015777091763) (lf 8781650092566125297862) (lf 1071984270166769830))) (node (node (node (lf 1122437) (lf 62129856897103) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 11275395112) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021021) (lf 136903762026649)) (node (node (lf 10134659219) (lf 140754200363224) (lf 10134659219) (lf 10134659219)) (node (lf 8560118009301034123428) (lf 123155503644696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15235326147) (lf 69825498701915)) (node (node (lf 1253401) (lf 3162371) (lf 1253401) (lf 1253401)) (node (lf 16174686383) (lf 125358687682646) (lf 16174686383) (lf 16174686383)) (lf 1486237360290627659) (lf 15504023779)) (node (node (lf 2214846487) (lf 3342663) (lf 2214846487) (lf 2214846487)) (lf 31339772715033) (lf 14430150867) (lf 128108608659625))) (node (node (node (lf 11342651529) (lf 140203907735727) (lf 11342651529) (lf 11342651529)) (node (lf 30239724216359) (lf 15301927012) (lf 30239724216359) (lf 30239724216359)) (lf 11732696719070832476190) (lf 122610245001371)) (node (node (lf 29139004497941) (lf 8389369917) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550758563) (lf 131952670539816) (lf 12550758563) (lf 12550758563)) (lf 15369543875) (lf 140202833862875)) (node (node (lf 119307817394325) (lf 3162383) (lf 119307817394325) (lf 119307817394325)) (node (lf 1482805) (lf 136354475212896) (lf 1482805) (lf 1482805)) (lf 7315529805) (lf 130307766132963)) (node (node (lf 14966579351) (lf 3252619) (lf 14966579351) (lf 14966579351)) (lf 136901614297241) (lf 119311307530437) (lf 16712016041))) (node (node (node (lf 1417373) (lf 4169459615997977296944) (lf 1417373) (lf 1417373)) (node (lf 127005338427555) (lf 12080783412) (lf 127005338427555) (lf 127005338427555)) (lf 140200551833759) (lf 68725987057749)) (node (node (lf 117110136348821) (lf 69826438225983) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992677) (lf 102266795671606) (lf 12684992677) (lf 12684992677)) (lf 13893165251) (lf 9371954918371161194654)) (node (node (lf 102814874558611) (lf 3211553) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996881045) (lf 139654620758136) (lf 103915996881045) (lf 103915996881045)) (lf 5436465223) (lf 61029808136231)) (node (node (lf 15100813469) (lf 12080021509) (lf 15100813469) (lf 15100813469)) (lf 4228341803) (lf 6308945942) (lf 129757540335786)))) (node (node (node (node (lf 1204359) (lf 16980484301) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 16643981317) (lf 29140078338083) (lf 29140078338083)) (lf 68723570810925) (lf 119311441764505)) (node (node (lf 1187857) (lf 8892402629997261095088) (lf 1187857) (lf 1187857)) (node (lf 101716705222823) (lf 16644186232) (lf 101716705222823) (lf 101716705222823)) (lf 855787295642878112) (lf 139103322218653)) (node (node (lf 100615985504407) (lf 17249067233) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040583343) (lf 139650460008506) (lf 16040583343) (lf 16040583343)) (lf 15638143173) (lf 141302345490641)) (node (node (lf 10805813403) (lf 3309887) (lf 10805813403) (lf 10805813403)) (lf 105015642841255) (lf 62128917192781) (lf 66527500755045))) (node (node (node (lf 1105927) (lf 69826438291535) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 12214919222) (lf 125905692598437) (lf 125905692598437)) (lf 16980091053) (lf 16711884953)) (node (node (lf 10403111059) (lf 1153058409375531192) (lf 10403111059) (lf 10403111059)) (node (lf 8560118009301034107016) (lf 136349643374616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14161633475) (lf 53332690001951)) (node (node (lf 252219172996694036) (lf 3227907) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 16174686377) (lf 138552827412566) (lf 16174686377) (lf 16174686377)) (lf 120410282221763) (lf 1892579)) (node (node (lf 4228112407) (lf 3211601) (lf 4228112407) (lf 4228112407)) (lf 66524279119913) (lf 14698602707) (lf 16712016103))) (node (node (node (lf 630801) (lf 17114718415) (lf 630801) (lf 630801)) (node (lf 56628003266595) (lf 16107233392) (lf 56628003266595) (lf 56628003266595)) (lf 17114325179) (lf 999920078253801626)) (node (node (lf 83417800140907063963435012) (lf 141304224522429) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094042157) (lf 100067638165556) (lf 4094042157) (lf 4094042157)) (lf 14295867589) (lf 123710025162911)) (node (node (lf 7969714099905612644488) (lf 3293455) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 32989107363876) (lf 131956697071716) (lf 32989107363876) (lf 32989107363876)) (lf 14027432139) (lf 130307497681061)) (node (node (lf 53328528793629) (lf 3309947) (lf 53328528793629) (lf 53328528793629)) (lf 101716973658265) (lf 121510599237781) (lf 16040960171))) (node (node (node (lf 253969) (lf 132507192107241) (lf 253969) (lf 253969)) (node (lf 8486285992611741450374) (lf 12483436602) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12819341473) (lf 68725718556749)) (node (node (lf 1237015) (lf 141304358756543) (lf 1237015) (lf 1237015)) (node (lf 1433647) (lf 123157516910646) (lf 1433647) (lf 1433647)) (lf 15503843527) (lf 1843297)) (node (node (lf 120407194820755) (lf 3195173) (lf 120407194820755) (lf 120407194820755)) (lf 828761849185206420) (lf 7449731143) (lf 495453140528185382)) (node (node (lf 2617548835) (lf 12482723845) (lf 2617548835) (lf 2617548835)) (lf 103916399648939) (lf 119311441748119) (lf 62129722662989)))) (node (node (node (node (lf 1597587) (lf 132507057823917) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 17046683653) (lf 55528357437477) (lf 55528357437477)) (lf 12685107381) (lf 16711885015)) (node (node (lf 663569) (lf 1859795) (lf 663569) (lf 663569)) (node (lf 128104447402121) (lf 17046839422) (lf 128104447402121) (lf 128104447402121)) (lf 1153025970560958624) (lf 8265136760400524181660)) (node (node (lf 118208171532435) (lf 141304224686305) (lf 118208171532435) (lf 118208171532435)) (node (lf 62125695672361) (lf 125358553464916) (lf 62125695672361) (lf 62125695672361)) (lf 15638143113) (lf 141302345474257)) (node (node (lf 10805813397) (lf 3227973) (lf 10805813397) (lf 10805813397)) (lf 855785096552530070) (lf 15101206735) (lf 66527500754985))) (node (node (node (lf 581639) (lf 16175194343) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 14228185172) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298010295745849426076) (lf 122610379350227)) (node (node (lf 14161240211) (lf 1024059) (lf 14161240211) (lf 14161240211)) (node (lf 102816082665643) (lf 100066832859176) (lf 102816082665643) (lf 102816082665643)) (lf 46734412128323) (lf 69825364451415)) (node (node (lf 88520954929301) (lf 3211529) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148170915) (lf 126458467762266) (lf 12148170915) (lf 12148170915)) (lf 13893198019) (lf 1859747)) (node (node (lf 10805829787) (lf 3318163) (lf 10805829787) (lf 10805829787)) (lf 101717107974313) (lf 14698569875) (lf 16175145189))) (node (node (node (lf 630829) (lf 9372026984762097385646) (lf 630829) (lf 630829)) (node (lf 88859811084653856798556166) (lf 16912539772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 17114325167) (lf 53332555817045)) (node (node (lf 99516071190675) (lf 140754468700348) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315365933) (lf 119858847760436) (lf 7315365933) (lf 7315365933)) (lf 8412670172895966150788) (lf 140202699612375)) (node (node (lf 7969822190145161560200) (lf 3227925) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 270246767524872212) (lf 131956831289446) (lf 270246767524872212) (lf 270246767524872212)) (lf 14027432133) (lf 130307497435301)) (node (node (lf 10625756950164884652048) (lf 1106053) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 16711622825) (lf 8117540287063797563540) (lf 16040878283))) (node (node (node (lf 647215) (lf 141303419363561) (lf 647215) (lf 647215)) (node (lf 26940786663461) (lf 14362484822) (lf 26940786663461) (lf 26940786663461)) (lf 17248542905) (lf 123709890977997)) (node (node (lf 47830836387863) (lf 140754602934462) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243495) (lf 136351656640566) (lf 4228243495) (lf 4228243495)) (lf 127008023044291) (lf 53332555735073)) (node (node (lf 981871590655615122) (lf 3227943) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638441930791) (lf 14966989007) (lf 131407277777063)) (node (node (lf 12013838499) (lf 14362001413) (lf 12013838499) (lf 12013838499)) (lf 105015911276699) (lf 122609976631447) (lf 68726792429645)))) (node (node (node (node (lf 73733) (lf 139104127590573) (lf 73733) (lf 73733)) (node (lf 88255274378863047984037892) (lf 1187975) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665325) (lf 136904298930389)) (node (node (lf 1712273) (lf 2039929) (lf 1712273) (lf 1712273)) (node (lf 128105521160357) (lf 102264782405656) (lf 128105521160357) (lf 128105521160357)) (lf 40686628405315) (lf 9298167940976408625308)) (node (node (lf 7895918115861830975622) (lf 17249018097) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879702701) (lf 138552693194836) (lf 11879702701) (lf 11879702701)) (lf 1044953874094915720) (lf 9445746397716005191840)) (node (node (lf 14832345237) (lf 3162439) (lf 14832345237) (lf 14832345237)) (lf 1515577) (lf 16174948557) (lf 66528037642281))) (node (node (node (lf 1630343) (lf 140203907735783) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 14630838362) (lf 1368103) (lf 1368103)) (lf 69823216705591) (lf 121510733439131)) (node (node (lf 46730922074131) (lf 1702429936700833850) (lf 46730922074131) (lf 46730922074131)) (node (lf 12550774955) (lf 119858042454056) (lf 12550774955) (lf 12550774955)) (lf 11953868503918561476612) (lf 105785658228184424664121374)) (node (node (lf 88520954929289) (lf 3244301) (lf 88520954929289) (lf 88520954929289)) (node (lf 12282388627) (lf 139652607492186) (lf 12282388627) (lf 12282388627)) (lf 1679437) (lf 59380608049188)) (node (node (lf 10671579287) (lf 3342701) (lf 10671579287) (lf 10671579287)) (lf 12416639129) (lf 6174711876) (lf 15638241449))) (node (node (node (lf 1679505) (lf 62129856716849) (lf 1679505) (lf 1679505)) (node (lf 100617059377319) (lf 10201735192) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866551) (lf 51133398294605)) (node (node (lf 117110136283283) (lf 2089087) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218155) (lf 131953475846196) (lf 15906218155) (lf 15906218155)) (lf 56630687883331) (lf 140202699579599)) (node (node (lf 10404224882845128286226) (lf 3277079) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 99517816152213) (lf 136355548954736) (lf 99517816152213) (lf 99517816152213)) (lf 15906480325) (lf 1044961022799544484)) (node (node (lf 123705863954585) (lf 10200743941) (lf 123705863954585) (lf 123705863954585)) (lf 1531963) (lf 990910679573102740) (lf 130857723248842))) (node (node (node (lf 1695889) (lf 141303419347177) (lf 1695889) (lf 1695889)) (node (lf 3837174995301750325284) (lf 15033573472) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 12685090993) (lf 139103053766869)) (node (node (lf 47832446984211) (lf 141304359002353) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702695) (lf 117660227125306) (lf 11879702695) (lf 11879702695)) (lf 14564253893) (lf 436900847076114464)) (node (node (lf 1286173) (lf 3211569) (lf 1286173) (lf 1286173)) (lf 34088619008022) (lf 16040714443) (lf 1071984270166999238)) (node (node (lf 15235080355) (lf 15033171973) (lf 15235080355) (lf 15235080355)) (lf 855787295844221082) (lf 8191327264458147414166) (lf 13429788191944442740780))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x24b64968bdf16952f6e1038760976702c444e4b8b88c61b8447d492d97b62d245c5892d058a0b1c15f8a7f1486280445c8bb3166614ec29c853313fe006c046806d02e60d0c3428bdc97c302ec1a94bdf889e24b45c58bdb16921f6c5e64bdb971624b416282c7057e29fc5218a01116622d45a58b330a7614e429989ff003602340368bdb02e60d0c23181a107fd2f761ff81c90c992f6e5c5892d058a0b1c53f8a43140222cc45a8b4b166614ec5e2801b177305cc3264bb7889a0ffa5c5c92d058e290c5008bb91716226c4ff8b3311722d2c5db8bd9889e0ffa5ebc0f906fd2f56125837c979f03e42f34bb79402290c49682c7171627fc59988b516922edc45c8b4b07f22f325dbca01148624b41638b8b13fe2ccc45a8b4911722d2c5dc8bce971724b416282bf14fe290c5008bb717162d2c45988b916922ccc0b8817302d602345d18b9900da1f7c34185850c952e2e5db892d058a0afc53f8a4314022e2c5a488b5166605c40b9816b178a2ebc5d1806d0c962f4e2b087de97172ee45c58bd19206235a5c5c92d176e0fec5c58bc78fb222725c5c92d14fe28040ca83f917320b1452187df174623ec0b68b8b01192ede5e8892d17722edc3298b3311722d2c45a8b49178e2f4c465844f11f12f4e5dc8bb70ca62ccc45c8b4b116a2f245a44bd1925a2ee45db8653166622e45a588b516922f3e3e78bc9920623525e3cbc711b61f3c47d4bc787ea236c3e9889c976f2ee449682c5058e0afc5db8b33117222d45a58b4917922f2c5e38bcf11de235a5e7c92d057e0b1c1628bb7166622d45a48bb911722d2c5e58bcd920623d25e5c7cf11d623525e4c8990fa6235447783fe978f1f7c46588f507ea22725dbca7f148628043288bc5169622cc5a48bb70d0a01b25dcc92d058a0b1c53f8a4314020fcc5dc8b4b083a2d2445a8b3313fe194c5e2c6dd0db602325e1c72f11392efe06285c0973f001c10d8b9e977324b41f982c7057e29fc5218a01116622e45a48b33084e01b45dbc6830ca227fe2db85b5003524b653f8a01125a27fc44b889908062edc5dc8b4b116622e45a48b33084e10943288bbd8d0601b25dccbb7125a27fc44c8403080a225c53f8a431402118c2308baf011a1f945dd8b49116a2ccc36d8652976f24b44ff88990806101453f8a4314022ecc5a5846308c202342968539176d27fe4968a7f148628044ff8b4b177a2ebc3f48bb9080610041a08343177e006a5dcca4314fe27fc5a58bbd175e1fa43f0892d14022eec5dc8b49116a2ccc29c808d08c22ed42024bbd93fe2d2c4968a7f148628042318401080a226c1a0834300362ee43f38bbb169222d459986dd0ca52eee2138b98977329fc500853b0a622ede59988b51692109c212806c93ff24b453f8a43140222cc45c8b49166627fc29d8bb308062ed61a0834300352ece4598b49084e2ed24ffc7e71732109c342840311361942496ca7f14862804496819313fe05c40b98ba317622ebc5a588b3176a2d245cc8bb297631f843f482eb0aaa01b24ffcbb9125b24b40b9834316660ff445c844f169524b653f8a4314022e8c496817102d62ec400d834107fa2eec3f087e9173214e45a4808d11662ef2496ca0114862ccc45c8b4b125a006c1a0844f07f924b64968177032a06440bf8b33116a2d245db8b471402290c5d1815913fe0ff45dd8bbf0fd127fe24d8a7d148227fc44d833b066a236c5778ad90fd6200c4048b4516821e6439f873d0426086c25a85dd162a12f402c893b1252249c00380c5014a03bc07f80f1164a2a9c27486190c0524b659988b5169222e45a58bb7168e28045218ba302b229fc53e8a4113fe06940b18463038606fc5cc83fd17661f8444d833b06820cd429288231072212446d8aef00362b645a28b430caa154c24d84a309521e4c34b8607164a18d43b587690d6a178c128825300f22524496892b000e029405e80bb154e2f0631285da976f28045218ba317860d041fb801b17622ccc5e088b9116a070c5a58bb716912ec653f8a43140205c40b58ba50a762e643f48b4911662ec25e1ca0114862e8c53f83fd03822eec3f087e90aaa2efc00d8bc102d614e4036808d05d20c2c1024bc1966605dc45c88b5032a2d2c5a488fd11ad2efe53f8a430a7614dc599808d11722ef62308b4a9777070453f8a4314020c3c046884f0afe2d2c5d988b311722d24599816b17312ee659988b5083a2d225dbc8fd11ed2ed653f8a01116622e45a48b33084a14cc0364bb394fe290c50087e70fca1cd439b801b02e605b459988b917632d2c5d7c851109e02325d6c949175701645d4c92d12792e9e4938006974b1cd429d87e697471cd439b801a9743001c5cfc059124e272c49d4b9d8f321cfa5cdc947139626b25ccc811101e01b25cbc5390db6192a5cac335082e0ffa5c9c89916ed2e4627885fc971f139c5c6c53509652e2e04587df0e6e1f9436d8b33116a2d2448188f511aa0b741f582c8971309441298b87800e01e449589cd12912e164a480789707129c25187de9703148428f85570b492dfe1e1815496fb16c42d9801a96f709743c24b798226180a5bbc2630f092dd6115833906be006c26685da96e703942ed4b7196321e4c58d4b6f96da2d445ac878d16bd2db65b68b4d0f262d3a5b6c78f0f322d5a5b5c029015206440ba807b00d9) (ReplayFast.packedGroup 6 0xef41ca4d579aae1a3440e88d29aaf326446988d50d1e314a6aacbf10a79354e47988f708b22fea6a8c55d09ad353e04d809f14ee29fc30987229a8f350c40e881f1a8d35365048a051a971c9c3af4d499a86206c40c8d47977a01b46a2c43111ad350e46988d5085e2ef26a0c5af0ca6192c30380af0d0a05d269fc6010a06181a69ec1b9038a12525dec685177934ee4228599112534e622a88f69a3f0f5468f4d378c561c8a69ac42d06d934ce277877e98f3183c63c4d31906e1dfa697c7ab0f0133360cd8561199934b619784909a57131c3af4d29861a0ab261ac9eb074a30d2693c2231a4b09641554d2384b60e62690c4ed0c09347e0f481549a3b0cd45e14d1b847e1e2268cc2690731345e35186fc9a2b0b9c0364d1391ae23543428b989a231a0c46d4d0f87a622aa65ec72f0efd319e22a839698ab18bc4564c0f87b22fe631788aa93c720e45fc474381de276400e8127181e283c4f180f913d61d0c1cf83b113ce0ccc6738a17197a22ec45988b913de284c4fd842302d605cc1b68b991a1a03aa3a1c9e301f227ac0778c670046008445d88b3117227bc50989fb18aa00940118423190e27cc33f88db0fd620243a18a029a0f01e42228c9d929a27044c64c9b847e1dba635c2310f721d6a633ca1708aa31bc6364c479006234a4fbc7291139278e6078a0f01de27dc4f1839f07620eac4f389eb195a31bc4f78c9d188d278e4fb80ef181e283c6338a17193a008c010835313ce31bc4f189ea98cf00940118021117227ec2d783530b86279c68789f293c727dc012802300420d4c2e189e713e6169c6878a171a0e31ac63389e314060f241188ce313de22dc64d8a129a1f274c00e88bb117227bc4fd8335113a2e8c06f81730171343633f88da9a1708c43dc872910021d6a684c3c91961341e4fb8c31140d338e19a841706d531ae1258c6a997f16bc305860098831c9c3c04951937224ce03c893312a1303e0778c0f01f227ac6208cbf13ce341c1cf8ce29a0f27ac6368cbf99460eec6568455197d34166228a029a0322643f04c0f81de27dc6078c411a01340e0b98652999f16bc6674c0f8c2e31046074d018c2e0e7c4554cab8892124a607c8a7186632ac60789ea99ff1a843804cfd8846236a67dc173080933e640a806c99ef0c241fe4cf5885a235a679c801111d33c635888e899df134c3ac4ced90322252675c815112933a640c8ccc99cf11546374ce5904a1da2671c3ad18ba278a670c8250f1a1daa656c4491959337e131878099bb0cec22f83fe99b71b7c66cc85311e5335e278877e99ab0c2c0464cd389b21da2655c023003e1e2c3e38caa99a30f344554c9b885a326a667c6c30c01303e30b8c0e999b206c0364ccb87ae22b2664c3ab0269331e3e088a6998b133c2ea4c0f914e08fc6078cc492c3272c4b04cc5940e1f1c12589e299871b7c0464963939a258a660c8f511ee1b845d74cbd997a11542248cbf942e22ec4f74cbd93b2274c65e8a13116a22dc45989fb13de285c19d8405196e23dc1ce8305178932f64ec89d3196a27bc45d88bd142e27ec48188f511ee21445e24cb5867632d265dc7ed0f1a1cfa65cc53b0ca132de19d839709020ffa65ac41d07fd32ce41c88f499630cbc24b4caf88460ffa656c33b072d32ae14089e2995318a44554ca78da2329642788f299470ccc1dd839699431b5464fc5390ca532764ec89d3089e115c22c89ef011a22dc36f8a1312062ebc4794c9b93b2007448188d711aa1a443498c99903e01b264bc4e90c0532564848c938f620f5c4544c9187ae3172647c83f11e9323634888d299172ebc47d4c899242229a643c0250042170a642c497052222a2641c60d114d32063d188ac98ff242463ec3cd115131ee48f88a698f3169c3014c778c2e229a63ac7c7189131ce2278b9498e31f1c4534c6f86660ed41cb4c6d986a279a635c7970046007c1404c698db2181a633c78f1889316e2d48c5a98cb20e44794c638a76194a630c4eb1725317e48a8c5d8f8e22a262dc6750c9931661eb832f0559315e397878498ab0d4c4f34c53885e01b2628c333076e0e62625c7c71895313e48a88aa989b13643014c41921224546204c4b87ae312630b88ac988f22ec50b4c45804a008c3a04c438dae181a620ca171166284a61fc33f067a006a4bbc9c712ed30f61e088a8987720dc3c04c398fd630de48188d2986b008c010835298670f044554c3189e2306a617c4d30a4530b640488d49857188c4534c2989c217942b88768984f0f3448f88a8984b13c43c24c23929630864e389a2983f1ad427085e4983b0ed460b4c1b8b4e182c3014c19921e18443668722982f10b424c4c1586660eec1cc4c139206304621688d4981f13c43d786170f0a225c3014c0d881a0d3a605c3a106a530262ae806c980f068434d85530ac21f9a602c7f30fea01625f8c55317e1300e094837e98031d7c3ad855f102e01b25fdc58317f52ffe16387e897fb20dc3f44bfb861e02325fcc90511e52fde258852f8e66006a295c16b02e605c4297801b05760b04036852b011914be0b581710a5e14d403682b701192fd629d82c700352fce2aa865097e315544694bef91360fc43264bed88c611840464beb8b7e136425a84b297d31cb444e4be7908a23fc4794be5820203fc5c44be3928e01e25efc0bb0b81)) (q (ReplayFast.packedGroup 6 0x169c50f89dd0e52227419c83371c5e006c2548c1a9c5f169c50f89dd11320ce419b801b099a1d8425985f116e938b602d805f0d9a1b5c34d8e2b91fe370a714c4b50bb537de10c873e924f12d428d44b180be016c25889270d9a1b5c34b4927924e1a8454b8df71516200c04f809d123222444118da69c4f08643a04da7813a026c47484391176369a711c7d90809387e401809f013a246444a4e15813e027444988cb111d37de02f805b1bee1a5c31d8639096216bc53f89270caa38545358e190962249c6fb8a7f00be016c34b85af0c72195431d8e1514d6388c5478a830f322a5c70f872f113a0cec712c8bb14dd387e42c8a970d42027c04c807f00fa017c4ee8a8710ae20943b58e1f11d21da411f84d7117610e426c8a6f0a360cec2f9839c9c472a5c42c809f013201fc03e805f13ba185c7088a8710ae209470c8a830f1a387c26b8e2199a6146a70fc07d00ba006439a87e9113a0cec1644e1d8e5e2a1a70cc07d00ba202439487e7113a0cec19e82c89c2b2a5c53986a11c2a2a3c54b88bb14de29cc7088a87104a386270dc7eb0e7938667088a870c2e027c04c8e191c1a148270cca1f13ba17ec2748bb5113a2e8c5ef80b89c2f13c45434e15917629bc2f08a1b011e16fc37c84b50b1a385454388250f2623a43b5876905ee110c24e84e31847308c03c4e15943e277439784f109662ed444e4e13950e384604f809909e21ebc30b85209c1f032c1a94e0d8f161f1c5318e0b84961daa704c3d714c5381e3e08a8a9c0b1ebc4534e03917229ea700c09f013a37fe40188949bfb026c04c8dfb82260efc0aa4dc9813602641cf83b11b9137e639787de9bef12c43618df594f637c645c8a969bdb200c46a4ddd813a026c1cf8c169b93297c60ec11302a92fae04e809b1839249e258805f00b61a7c361869c896301fc03d84b11b921baa258c05f00b612c434f86c70d391bb60c186fc896301ec03f8dc90dca18e45398a7714fe377437686a10caa287c4ee84b1113237b43188df1124e0ce45f5492791321a8432a8a1f13ba249c535833f17d72fac00d4927824e22643508655143e27745f58bb5124d2fae5f585e4924f0dd43508655013e026403e805d0592249c2f285bf09b212d428e878b0fd2208c4248a871be709443b54df19b923774318812714e629dc53f86a10caa07b419b833d124f29ac5338a1b13b2023c2f385e50b7e17040518101093a03340038927125225940ea86fc9bdb29cc32a8def1bda0cdc6f54ded91fa22a444c8655143e2774283850f096637b400d4def94e635cc6e94ded867237ae6b98a6689631bb444e8bc30e52240c6e48ddd013a026c6f58ded151e22942584ded9b9237ac4818ddd013a026c44f86311b861f241ea84b1892e1264478844f11a212c26f5c09f0132379c6f4c4ad094e14726f3c09f013201fc50f805f13ba13ec26b851c8a5f287c4ee87310a5d37263828dc89bcb0ccc6ecc7271139375e4498895107e204c543878f150537266eb8a7314ee372435086551bb2378e52f809d01362f3c2e08a6b0196299c1da8497093211242168de194de377e45b8a929bbb29cc53b8dc90d42195403f807b0dd6376452f8bcf0b8229ac0658ddb99ce299a6b7c09d01360e7c1d58d6e9bb3026c04c8bdf029d375e03f807b00be016c38486eb12061a7a6eac4d90a35374e1e68a669ba303bc2f34dcf8d42179a6e4c6a11acd371e42488f49acf03bc2f38a768ddb29dc03f807b00be016c31b869d0dda1a5c48087051ace2354350809f0132017c4ee85e509b2146c2908751094a135a6b3c63700be016c34b87050d3a01ec03f86ed1202371c44d889714e619544688dc914be01fc6b3807d00ba35b453384231b9b0b243f34dcb80f6016c05b81769b9329cc04f809b0132287c4ee8dcb1b92053c059801b0956129428d4dcb8136026403d8a1f17be053c0ab80b3077204926e4c05b13ba02b40764dc78032005431b805f00b61a5c36685b88963234c03f807d00ba12c416482010406359c3ef44b180fe017c3f287e10c7212c429e4dc588d622aa6e1c09f013a20e46e0c803112136fe41187689b7b16dc0ba4dbb89b214726dcc40711b535d604e8099073e0eac6ba4db784d21e226dac2690f0936ce33c88d69b6323fc46a4daf813a02643c5879d055e298a6d6c3bb06660daa6d5c09d0132098c1524da9887210fc6d3c495083a29ba6d2c3b50931368e411876a9b430e0413cc2790261367e48b88d29b3b12d42ee4d9b8fd6236a6ccc24b0ed9365e19b833900353656203836a9b270e7c1c0492b939a24aa67fc82310be33fc47d4d91975a01e26c7c0f90bd1363607c83809b170f441574d89813a026c1d28d6e9b0f031c1a84d858196170a6c1c5cf06e1360650d89d9011e03c407a8b889aff08fc3b54d7d927601626bdc09d01360e7c1d28d79891e11245354d77889e12526bac2ad04c629aa6b9c62f1ada297a6b8c4b50a392e9e4948ba69adf35ac5354d6d819617026b5c455092d35a60658350994316bc6504d67913a12bc6aa863d11a526a64e589a89acb128c2a884d6871b07cc1c6836e9ac716a43264c8d9232358c62988191919358e46b88d50d2633a21aac35306aa0e7c203849899d716846754d61816204726afc3bd04c60ab2629c43118a535762ad85570eb1356e13387809ab3) (ReplayFast.packedGroup 6 0xcd44fb4e85867627da741c90f152d3a063dd8c2e9cff24645454df5896a16fa6f8c09f01321e2c3c98e170a412dd66fa890316ea29ec1aa8df0985f027c04c8c2e9be323cc6f84e7d866a227273acbb505912dd639488090d6a0d5404f809b00b6017c5ba8a871cea1a5c73cc91b0e4539d63d28cee96eb39d435a8355013e026c03e805b00fe017c3b2885716ea1a5c480872296eb1d9435a809f013201744ee8a1f09a61d643b0851b0f7e39e411a8e7d09562dd444e4e7d93ba287c03f84fb0036169c73dc339113939e603f805f003207d429e87e69ceb29ec41c8df09ce71edc6774e698b4e17f235ace690d6a39b63088a769cc71c9c11887a70ebd378e2168a668d6b39a435a8629151d305e04e809b079a305a6ebc015003216e235aca7b1cd21c541aa805b00be19546f186b7152e39d4539869d1cc629ec35b8a970d721ad42e08e6d1ce2375c739843911f2208c73c85e306f61dba73cca1b011e27642f484df0c56297c05f8b89070139ce1bf80f91ce5375e6eb8793151539de1bf8be506f9252e4a580789ceb18747344beb97d639ce3158a5e97d70eac1d88a6b17d6299a738c39f1b1237766ee8a669bc739a438a86551cde1a243158de314e539be53d88b5152539b65438e6b909223ca734ca7b00b6017c34b869b0c4a39a26e0c8231b81375e04f809d0f16375a734c8b9152e297c53f83551cce182c53b4e678d462f3c7314e6580f225344e0896b03a9398e7308a6a9aeb0ecc6ba8a629cc3240c69c4e5b978e23da722c44f178d372e2d38b90978f24245e34d6b9cba2ed25e3c90d1c8a0d5447d8e5b07fa0ffc6b58dcb178d35ae31f81731ad6227272dc90f151e0d5447d89031cb5397e077837e9cbb226c29d8ba507f6194a72dca1f13ba2ed444d889910462a2c1aa805f00ba016c34f869b109214ec54386530f260fec5d28821099a395e66984b29c8b0d5450f805f00b627744678e4511362ed41f8890f18c61a6a722c8cf06aa017c02d890f0d3e1a6c2d48e449cab0b1c2024e4d8fda1cf2722c8fb113a35ac0b98e418ca638e63ed84049ad7287c4ee8ba296db026c04c83d30c4e35aa258c7ed15050d565b68e39152639145b68355151e242471c809d0136017402d8497092a0f3421b8407096239045458e391526195446488b50fd61fb453d8a830e5218e472683ef0fcd3946484809d013611541e0849686ab38e45498b6d06aa01ec50f8e511caa396c5358ce7023e02bc72b4e5b86aa29dc72a8a5f1cb31a845e74e5788aa2e547214e4f9c9e298a72ace510962026c04c80e50796394e31281569ca3394471c8a93096219d445a8a7a9ca32db432a8e391ca60d5453b86a100fe01ec53f86e50dfa18ec7288a6b06aa29dc25886a1013e026c04c85e70bca2f3c07784d914be189449dc93b029d39465498a67116e29bc72883bf14be337420385e702520d42728c455013a026c02e805b092e39442474e5394ce38e41aa8a7716da1a8404e809b00fe01ec02e805b073e0e946c48a6b0e1223bc372848f0c76394621b8dd1196d393e6af8a869c9b16a444e4e4196da243471c8b6d0caa390271ec09f013a38f2725c45f11e939263e28a629c8f10e41bf4e4195263904722c44f1c8722dc5374e419526027404d8495080e027c04e88c91c7f1fac41c88909c7b20e44494e3986aa12c403f807b0cfe1a24372413b80f6287c09d80a7023938de42b87de9c271e2c70988ac9c5f0cd41ff4e13923e0f5c5458a630f2a384a716c439080e123a70cc09b01320e7c1d283ab14ce297c3078d6b81ca055a1aac35516db2db45498c0391662a5a5f1c11917452eb61e088ac96db12c403f807b0cfe1a24374435580b6017c36686d70d3629fc25886a10caa027404d8e37151e0d544948a6b16da297c1d589030932125c203842d0872299c37e8c0306a12db6258860b013e026c04c815502ae17ec49dc5d30a3524a604e809b120635aa3a7c01b0a5e0cf444e435589621b34716805b00be1b5c34d8e370c16169c04f80990e9e0d541de89291836146c08c838909a6227429787c8925301fc02f84e909e214f470c87c88e9f1b3453f8e2d15161954258805b00be1b5c34d8e37151e1a8404f80990c16148c29084b509a613642788a83150e2db43b4873d10b61be21aac4b10c16195435086cd14fe38b454584b100b6017c36b869b1c6e1e2c53585a71c72297c37c86fd120616342c781d303a224a426c85fb0a0213c42ed80bb06aa1efc1ee842d1c5e0d6c3a74355950e1e2c50d89d9013a026c0478a830f920f243b68a6704a60d5403c821b175924a653585a71436276404f8099011e01ec50f8c1b0a36358425a84d315061cf43f8885b17860164543893b0ed624a41298be29c731b3471684b100b6017c36b869b1c6e0e7c53585a7013e027404d809900fe287c4ee8e391836146c077810d098a006c29e8737113a08041bf87e70872232c46884949c730e7c535809d013602642fd84f1029e2a1c05d80e514ce0d442038e390f7e298c1258903092a38ee21c837c9c730f543e44e3791fa18344538e370f8e298a71bc60d1c222a1c47e88a70f1622ac719c39f11fa0f04535824b1c6538d63f588d49b7f13646df4e29817638a2719c37d0ed610e441188f48e9f287c4ee889d17d21cac3a7801b1c63037c1b84e2f8962))) (q (q (ReplayFast.packedGroup 6 0x16c02f8ddd0d3d35ce411882511e62a5a5fec7bb0a46148426384fa96db0d545fe8b6d0d6a1cbc5fe8d731136277450f89ff0c7a18fc6f78a6f1cbf22ec54b4def858e1f9c46884029ae71ad45fe867f1cea1ebc39783550caa22746b9853b0ca63ab472e88cb114e37bc4544d7394e6277402f84d71b2e299c04f80991ae6148a6cbc9dd143e365a5fece751cbe1cbc35a835500b6277450f805f15261a7c2d4889d17fa2ed47214bfd8e5e017402f853b0ca63ab41fd8e5d17fa208273ac7af0e5e1ad432a8e75152619fc4048a731d0337d43ac4e759cbe016c02f88c11cde1a7a679c09f013a20dc6794e139092384a737c6231d01397e1aa809f013637763148e889a9f0fec44e4b6d91fa39aa0a1ca7702862a3c30b86b514ee16bc1aa85fd0c02277450f8b6d02323a4c605cea31a9e30fa5b6c3550d6a29dc0a18a8f16da16bc300867f181629ca6a7c4a90ca5302e535807b143e245460b88ab14ce0f641eb8a5f1ac2298c065889d0e522a0c5bac21918152db65b68143151e29dc02d805f0c1a184c34f4b6d96ea2a4c6a78b6d1bba390a72dc90911ed385648488aa9bbb1ad41aa8a770b5e18042fe809d0136277450f8bb50952128432985db07e20fdc09d848e96db1ad40a18a8f16ea0d5453b85af0c022db44ee8a1f1bba04347494ddd94d6299c2d7860101de01ec50f8a5f023a0e8c0578e15152e37741bf4e158b5e18040578e1496db1ad46a78143151e0d5453b85af0c022dd403d8a1f16da04746b080af1b962a5c70ac89d0ca61f5c709c90911e5377621c843f14de101444e87dd0ca5372e4598a929a9f0d540a18a8f013e026c02d805f1d121a7a5bac143151e0d545ba86ef1242353a5baca7702862a3c35a85af06aa016c02f869f0c1a2dd42fe4dc18f22389a5bac60d078222ac48f8e131ca22a5c7088a8b09b239ba0a1ca7702862dd26d4c60b1b952dd65498b7518051de621c8e5e8e9f2a5c35a867914fe19fc5398a871436023c4ec8655123236a47008dc11bba1e2c47486b30d621da43b585c10b7e12740518b88828729dc3a7852f15162dd454b86b514d616bc1aa87790bfa181c0778143123237761bf83a51bb91de62978a8b0ef238544118e1f150e136472d4e159c2a1e2c54384d90eda092c7244e19913a1f7c3f0853b040239d23bcc6b50b5e01f402e89dd143e13dc3bc889d176a200c41b87e104020b223a7c6b514ee16bc1aa874f0c0e386430047798ee61de470a4e198a5e2a2c70c85071c0138662978e7e8e9f29dc2978a8b0232386426c874f12322a1c6e08e011cb71e2c3b4474f8d6a16bc3a74e1994ee1ad42d78355023201ec4ee8a1f17463a7a669c0ef0c0d2dd62978a8b10720d542978a8b12772434479452f8a5e182c49d452f99a61ad470c852f1d42226442c889f0b5e0d5403e807b13ba287c3978ba30e522dbc5ba846902e610743298d418fba100a5bac72f150e1ad42d7835516ea181c26c8e9696eb29ac1aa80ef16e9334e35a8e191d4216bc1aa807b1d6a2a5c47d8e5b10461ca454187990e5e1f5c5438cd31a813ad644c89dd143e22ec5378ba302e6194c759c7dd08093ac64128e1c9ccf240c47b4143887229ac04e809b087e29bc20e848f0286399a750c6b50b5e3a8444e83550d6a16bc303852f127601ec50f86191ac1396e1aa8e5a9d5f240c54b4ea189e23a82756c07b00b63aae05a81749d4338641aa8a870f2613643b48823104a2f8e74a8a968a5f1ad470c85af06aa14bc5f18ea11d4e16bc25486531d462272750c3550d6a16bc70c852f17c616bc7504ea981961712753cc3f11392f8e543879313ba287c7538be30c0d3a9e54384d90ed22094752ce61152d30fe4ee8a1f187d3a8e03d805b06760cfc0ba452f86aa1ad42d78e1909e2181c08c852f1d4301ec4ee8a1f1d3f22742d7860702320cec19e8d410a76006a70cc93b00b6017c308869e9be316bc44e493b8d6a0d5449d8df10b5e180408c8a9313ba287c45b8a6f1746385e19d889c8e9f277450f84f70e9d37c649d8a930d6a0d5470b8df1150e16bc2fe84f714d61cbc70c83a51d3a299a70cc0ef14d638646014e9d93ba287c6cb889c9c33212474e4df194d6385c077893b152637c435a85af06aa17f44598a971c32334c4118e9d9c8e23ea70cc355013e026c02d805f1c321a7c74dc90f0e453a661ea848e9c2f1ad42d783550c0124ee49d8a9706aa1ad42d78df10bfa13646728e169cdf33945434e6780f6287c701c11d1ac2370e05783fe92770d5435a85af0c0203bc49d811314d62dd648188f71ce2391a49dc0ef14be398453583ab1206391c47b46b586aa027c04d805b00be1ad449d86971cf21a7249dc6b514f60d5404f809b013239bc3448a7f11722a5c5ba8a770d46399c52f85e50bce1364077893a96eb0d5435a8b751b962a1a5bac3550d6a29ec5ba8a831cde380c5478dc3151622e454b85a70bfa13643cc8e978ed2208c74ac90311e53a4e5d1889c9d2308641a94e8f89b21482719c09f0132287c03f85210a46131427d4dc39b8624647374dc39cde29ec45c8dc3152d380e73786b506aa3a3c7018a9711e6212454388a70f1622ac3e38e3314c5370604f809d1b8136a604e809b1b513a3e48a8e6e9d1b053c52f4b7596ea39ba745c3331139372670c8dc914d53a2649087229d0f) (ReplayFast.packedGroup 6 0xd3c7a2c207054d380e0dc84871c052e8e5908ba31b8722cc58f4ba3883a32145d18bf58686370a5d1c8b9162616bc51b811d0db206fc5fa84008fc732143b28b11146e27d430c8047021a2e8c58d832f0f8a0abc15681f3003609cc2748305061a147c2908d65094e22143f14f43904a3cca5faca3714e627d445c8b13057e2ef45fa864a97472c5c79f8b2116220434023861902222e8c58b4f4189d217f25d1c825146e29cc4fa88b916262e8c2d7889d176a13a42fe86d51e6602343f582c517493cfe5888a3714e633046428ae9162224344818b1b163e1fb439f82071e7a208c432876b06260bc411f8eed054d3cf64818b1f1e772e2c79b4f399e5a3cce39f88650ed6081c7994f37946e29cc45a8b13175e3cd636b88fa9e670c4c798c23f05493cbe51b89f5116a2c4c5d18df09e5b208c47d86d71e5722d45894f2998ea2c42793c5a303ce3c2a792c1b7031e07aa791c1cd0e013c8602381e90c56055278fc73d10c63c6e25a8f198b12146a749c865040e0c4c1524c85877a0cec539839504c62c647498b1d190a3c643c58f1f1e3a22bc58b878d163618a4317832f1e353c7e7498ee716393c661de8e93163a3b9c78c8b1b0f8622a278ec7bd11513c6619d83bd195a0e5411f826316323a4c58e8a73146e097c78c8ee9164132161de8cad03720cec1de8e93163a0e547738c849e37125c248819903d53c664848f109e2f1f1c4564f01882e106c0764e939e023a4c5884f158a6e12ca749ca37077a0cec1ca8cad023227d412d8b7d1d253c4647a88f70b0a071c0464f019e022c841de833b072a096c65680ef146e29cc4fa8f11037e071c08a8cdd196a23ec47b801b080e106c20c8b1f121a3bd40368b1b0fd61fb42618ba3162e3c4e3df87589e2328dc5398dcf19153c0619d83bd195a0e54780882304c62c644128b1b065e03bc3e28f0d1e1f3c1c58a4f0d9246168c4494f078d5a179a780c3bd06760e541318b19195a03bc783878b16e21e3c1978b170bce29cc4fa86ad1e022c540f389230b463c2e67c88949e13131c28f4f0786763c166bf83949e07059c1ff4f0194e627d435086ad0d6e2c5458989230926106c20c806d0b4219dc3904eff89a21d6277ec40507fa064c5d84efb873e0e945698ef9882e123a77bc0791c3224d267cc81719f13bd651b8a7313ea232445a88b70caa2c4c57e8ef502e22eba77ac64d0c9e226c2db8bf508093bce3f6886310ca1cfc2c682cd1de30c6403c8e1912f93bb64818b1f121a2c6c4118a71146a1e2c7768abb0f661efc58c8b170fda1cfc39e876910c6219424e8567059a0c64777c4e312fa267e4e5899e9ddb092c775c84916313ba6412876a9dcf24544848ee5963e3b8e4598b209dc3098c1ca4edf84d20e7276ec5a90cfe235c6b18edb8c960bac0c98bf100d93b6639384ef0f0936d63998db49daf1a4c348806c9dab1a34347806c9da71aac3808ed18ace1792767c48108e20e52766c78f0ed93b2e1b7836b033a03aa764c453021e0e5a763c02d0ebd3b16112875a99ab00f466a4ec3908e118447a4ec1864a211c4494ebf805200b42ed4ebd8c2e331a75dc5a70c1a176275bc55911a52fb60468bed1d6d3ae62338eb78dc223da750ca53011939c60e286069c33272c4a34e018c462cea6f5c029005a17726eeca8713462a5c3a78a9306aa22dc5378da79092302e22788fa9347372c3a7ca830e9e0d545b686b50cf229fc0a1867f14e6178404f80990caa16fc4d184b514be18c428d84d90bd2179407c86ad1d4a29aa4d1ca8702861ad433f8a730cf229fc32a85bf097617044d186ad18162a5a4d1c1271436023c2f285e70df21bf42b381a7030613944d189c712d20752605c6b506aa01f402e89dd143e1cbc42488f311961f7c31e8e188e9f050c35a867f14e617845b6867914fe2a3c54183551436023c4ec86550f1e302c31881270e9e16fc25d85c10ed230a43b685e90bca0be45f280a30d5e040e03c8103129a27044af474f89b21ad433f8b6d0286178433c865506aa2a3c53f8c0b0c621d94539809f013602646d38a970d5a16fc2f384b501de14742e080bb029a0efc1ea8a6b0e9e1f226d3ca8f0eca027c04e809b0132240c6b985c11c5616fc05d84b50a3a1f241ea8497029a24a421c80ef06fe29aa6b9c9031ce1302e5418a731bd62a5c3c787650bc2286c04f8099011e01ec02d8a1f13b201fc2df84b509763a5c28d8c290eda17a427d823f01de2f9400b85b5095229ac3298c0b02ea2ff622f839c96db38045458b6d150e2ff46d381430d6a377433f867914fe0d5432a8a830f1a29cc03d805b13ba017c6f58a9711fa23dc6b98ea11d2e1da2750c4d71aca005c25385b50ca622741fb81749bd71ab42f28df51d2d2ff66d3814316da178404f8099143e01fc5fe4da78d6a377433f8a730caa369c47e8c171bd5369e6ee891516da2a1c7008a8b152e209435a8ddd0cf229fc0a186ad1b4d3a7e47e88f29c03377448887c11c0137766ee8a8b06aa2a4c4f18c029ceb24144534def8f8238ca6eecb6d150e0d546ee88251bde35ca6eec14316da2a4c6ee8e750bc23a7c7378a830fda3a8474b8eb5896a1cf2751ce51152d3a865b68a870286377473a85e10ed23a7e3c58e329d2f027c04c8dd49d131e3439e4e758c4637726f7c909152d37761aa809f0136)) (q (ReplayFast.packedGroup 6 0x1f1c58e87b316321f1458d80ef190a2ba43ae85e107be09d451b8a71146a34a45908903121e2c7c58a87ed0e7e081c6718ad3074a0e041bf823f04a60a940238123034a32747794d2981de1d745d1cf0f0fc7246c6e1475d990a2ba451b8a7313ea2c443ae8b1909e21ecc5be87e30e4e3cfc624878515a62c7411f8261074a26045d18b2119870e040778f5f0c0d260651b8a73070203bc79647e393ea28dc588875d163213c43d98b7d14e61f8c5d18b211302180c30386190c22330c1918f5e9987124424b841b037a07aa4c0cb110fc629cc51b875d16321ecc5d18b21190a13c44fa8981064634a47a8498189e21ecc5be8491092e260420b841b083206e408e81eb002a184411d85fd054e1b2c130808c8fc727d451b8b110eba2c6427887b316fa29cc3f1832319863cb63038f2d1ebe2c82797c82319793cb64758c8a96fb225c5bd8b7c99871f8c242832316221d7458c87b309e232145748a3701de330c58e8d2915420eac5fa811d037e0ffc44c87851c0708fc1c04d29946e29cc4fa8619008e0444290851f011a155c2bb84d70b6217f23f1cb110eba2c643d984f1146e29cc4fa87e3164226046948dc314e6107448d8f3b1132226c3c2860704c23d7a694c9f514e628dc588875d163226046428b211b861074701848e99871ecc62449818f6613c430c8047055e0ab429081f304c22df430185fd022215dc04647e3962e2c443ae8b190f6613c451b8a7313ea1f8c4c08f2f1132226c3bf88eb0c0d26064868b1b12062c7c3f68c85146e380c79e848f11d6101c77a47e38f6613c430c8047055e0ab40f9826116fa322c47585fc8ebb2c4451b8a730fc626043df875d17463d9a5f6c7eb0ec52e8e47a88f71e5a1b7c0238bed064634a23aeca7313ea2e8c189832f0652121458d875d1642209443287eb1eca3b923aec32f1636121424683230f7e28dc53989f519861fac3948f63191623ac5d786070c02072c0b684e909fe006c112875c97471efc79f8ad3190a2ba46248b1d074a2e8c7b68a3714e627d4772841d12363da27b6caa10f7e312458e8c8515d23cfc56983a507be28dc5388a3514e627d446f890d121e2c6c7b48f4f047e0e041be80f51ed71dac64ec827105201e464e84469ed33cec247889911362ed479284c709d210043ac87d509652e8e30c804702a6055405d848d06a6081c1574981962228dc539898117463cb47b3cb211c6a2c6c19784911e9b10746e14e35904a22cc58f841d09220c4c71a88649e873c941ff4f2d91ea23dc2c286e10d9a2fb41918491092e106c0f54f298f8e185c4574ba393021f8c5888f2917463cb45908f431e952e6e2c98b9b00f13d0e58b8a7313ea2094774823f1e860c4c194848510ca1fac3f68f65163d3d0e58b8a7313ea0a9c103873f0fda2c7c20e891b1e853cb658b8a3714e624344818b1b163e1fb439f820719860a9c11f8f2d0ed5330e189832310ca208c645cb8b198623ea5d1cb1714e627d43e28b1b19162c844128ee919ca08fc26c8ba30c22145c4928f33083a1fac7a683291ecb236c5de8f5c9ebf28dc5398f5f1172023436c8b129ec7226c5be8f61858e0ff27afc6d51ebb22e45894f4d854a3d0e2478f3b1e4a0cd41a0840105b608ea5d1cb21146e27d44598b1f083a2e8c1fe82c716fa180a79cc5850119322e3e28b1b162e28dc4fa8903163e1fb46458f2f1746145c79c4f2f92062c7c4878a731e76121c79b8f2f0dc205b40e54f3b87fe3c942474c8b8fda0c4c43288231e752e8e44d8c971769260658b87e3162227d430c804702aa07744c08f43163e3d345888ba31e6e2c824c0c619008e05542468f17163a26043e282ad055e08fc1038c8a9e130cd41fe4c8b9d9a136428f84b50e81260630c804702aa12346428ae914e227cc58d8c8b1642209413a8f330fde1fc47748ce5047e094c26c82a5040e1d0425a849d097e146c4cb8589138e21ac4c08318991705540ee89031e6e2c7a5c0c0a907fd1f8e6428ae9162228dc53989f501de1f8c3df8f3f15a62e045908c49163a322c1d28381047e3c247a84f5b927a25bc602821f018e0d4a7acc4071eaf081c1a74f098f7e044430c8047021a0ab41558323044a023400d84ed1e11322e3df8b81164232145748f3f15a603bc6458aa107460e0411f8f4f1eae2c6c19782ad091e01040e681329eaf28dc4fa88251c063d5a645cf3f15a61efc30c8047115a2c745f0c3a5070208fc15682ab091a081c5f0815697031efc51b8a73170223d447b86e10d9a1b7c5f68323061a124424b82ad083604fc0f54b81990a2ba479f8ad30f7e03bc51b89f51212243c4868b1d16360e941c0823f1702380c6458f4f1eaf2fd4247811d062606fc43283ff0fd61ca47aacbb5098e1d627a7c407090a3d1a645ca3714e6208c5c588fb023a358436f80af080a0b140464b81946e29cc0888619008e2e046454f3f8462338a5c0c6df0bf62e023f1cc85146e2c5c79f8b210fc63d3c7a8cf511b853d4e2d188949ea310742498bf5037204727a7c7e3162e3cfc5908b1113ea04440238f43163e2e8c7a6cb1b065e1f1424882af055a105c20c81f304753d0e0238619146e29cc4fa841d0922124c191832903c6023403684ed0b2a146c2618d510abe23625d1c7ed1e851f8e58b8f3f16221f8c5d14f4b96363d2648c8dc29e8f) (q (ReplayFast.packedGroup 6 0xf24569848109120f5413a8a3714e228d44fa8b1117022c547768b21124a3ba4672882504a6136445c8b130b5e3bbc3f58f0f1ebe181c5fa811d037e35ac1ff4eef8e7e1cf443288630436127418c858d1ddd3c3e53989f50fd6236c5de82c505d93bb658887b3163232145748a3714e63c3c64588230ed6094c7764f0f92062c7c58880871e6d2e064878b809e03101c1fe4e35880e380e05d83509a533d641574995939a265267fc7eb0fda2c7c3aec41d11a915ae2b58c8515d21d7453989f519fe2a8407c8d2906260cbc191832916363c0458e83ab1c6a2c643d98dc716423c3c70188b310ca2c7c3f5841d1daa2362701c8230e5e380c3c04e35990a2ba451b8a731e2238d459088f511ee1b4c79c4f018ad63172694cc8515d21d7467f8aa101f215ac2488497080e105c0e68ad30746317458e834f070234a41038f3099ff15ac6428ae90eba27d467f8313065e0c8c58d8f011e423c4458c87b31ece124c4ff841708361cbc07683431eeb02b444e4f11962a29c44f98a351e222c847748ce509c2137c5f28f0e9e2329c44f98a3511ea23dc41186a110d61dac3b4858d09be2f942f34f018ad6011c3ae8a3714e627d40778f1116423c3c31581e902ae3c042494f6b8f8e3a3e31788ae99ff011c2b58c8515d21d741ef8a71146a1244203841715a6315458e83a5069e081c15782a50f661f1411f8b1916360e04774837d02023daa62ac7c718a93016054819101d92f860fa823a93ff011c0a6498f883a24922b5cbe1190a2ba43ae8cff065e0c8c246848513fe2c5c3948ee70ad62c844c78aa101f23c3c5c0c91b1dc9263e79f8ad3190a2ba458e83a51e422e022b5cc8515d21d745f08cff13fe2c5c19184850e523b9c58e85e11e7e2b4c1d2832f1636123418983df14e227cc51a88df1206243c58f8b1517022a8431880f907020dfc17b8e8f1a52074c0e884471316263c4e689b7127a253c602807910ca15ac4364e8f847e237c39487bf07be29c451a8e8f16323d1e42487809d1f3cec43587690b123a3a79dcc9d0ece06cc2f54b8195a61efc51b8a7313ea011c0a680bb06a6081c1558efb04e62e0400b84c709d603b428e877f00d215e42d24efb83fa07ec1fe49ff99fe0cbc58d832306263214574875d13fe2a8407c8efb17472e8c59049ff8eba2f8467f8f3b1dce0cbc58d8485091a0ca41918313146e29cc4fa80471e42053458a8efb164224947a3823f1dd22c64397825d170213ac3bf884b117202345898bbd13fe05c465c4b81976a2e0400d4f479df62c843568f4716321cbc3c28f7389b217927b8c72f0f013dbe1d183809e97011c31781549e7733fc1978b1b06460c4c5f08c8515d21d743d982a116323d1c58a890f1e422c8455080f91e753d1e6428ae91df62c843568f3b104a3ba41bd88e89df728dc5398903163e1fb4432882311f62f165e28f2a99ff3214574875d19fe1efc79f8ad31e96101c2438efb0f7e22b43178aa101f20e8c7018f469e9732145748cff1e7e2b4c3df8be10eba29c44f98a7313ea123c0e68f4b163a0e9469482af055a081c117823f069e0d4c1c0818901f203fc55080d11e42078c4ab8b1500da271c29f893f00b2103c58f8903103a2c8446d86ad1e9f195437e4f4b8f7e22b43178aa101f20e8c1c0823f055a01040994f338f0e2c6267fcc8515d21d7458b8cff1e66101c20b841d090e2b4c58f8f4b1df72c7477d834f1e9e081c11f82af0702011c07c8aa09e9724247714f33962e33fc6428ae90eba123c0e68ee7163a34a415782ad040e3ccc5908f4b047e3ba458c82611ece2a847b6c0f91ec93d9e51b8a7303ba0234277872f10961dfa799c90d12062c6c58f8eeb8fda1cfa67fcc8515d21d7453889f314e627d43d987c70f8a2c6458e8b1b19fe101c20b841d0836121c20c8ad3163e3bec03687ed06a20d3c29f873d1192086c0c58059128224fc4e089c712b2265c25f800309be363c0684cff990a2ba43ae87c7163a1f1458d87b3163229c44f98a35091e07346948cff1642339477484e109be2f9479d4cff891e0734481890f163e33fc58a4d298082011c55080f9075604ca67fc7ed0e7e081c39e8a3714e227cc53982a51e6608fc4118cff0eda23ec43684df0d42163c37e84bf0cda196c4cb8b13138e2f1449f830500b20ff410d833515a52f866428ae91a523cfc56987bf01de1d742f08a3713ea3bac2428bf5024a04840df81c7008e315458e83a517c218ac1c0823f0556089400d872b098e3db447d84010f9e1d62775cc8515d234a479f8ad30f7e03bc3ae85e1146e3bac58e83a5070208fc1568f4f008e123c0dc81229dd728dc2f088ad0c5e04841a180b313ed34a67b38485146e1d742f08c8517ea04940df8b9515a60484023832f16362c5c69480ef15d2315458e8eeb17c218ac7b6cf0f16413cb644c8bb509d61dfa775ca37190a2fd409281c71e5a3bac47d4f679ece2c8451b8c850eba17847b68dc29e03029c7804f6d883a123c5fa81b902493da616d83fc9ecf2c5c69480ef190a2ba4484890d12062c7458d8b1f0fda1cfc10382a7055e08fc0238aa11ecb0eac1c04f51909223ea694c0ef0eba17843d987c516322c6c694848505423cec7968b209e772094787891b1e661fb458f4f2d990a28dc4818bf5163e04943f681c71e663bce41188fa9a53) (ReplayFast.packedGroup 6 0x321277ac6110bf932167738bb5963a075c58d8799162e251c147878b146e29cc4fa8727176a3bd440687cf1016212c79c8400976b0c34184878507fa13ac5da4ba3928e21241474981808e055a4a3c1d70f1629cc4fa8b19128e260420d841900da2e8c58e8b710f1e0cbc2cf8f0b162d2e8e3c583d717462c6c197859f100a22525d1c78d1e3a2c5a4c0c94716320a3c0eb878b146e29cc4fa8ba3163a2dc43c7832f162e1254793849107aa260444c849107aa125479284010f9e3bd25d1c3d709220cbc7964947990a2ba458c828f03ae1e2c53989f51dce2c745b8878f10e22c5c4a38f03080e105c20d841915a601b42688ba29e07075c7738b1d16e22c643c78b17051e21c43c58a3714e627d43948ef58eb21d6c78184d1045e01b25e2c7cf0eb50a3e147841d163e2f14790428f978a075c3c58a3714e627d477a832f16363cb46498b1d0f320a3c58b4f39811a058c0364f2d9636075c58c8b710f1a2c7458b8f1f87ae3c7277acbc503ae1e2c51b8a7313ea12441eb83d5163a3c7c79689811e1a2c6c3cc8b170e4e3bd2787c7d50ca13c0e3ac875b098e08945da8f030035251e1cf83a5128d2f165e28b211e9a3c3c0eb878b146e29cc4fa872f1deb1e041308ef49e6f08bc3ad4f0f978a2c847738b1d03ae3d245b84bc5921a240c58d8bc5163d2e8e7ab8762851f1c9c7968efd058e0ca41918ba307fe3c3c3c1880b051e01b4799c18f09253c8647a8ee29e3f1e2c58c8b710f1e22344008b169e23131c2594f0f8e5e2fdc1638ba30f060a1c3ad4ef58f021dfc77d8ba389de13ac5d14eef901613443b14bc590b2075c3c58a3714e6242458e8b710f322c5c47d87270f0209845e24e5983860ffa666c8d5199a235a70cc805100e01b26b5cb9911a9340615f83fc99ef386403c4cd38d8e23da661c6cd11ed33062c48700997b1d9c1be4c8b85f60be41be4c578e5e1e22620c0c708220d425d1c08d176a2e8c1ff494380b226dc4a14baf8d6e17925d1c16d00352df60c1870293e7196c589499b911a156c44949479e7e2b4a2b5c1bd092d14ae07c8f6e891303bc1c042a38f7a22b20ebc56b07aa2a841e48ad3190a2ba41518275073e1224590852b01f20dfc51a89f314e2110422185e70d5a1aec03c894d128e27044e5896b126a01140988133018e075a295c56b073e321457483d515420a8c2448b211e9a27d451b8b110a562c643d984f116fa2ebc5d1861113352ebe1478c56974729cc24a89811e4a2264200877f0f0a0c2411f8cc28f0f334c1c0452b990a2ba42b583d5054614ac58d8aa109122c8445c8b1314e627d46a48dc28a572c443c38275190a2ba42b583d515420f2456982a309122c847a6852b0c222e8c3b4452b954212245908b1511722c4c53989f50a562c5c6a38dc28a572c445388a3519ee22cc2958b1e974713644cdca3713ea22e45898f630d8617f23c3cc8515d215ac1ea8aa10546122459088230f0e2c6427887b319791e1e411882516360cbc3e2888d1006370a244c787091124ae495800693033d0c24a4949936e266a3c3ce5911ed122651b8a7319822c42151cc8515d215ac1ea8aa1091203e45d1856b073e321457483c915a60f54550848901f20dfc1c082a3162e0f7c4868903121e2c6c58f8b150f0e03e41c0823f162e1efc4a48b190e4e3d1a4a4c0f906fe0e0417b82751be62f3c46f8a7113e61a8435788fb088e34044c589cd1ad51e1e4868b1b11be08fc3df8a71146a208c79d8c41163112262b583d51542321457483c915a61224240839f05462c5c3df8b110f0e09d44c08b1912922c845888b17146e27d477288b9162616bc39488091eaa27da4a4c90d1206243c58d8b1f12922c524c0c7bf146e27d4278872716fa1e1411f82611301252651b8a7113e628d45398df30ed608fc1298c8b11d634043fa8baf034a35ac4e6894912fe01e418c8eed8b1a21aa6b5c7f51eb5340653889f31ddd322e51b8a7319160b1418847878f0e2c846b58b1b104628dc53989f50e5220043f082bf111e0b142cf859900da02340b18f5507fd1e1e4118f3c854715ac1cf8c8515d20f2456983d5154209d4151878701f20e041bf82f71dda2e8c53889f3121a240c4878d0116362c7c58a88eb0fda3bbe43288631dea163c208840f17530c6402c8ba912fd3bb611f80f91046340459088e70bd613643b38f329a03396447d47878f0e2c6c48689191dc92fde68083fc932f016425f893f127b271c4cb478796220a8c2b5839f190a2ba41e48ad309020f5413a8a3714e228d44fa893d164235ac772891b162a22e458985af0a561e1c7af8cf7163213c44c08607047e2fd43c2811d17ee06fc3294cf79dd2094c7764787962235ac13a8a71146a0bbc7768b1909e209843c28787113233da776ceef19c914ae45c8b130b5e28dc53989f50fd63bb416282bf1ebe2ef4325852b0c993bb61fe8ba5176935ae4118825163213c465e493d873e321457483c915a609d453889f31206243c58f8b150fda3cf441188eb1dea21944318411081e163c02c893d139a25fc18c8b8185e60bc41be42a38ad60e7c1eb8c8515d20f5455083df0f661f141518b1916362e0407c838106fe35ac59088e50bcd35ae2f08a71146a237c481890f1e762c7c31887690fda136478f4b818f8a2c6c3d98b190ad60a7c1eb8c8515d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3f1e073842b06d93f1607c85ea9f873f0c55b83b315393f0e1d583a915313f065aa879d15993efe0de81ea9f7b13543b04fbb86120c341024fb984ce1e227dbce190fbd3ed626285dc9f67022c2be8fb18fd2290c1644faf8f561dfa7d6c5810afa12ca7d5c081010a1b927d4c03f0076180a7d3c1c702453e962c084fa9f47070c0ba4ec780563b1a7d0cacd16ba366457d4f9f8b0a215c04386ea9f3b00ac014836e9f371cdc373c33711391b8e37380890dc53e6604280810dd53e5e43b887f0fbd3e5645b8f9391662c3a7c8c5ab0e6a22727c7c1c7023d3e36267851a9f17071c0924f898e621dfa7c3c79b0f3e2d427c2c337113a07e41b54f8386da0dcc19b82369f03002400583449eff2a9407c8aec9efb1cd439b801a9ef7176c0cf85d49ef30ce42d6889c9aaf0d5433e8d569eef04641cb4f6f916a3dae45b8b009ecf03940a84f639382196c50f4f5f894613247a44cb5802a0ce465a4f5b8f02141c3c44f59868a00ec01e839a9eab01a40ba4f4d805600a41b94f4b807e00f43c44f498fbe290c4104f478fc21d8451fc1f5147d3d0e10c8c0c9aaf18e43408a4300d932d606f8be186de0db4173823694b7188c52bc7af1159294e39485a9099a293e29d84b29497188c523c7bb1159290e3ef82df0fd128fe16d82349477085c39f4a379236355a517c78d19c9006e506801a945727e45174a2793ea28aa511c9ed144d285650a8a22943f280450f4a1d942228724e9ca1913a527464f489d0939f27844e749cd941227324e5ca05139527264f289c8938f27c44e349c193fa2702519c449196902364ee808c936f27744db49a593b6269201cc027007100be4ea802e932300744c849d780562f82024c0270091010e0488042808b024402240438062010a022c031008902364eb808c8027004c046401180220232007c00f0119006e527801a945f28ec00d4a2b946e006a513ca2f0035288e52b801a943f290c00d4a1d94a6006a4e9ca5b00352746515801a939f288c00d49cd9496006a4e5ca4700352726513801a938f28cc00d49c1947e006a4dbca1f0035269650e801a8107020c00d40818102006a01fc03f003500f601e801a807300e400d402f805e006a4c8c9d300350216042801a807700ec00d405993220162003c991000d26164c8898480f326dc03c494193822502498c9c1126126664e089a492e727044cc492f938e24ba4b8c9c712e125764e3895c92af271c4ab4939938e24e24b7c9cd12dd25564e68954917f272c45f494f939625ca45fc9c9117d25364e888be928b273c45f4079929e01e24a0c94d00f101664a28058927f24fc02c493192820162003c931000d24be497800697ff1cdc5ff4c9d904a32725f2c03317c92e2601a8b88999b026c6664d53807e354a6a4c9191a9137be3118dee871b0cf41c64cb788be32da79fc3db1ed53b663d28ed89dbf0cf476f4f3d87b63d2a764c3bf1d9132be19a8cae9e771e446fb4d89873e3622082c03302090c6e04a831a83ab024c0ea40d180420342069c02101a50c6604a8318843b008c10e421f8046087a083c033020d095e01a825684ab00d412a44e3806e138a272c03709c9130601284c0897f009425f4591812e1642021c01f0085164e04b8592808b007c02240cf8042033a79cc7bb18912f8616d8be09e5f24543ae4f2d879a338a793c3c91e7d305e48a8c1699e71e846794d51805a35426b0c03b1ac113ee01f84fa8b4b027c2d240e9805203a2075c02901d503b601480ec866302741984049807201220f5c09b03d52fee01f8bfa823b00ec08e411f8076047a091c03b0245048601d812084e300f4138426d807a09b2092c03b024908f6015823c84e700f4139426f807a09ba26bc02d09ad08ee015823a846f00ac11b4239805608e211ac02b04693c9604d8f24980b00a46024d65805a3592790c33b1dc1344e48c8d129e07011c0aa4ee78a72192a648c5390fcd21c62ca851a8fc710746d941d78fc6075c2278b2110e2324458a4b7189f21e22438c8711e06075a438cb710fc6075c773846b10e237b458f4ee796e20cbc3f18a7313ea21c458f8d13883a333424c4cff911a15e444a4c9190e22c7c20e88b91b662c4a5b8c1d7089e2c843f18a7313ea2dc423588b9162622cc6898b1e96e32c6458d8c91163a2dc40eb844f164220943f18871163e10747738b1719fe235446b8a7313ea2194189849903362e62773c1d7089e2c8451b8a7308961134773808c99231f8c6484ba3847e0df23f1c1d7089e2c845d187e316292e8e0eb8ba31e07113c5908a3714e6112c226808d08723c0a785c5390e5e212c3ef4f0389de1ecc79788e90d5a2c44397884b19ad3b9e53989f5116622e458f8b130e52202429c87e711b60afc5de4ba383ae113c5908f49174532160238520976b14e42c34ba39632075c2278b21163620942248a3714e6112c226808d087221c458f891b162a23a45d188b90d421ab45898b110b5e18642768ca10c0e02bc08e4ba391d222e435086ad16262c4427689478b5e17f2438c1d7089e3b8a147c3a317ad075e5d18b211e9a251c0eb8c93051e20dc5da41d7928e0a3c0eb878b14e627d4642841d083610640368ee71e062c5c39384d11e423c2c43887589e4332144878f4d16413c2e42489249e072c743cc8837163532164a3828f106e) (ReplayFast.packedGroup 6 0x246445d8b691b3a2334350873916962b345b38b2121b241241d78a97152a296450b8a1921122d8c3cf912d0caa232c7fc8d6d0b7e2ef455984b50e5241741038a3f069e1f841f18823225e250c4de87ff20d21abc0d88b3106fe420457d512f8b1e152c431512d96d22b3440483af152e286489748cd9176422448c8b4b159a2d9c590912d21b241241d78a9714320f7c5b191312266195432b8d87167e23342178c530b5e1ca429987e70fbe192c328830903861b5400882c8a2672acc54a8a171fda1bf437c81cd0b1e1864498896b03aa06a41bf8afb077e044c5ef8150a2632d8c5a58acd16ce2c8489690d920920ebc54b8a95142e286459885e71fda1954404912f8e52361c2038c53069e081c2688760a25b446c20390dfa1be35b287bc4d32255367645d8acd16ce0ebc5b490f716aa08641a980bb1ff216a46ce50f791762d9c56683af16d2422426990f7080e233c466834f06a2081c05d8761112e177287bc8bb117a43da895c5a70c16175287bcb6922562cfa6cec67f1b3a43da895c67f1b0d44a62d4867f0bb1449e6c38b54a24b02ec0a951238c5e291a890c7f310c5447e2a88650a23b1eec3ad511b875a35a288cca71222f199c86d51158b4e16a47eb503ba07629d2889c0971f951fee4de87fa94af0f6452b51119342138a52bc62f14ad443e30b8b90a21b15d42d2510b89b212ca884cfa30ca1441e31190b2a20b3aec8738d62a1eb43d4325510390021d62880c761147e1f9a87fca3f0eb543f633490fb819a170287cc5b7067e22727f6c6fd0df2069c0ea858f1fd92fa619e8be8a1ef0ebc829879d20a2101c6cd50dd8e5e437287ac1c30ca143ce19e90f18e6e2272877c5490df143b61358788a1d7101c6c350e984ca0e52873c191015203a2872c1910bb9438e48c8af4a1c310fc5ea50df8caa361a86ec7a519ad361e40488da8817102c6c350db812e024c38150d9875e419286bc919141940de7e59036a1ab1fe451d505f94ce003c009801113a10c6e3338b8519ee01e425b8bab12fa270c00080050fe6151c2a5831b10661c0c2e28797206a417a869d0350ed527ce33389f2a1a31c9c67750cf8b4e176a866cb19104a2c6a865c4d30bb543263c88740a18f00444e450c580222872861ca5d218303bc0994c798c1e31e285fc0a30bcd42f63da8c3ca17702ec2ec4c7982260e5c63c839b067a0cfc2ea84a1007942e64b581d48e87008400f8743026142de0898152a16b134c2ee50b389a61752858c34f205242be1058ba0a15b06a437e50ab83aa3b4a854c7bb0ebd422684483df1f2922be3e088aea14f15bc2f250a595be209456e50a391ae235440f8bbca14333dc5c2904b0b8216fc25e84bb1afa030c495509f8f56335a84ec217096f33dc5c2904b0b82032405f8d7d096e24aa84dc4f10c0d4236394908ca113422484cc8bb16d1425e8258d6ca12b07ec16450938f7622a2844cff911764222848c0430501423e32a8df4a11b20243ad508b8c5e411a844ca9714324002842c5af210a09a430386d520c1421e30c84f10c05421613484f920c1420e0488095050942062d79078a0ff0bd417c827ea0fb33dc5c28d7d209612f42e2507b99ee252c5c28d7d209612dc5df892ea0f3044c83bc6190c0112de25b85be9feb0dfc6458ff5020941d620388d69fff27b47ff89e0a0e73fec70789e0a0e3185c702506f8e521d82836c809140941ae40488d2a0d3219443183151f95419e39b82bd0fc1419620580cd06a1418e0de8494a0c3004c007803ca0bf04b4141502d8ebe1d640f9902ca0b31c9c4009058a0bb1ca44068760a0b71c9c82cc7a10eb5415e4048b54a0ab1fbc2c78862a0a708641a7505184321d1276dc8d711a63b6c32650019fee1a0c34290009dbb19fc46b88d305d616a46f58edd20a206740368bf10ca202a47d150518b5219fc827c6230bb1197e32f8fe8a09b20243b0504b8cd219945d55049875e40a2823c7bb114d41163dd8c769ff7186c7fd504382260542820c693173126fe3fe8059137d40fe5428a491b2140f610c8e298e8238a41a9503b8b4e183c81cc1130c0140de0ea8702a06b09241228b86a067162437c503199ee264a817c75f0eb240b61748234a057044c1cb5029881208541a75027933e264a6aac8091aaa3b5c4694d55903e1ca446a82e705ba1d843f087e7099a15fc6aa50258e52202446988d50eb215740d08696a047032c7f1502187b222c280fc43f06fd40765e78af4a0371c9c3d1877ea03316ac26684b2a02f1c9c3ac501591320e5a809c78b0e7d404631383c71155403e0778396a01b189c7fd500b8782296a804ca19152e400a803c6231c09401604b80930e01400e7fb86930d2240065cc8c5311a93ffe1e38bf894f729ec009800f002227027fec4c1000e26727fdc3d911553fe645d88bd167d3fde46988d708622e627fac95d12953fce19e826e9fe32fc4259855f0aba234a7f7c1d51fdb24c44b54feb8cca3fa625e85be9fcf2b5c3518ad49fcb2c4c3518b109fc7195c2e04fe1880e0d3a7efcfdf07520ebc5674fdf956a0e9455b4fdd91763f6e45c8b009faf3f5c7ec8b330d6e2c927ecc6a70d5a2c8a7ebcb4b16621a8c59f4fd585721f927e9c6df0dc2004a7e8c5770b0214827e7cfa9095a180a7e6c2c71df93f2e2c7858d1b213f26285850f111d)) (q (ReplayFast.packedGroup 6 0x24846684c4986b20f344f443598012002c0068c49142a24541ac907318ed45a67308a18a0e70024005800d06b2185c3dd87c7115628144e48219073e0d648dd907313e93126006800b001231243c587bb0f8e1f0450289c9003642de10c8eeaa15300a401390b698930d64854839f189142a644c8ec7140a0d648dd89f50c2e22b485480cb23d542a6006800b00120f5c383ce9113910d661ac90a9140a1c1c8b48a0ca3cf1f0465450a9913200b401590a88e0f1c1c1ac91e3924232a631488a68e0f0024005800d0e0e28543f68ca913a2003400580090f8e1ebc4e48f3b139932a61ac8921079a32a28f0c77f239b1e14426826c995332a41ac486f91ee2862383c359122632a41e08359122646e41ac891313f2003400580090cf2270443791cd140a18a44538e050f821f1c4e6801b139247840168027001a1c1c7d2851aa3c3478419d88bd13e147864f6824b23c2338450c51e193da0e7c47b91e708723e045eb83d313c1473644c91cc90df0d644898ca886b30034005800923c228544378c4f13f20d6450c8009001600348f091e3142947be3d791ed922a22a28f1ca01001a002c00491e30c5e273c8f68e5b917627c2437c86f1136396c8f751f1805a009c032910d8a3e443429151ef93ea1954006800b00120f644e783cd1ada27428f6c33b179e27b28e6c02b0e7241b488e435993f22804004800b001a478450a91e306b20cec4f691cd179e47ae1ec89e0a3d318bc0a751cd86b221bc004800b001a478450a91cd11fa22ac311806100ca1a5c36d86dd0c76023423088f5083a0c2420051b58872371a1acc009001600348f08a1510de473444d806100ca0d6436e91e897f3092c4e44359801a002400591e1142a473447e835911ea16148e7435993f20024005800d23c228548e688fd00c610e40e491eb011a1b9423289ed1f020d645fc91b5139e0e7c5eb51eb91e222640058fb2a3d3396c34b51e791fa23dc74f830f08c64796427808ca3c71a843568a19239b23f447b844f08aa3e041ac91cca3c321bc44d806100ca230434f8e5b8c463afa607c44f1cb521be006800b001221bc50a8c0f0676472a8efc7ed003547765df821b0426476e06691d9897a12ec5d04c0f8012002c006886f142a303c48491d7916628628eac7eb0fda47463b08a04981f0024005800d10de285460789e9066a472e45b89f0981f2804004800b001a472c4f689f9068e0d141f48c0f143223dc8e886a107b2474e5e789ce981f1ab460751d193da27e40148027001223dc47a86a11f1616145e789e1029a07748e7c8510119472e4f689f90052009c0058009239a0d148e58a19089e23dc47a86a11f1616145e789e107b2053424881dd060602328e6c3cd1e99472e4fc86ad13da303e5e78c0f13c121be4378915237121be19d89f110de472645d8a18a38f212c7d851c38afa19428e0c029004e0774087814c90df23f446991c11cc20f0422a8c3d186623d44378585238647140878141011a0c0c24b51c58052009c1cd814d061a077404651c38782018c03080091f1e3efc1cd84970f8e0c3419851c191fa46e68df88d686b33e041ac91b8a37f002c004842d083a0d128dec85111e946ee44d860d1d7d46e67c0842d1e9946de4248a0897f30f4c5fc51b59e9a235c5b68bbca3672034405806ca36303941b651af8f82148a8d6c4ab0aea13ea5c3c4df09c22e1a8d5c433086a01b2604c8d511a610cc21a8c089a2b2354469875b034234528d4c16b0ca1469e2d18520a34b128427d51a38d563f128d0c3ff05ba10128cfc2310eb5467644b919ba2d61cf28ccc45f07f9465e49688bd16054656118880d10160dac1b7819d00d9464e45b9191925a2c0a8c7ca7f0022003c50f4b9f84262e7a698c72f1a6146361dd8394a2ff00dc5d5917ea3170f2c67151898dbe214c47d5187921e330a8c2c0bf2307199c2e05181837e04728bfc56d22fb06cc5c2517b86fe0bdc1c05179817a0d4285ec91f217945de3df80470a3d3ec644c8fb0a2eb133c89551738022004c01d517183d2055a829c3af20a545be014802d0bbd45b630f8c32a2d712d42ea51698c5224746635167814e03a28b2c32d112142ee10c90bb06a5458e49088aaa2c31e64561515f8f2a20948a6515d819604c28adc0c5125d4566490900c8ff7250c3fd5043877e410a8abc5a90cea17624fed14511ae19e44fe5047924218a482351459fee1a3c8a251558d9e1b2c8305153896a454605d85c2a29f0864140514d812e02544354c99903a32628a5d08304322a0251bca3722871ca48a15141a282026c04f83550e49452634485a70bb1451e0f486151bf545167fb8d6b085e3b528a1c02b005a41328a0c09b013e1c8a89fc037006617a289ec6790d861c7a89dc591227301644d85137897a1fbc8284a37985a10c451b513581963a42899c61d0cea16a48594b918c222e42874c33d21d144c623e839aa25b09143b550ffa1fe1f8286cc24121a322ec57250378c9a439c2ee4d9d901225ae3d290d084830f7c7ca88bb21122da448a82408fff24e449f424191762da45668a9514b2285c5a5908916ce0ebc6ce8b21209243643ff8b551f820864829835307ca032c062873f0e8224642a584bb0b7a2d8c49f8931127224bc4b5804303e20a141208861206e233637c81ab0e051ffe45d8b692112) (ReplayFast.packedGroup 6 0x46fc8dd4181913600340058009030203fc0788a2b13c206b4513860f1d7d06b60c080f113c20024006800b01fe28ac05180ef035a00a401387130c2a47d60f4814e8e270034005800906ea280491385c0835b00340058009030203c44f080ff1456028c077889b23ea1c4c50c8a010b82195c4e086d720ed06060d68a01244a0034005800906fe10e40d68a01243627d49108a19087e110c4e3833513a2031405285c306a60d440c082d3080e2efc4ed800d0016007400486550a9235f446b8961142a19840b0522191ee330c3508c64a43700340058009113600b401485dd0cea1a245fcc9c1116a28520d6c00d00160024763889b24360dfc21c81ad144e3afc30589f90bce1a84356886e835b003400580091d8e486c1bf917b07022fe41ba9229177e17044f4833513e210fc50c81ad244246fc50a5229801a002c0048375244f195433391b914292fe644c802d005628143af800d001600243d287bf17f22732763c00d001600242b5801b06b2287444c878b0f323b1a912d1f5121e286290dd22513ea0034005800923ea286490d9227244a27d4006800b001245ec1bf80030ad6006c4ed89d50b7e48a437c86fd0b1a163c0d490310981486e006800b00120dfc91289f5087245ec8fa8a190ad6006c44c802d00561a8447d88232456170491480c3140a1d843f5886524360b3c48188c9142948ae006800b0012489e3339226a4530034005800922f60dfc8fa922914314896006800b001245ec1bf91f51432226c01680291d7e177432a8715140248945029229835a489e4818a14835b0034005800906b228742b5801b0f32276c4ea801d242e232445b873f138e0b4c19a89d108220d3490d80a50df206b47e5522591363afc01680290bba1c545008655001a002c004856b003622644ed89d5003a00ac3af87610f161fac4658a15119222dc4e3833513a2103c208921b0df21bf40d48fcaa43710e4006800b001215ac00d89d5003a1a840d988fb2226208c4314713913600a4013800d0016002407780ff01e228ac4f086150c021c4c0a751f5a3ea2804006800b0012246c9065217801a002c004856b003622648eac02d005647528fac8df06ea15ac006800b00120d6450e86ef124a46fc8fa839f074a3d344f451f586b2237c2b586ef124a003400580091136486c5138ebf23ea182c90b8c64a4370034005800906b20dd446f856b0dde24948df92210b86170432b921b1381488e6c38a04a443031405f921f93d2278490ec3cb1e99486e2b5837511be0d6449291bf0caa236c006800b0012226c2de9217014a0dfc0ac8439087e19444e392198faa100290bc029004e0034005800901de03fc0788a2b13c218640a7848b02a515ae006800b001215ac90b89191429485e8eb890d0ad5485616287e0a427226c8f9c00d0016002432a866710eb37ac5134387801a002c00488f311ea072421c83871f02115c4f683cb011a273c36f91f313f115ae006800b0012484c50c856b10ea0ccc1e589ed139e20e447988f5039210e422b91f3011a1b7c5154875a42621d450c5213801a002c00488b3117628544e388030eb9484641b909ea40b0d4c39d85c4a3ff074c3814ec79d8e2812441c60b145515ae006800b0012220c50c920d00160034004856b144e220c50c802d0052226c2ee91f98cfe312645c89c09107312443acf81196515ae6248883143247e47c088f511ee211c42288750ad602327c0c44f08aa3e028fcc883143216ec8fc806100ca36c446991bf240a115473088f523fe211c34b920f8dba02328fcd20f113200b40158761140a220c50c800b0012003462489d106b22874031806123f20ebc1d289e514460cbc19d8455086e12428fcc34f043247e2907c8831432002c004800d1892274420388d5142a10344e3844f1d8623d447b8493108a06f404651fd83d2125a441c00d001600241ac8a1d1892274444183af23f32794844c7c523f5220e8fe87c5001600240068c4913a22264016802b1392220c203834f043247e2441c00b0012003462489d123fa272444184910872237c84489c7067627b41be824b0f562822441c00d0016002444c802d0056220c3b08a0504320d3c20388d5241b22cc50a51fd801600240068c4913a247f444c8ec7140a47ec4e48219069e0d4c20380cb13c24834189827f047e003400580091392237c44c9089138e0cec4f6824b18762822906c00d001600248fd89c911be226424884990872077484489c70676112c4f6808d04da0df41258a0910821e028fdc027005647ea8fec00d001600241ac8a1d1132009c015878b1d8e28143ce91fca41713c450452098f3a37da903c1c903861002902c06100ca2f9c90186db0d2d480e3688be6a40307140a651ff91ea23dc42388450da602328fac89b005a00a4006800b0012177433f868913821a9c5004c49989247d450c51fd93ca47ee19782aea3f328148fbc8010ec147d619a8e5a98cb179c4fc4c499892319436f86e1011a211c8f5c45711e9312663289f918920ccc4f68f4d0052009c0048f8b23d647cc4f0814d08de23d44238845011947ce006800b00120d6450e80f907560dfa8f5c6a113f2003400580090052009c0de814d23a5312619989ed066a27c421c843f196628621acc35913d20cd44f88009001600346248f4d085a46ee45b8a14a0e7))) (q (q (ReplayFast.packedGroup 6 0x24006800b0302489a4fec6a111f521be3d98cde8e0b1c144f08009001a002c0c08a230666484c4378a1913fa31946f583bf1cc23e042c291c49bd70024006800b0302288c1998cf1a426240c7c088f498cb03bc0898c6493fb21bc50c800b001200340c08a23242627763508e6090df003400580090302288c19d8e5a8e0b226c6f589f5001a002c0048359143a0604511833313a20cec4f892130762032c1a8840711ae240c8e44391801a002c0048359143a0604511833313a2484c90d89f50e0a21bc46b84070722273c43ac3b11ad10e46004800d0016060451192130e0a21bc46987eb1d8e15ac00d8029004e0efc8a381e913f2053407783910bce125c35092288e0b0024006800b0302288c437887513c200a4013870501de0efc0f4814c90df246c9094705801200340058181144621d44f08009001a002c9098679138200a401383bf228e07a44fc814d02ae179c1c887050d6e21ba43ad21b13ea003400580090302288c19989d10d77032c1c3c6550b810606006800b00120e1c4fe837f13ba484c0c080ef11361aec515860719e221d450c4cf19206354a441c82b19e121d60c0800d001600241c389fd06fe03bc44d86bb1456181c2b5801b10ea20949054875801a002c004838713fa0dfc077818111361aec515860709b23b1c3b4920a8d7721d490983750016003400491bf070e27f41bf80ef06fa06042b5801b020203e44f0921d243e286435d888313c2276c4ea8029004e0734732814d048e0f544f246bb90561aec47448838302002c006800924260dd48df838713fa0dfc07c89e1243a487c50c89d1020221d4763889b13b6275400e88830caa37ac46d88d713ea1fac48d8a011da63d3c356873d0e7e23a42de821b191641f2441c18124260dd48df838713fa0dfc07c89e1243a487c50c80ef1106280435686fca43f484c4818f8111ed220e014802703d218ac0a74875910606140c6818910ea17044fa4f4d923636ca441d21306ea002c0068009237e0e1c4fe837f01de0df40c0889b246221d44fa888306a227a47a683c9079627244e7824b141203e484d8a2a91070334064921e90eb003400580092426226c01680291d7e177490d867f1402270443a86a3110548c6006800b0012226c0c381830b82289c75f921b1402074c915c62513c1488e2a185450b7d46e60c68e67831217024fec181242610e44fe8e6714313d3e911921293fb00340058009087e271c19a89d124260dd48df844308823b1c2b5801b1136276c4ea801d1172238c47289c113fa37ac46b88db1b0e27d448d87eb140a46e450049fd801a002c00492130ad6006c4ed89d50caa19e433f8a0113ea1be437e85c11ada16340668e64830300340058009242615ac00d889913b627543508181143227f448d8a011e9e195446592170df21f7c3f3858d1046161418488e91172215c0468441088627043b286d9129619fc4fc8c2113ea17942df849d09c93d3e0058009001a060450c8f4f087e271c19a89d1088611042b5801b24260dd48df8d87140a236c3f5889b1bd627d44fe891b14023b1c4ed89d5003a238c8dcc73f10c6086c109858d21413d3e006800b00121a842b5801b06b228741c381811432484c1ba91bf1b0e281446d87eb11320df4474823f1176208c41289c714120cd43c087b313a248244e449fd86ea484c8dc8f4f2426234432a800d00160024350856b00360e1c0c08a19101228143f58ec713ba276c4ea801d24560dfc1be88e9117622e4416882b0e7e271c4e089fd03de0cd433f8a0113a227d437e821b034e4282915c1811432238c0058009001a060450c843f138e0cd44e88439242615ac00d8359143a3d3c4048a050fd60dd476389dd00c2219445c8313241227f4248922b13ca0f547df4f4f86ea484c8df88d483030e1c0c087eb1e9d48be1f782c8a42f003403292169e9f0dd47a7522d829a278290bc57d0c7214f27a7d213237e2f221c3c37524260034005800906b228741cf83a513d246fc7a6418186ea485c0c088f124263e048df83871e99060690b800d00160024350837524263b1c2b5801b11ea208c43283131702060450091bf2456235c0e68f4ea457484c8df84948303161441186a1001a002c00481811d8e276c4ea801d0da61b3404689f910aa179c2f289cd020237cc5c3487591360034005800910e9485e481921290eb1bf432a866910e9484e006800b001215ac00d89db003a285490b88b7138e0cd419d89d113da48ac5009213119222cc45a8411081e28644e0844f245a23ec35086d713f22f3c7f685e6a45b0024005800d142a48ac50088b314320d6450e856b003622dc4e3833513a20cec4f683a52426485c464840f08223b1c4ea801d10462144427886510c602345c081a5222548ae006800b0012285445b89c7116622d450c91cf138148a639083130b1221b28e7c44f2377243c6694181801a002c004818114460cec4f891bb001a002c004818114460ccc91489031cc23e0435091cf11ea27e42c285e701de03cc4f083bf238948a6004800d00160604913ca23067648968e489f0a39f0024006800b0302288c19d89f123920024006800b0302288c19989031f021b8436f91cf11e9488642a808c8e2722f44e041ad84be11441cd4181801a002c0048359143a0dd40c0839f074a27a419a8f4d13e2) (ReplayFast.packedGroup 6 0x240c08823246a23ec47a89030e52285445b8deb116a271c72089c1058a1b6c90751d5834a2e1a3aec9030eb93f86006800b0012487c4e48391246e274471c886310d61fac8ea8a1512061dac46a82771fc148de2dc8181005200ac1da836e872306041cf83af0721450e006800b001222cc8a152358b72208c4128a19121e48ce22a88f4a3d300b401591e8a287450c50a504d8e5241328fbc02d005647da918c42306e147563f691d50e522812913c6610b811e0e3978782a443031405250cf8c1e433a8f2c5fb0a35474e49f8971043d45c64299220a15f0c143f04db3858a11842024215842a42ba6b4c7b111593536162840498931a8c5e749ed825e073438f45b9801a002c00485b9143235346b48a11244e285420e891513da36cc62449ed9a9a0024005800d244e285420e8d691422245446b8f2f00563cb44e885b9143227b40168029140245c48f289cf23a6176c2d3906d13f1474e1d18a0103020184006800b00ca00244fa8697019641b451585af1156229c44e83d70e8e27247488a04a2e328040058009001a45c483691d2a45b0184016802900ca176c8b785a90d3541b63568bce915f247c4574b7581962dd26b4cd4d030200a40158d6913d2105c1b84d6993da16e450c8d4d001a002c0048d6920da4832915c7a51a9538e6016802b0f161e5c71c506d801a002c00489c924562814836802d005641ba915c3df001a002c00488b3142a107410c83a524120d4c1a781890012002c0068a1513b600743f582d7082a26244a187ef141a246446a5229888603d41bf4f6387aa451a6f5c00d001600245008deb1ec535a66b492278b72475a90fc02d00561efc8f4c7290ebd35a64f68d4d0b722864006800b001228548f48d69139d37b648c8dec9ad30024005800d142a0f7c6b48a27189248760168029243719fc909c5a90bb935a61d280cb1ad20d4c1699212a42f011409a52138196276c00e8d6d0b8606342a4920b882a47ee4988986a3e719543448d6d13e947a6006800b00120f548fd801b0b7228648f48a011a9a10744f683a50302276c0308029004e007401591f3029a054c0ee920b08f20c8c24683ff011a30b40bb85650a7228143cc921305561ecc4e6882519c21da430c89f90d5a137c5f285e6a4270c4c016802700160a44139872f10961f7c3f5886d0b1213bc28e520b8016353420e89ed0302009c01582a5055e08fc1be843907fa0c143d98272a3f7353420e8027001600ac19791fb1a5a0a943d6844b04e534b648c8d2ca3e70f548f48a011a9a10744f683a5030201840168027001200ac077837f070210e411f83ff07fa0a940df82fd024a05dc04685af0daa14e4325865523e607340a087030b1213b428d51f38052009c30c8156a3d3353420e8029004e002448d81e9228e124c0a68615089a04928f2c029004e00241ec8ffb02ae054c0ee8124a3a718bc4f051718c2e28aa8a3c029004e45c26f5c00d0016002433391f30b52289a6a6d2250b7300340058009228e28546a68009001600348a38a1520a637ac004800b001a451c50a89ed0b72243c500890d003622dc4e391d30d42060401480270dae19144fc8f8b07fe2f3c24384812459474e0c0800d001600248f989f7140a1fb445a88c91382101c36e86db07fa4726162808c8b7316e447a51479bd616e40058009001a240c47a844f08ae11644f8808d0db61c4a6f5c5b91bd542b623a871e9bd723cc6f588fa9f031abc8564ebf8202179a720c3fd0fc2101c3f588c89bd700340058009120628546a6c44f239516e64f68deb0b7227a422c8e4113f2353447b86a1030200a4006800b001200ac1b783cb23a535366a689e89c8327a422c86e11a9a23da209c931130e104a6a6c181005200ac1b7848106e116e6006800b001237ac22c85b914561b8447b8903142a414c0c0800d001600242d788b7138e05c472045b9801a002c00489ed1bd63e0450e8087004e00ac8e485b90f163534506883f139a09cc3cb89e5065e0aa26a6c78b005a00ac3cc87931a9938e66a58a088b73178422c806100ca3afc2dc8e39228e1a5c36e88f6a28f002c0068009228e285446988d7083a27c43e6871323a31b743255147801a002c00488b7138e451c36e81710c9938e60c08061001a002c0328009120623ac50a869f113a1f5c45a864b138116e622c818100c200340058065001216e436e88f71206285434f88b7138e05c471c864e9d7f003400580091f0228040d28029004e3afc2d489c10d462f3c2f389e101de07748dbc625029d3afe4118ebf236e37cc915800b001a002450e8a01074a276c4ea801d01f22f3c8bd83810bd21aac1258b8719ee02f449a8045026147266f591c588b2243c8dfc6d311ed451e004800d0016414e45a89c09f031164006800b0012242447b86a10dc2071c0de89f923a600a401391e89e9f12141524deb90a247926e6c44f19e310741fe4705830200a4015856b885a0dc21c8cf9d13d10d6620b83fc83031c1432a839114020034005800906b228740c08a2306662744909856b1132018c016802b1bd6240c7308f8119e21a8437e81cd1b9a27247638495080e234482991d09d8f0c0c1984dcd8722280438286550012003400581811446484c6f58e610d421bf40e6921706663e04481833b1132018c1de8493092e23441918dcc9bd7)) (q (ReplayFast.packedGroup 6 0x9c015800d001600241e083bd143a27243ce9049138e018450a80c7881e0d3a030c5b9089206040308009243a10745198177037e06dc1ce823f04fe0c4c18b90d7092902360df811e803b0024006800b04f628142dc802700560ef44e48219069e00ac006800b0012009c2dc827b140a0ef44e4821900ca289c1a980c7080e00340058009004e16e41e08a1d04f628141de89c90f3a08644ed801d011a285490e85f30e82152c4a189890e0a3fe420a47058fd62f222f9c27b1bee2812046c00d0016002401385b90782287413d8a05077a27243ce8219118a1cfa032c27b140a009c01585b9001a002c00480cb077a1c1a031c6a30bc900b6660851a8053046c1ce40278b720604006800b001200a450c8455072e0e5403189ed143a1c1401388f511ee071c4514027847e16e422a827b140a00b4013800d00160194004890d121e02344e6826f1d9a022c26c85f2811b47c450085b9005a009c032826b011a23ec3be88530be7169428e408d81de00340058009038e17cc4fa808c8e0b16e40148a1908aa0034005800900c627b40c0839701de0e5413d8705121a243c3e48a0104d61ddc47d81c7011a46244fac6db13f20da44e047058b7200a450c84550016018c4f68181072a27d450687ab0e0927d62dc818108aa0e5413d88590f921ddc47a49ed801616e40c08455072a24247ce87af0e0b09bc18688f480c706042dc8029143211541cb800900c628444848f3f1e523c62031c00d0012002c0c085b90052286422a8ee1139a422400d8395072e09ec502878f18c900a6459800d0016002450a87051432396c006800b001209ec5028705143242bc2dc818100c611246568a33083a0ff41ca81bf060a08fc0148f250926123c48c83310036098c67089cc8e0b16e40c084551cc2451c0e38396805300242dc80290c22047c6568e5a8053246c00680090016273c38289d1005616e40c080291ffe45c41cb80ef023e45244fa80cb070e27b28b8c91b00160024006870513a216e4228808d0b2e47cc38d4fff8b723ffc2dc8181005a009c0048397072a047c2fd86cb0a36023438882ff092d42be2dc91c1228e42bc8b851478b72060422a8e6112060e5447a830d228d45c650085b9030228648b8839701de044c78389f8a2df11548c35169872a0e64229811ea0eb41d41a850a98b1214727b1c6b70bcd319613d8a050b72002411f825f0ed633844118a1911f61a840e38c65011a1b7c7c74f199f1e23da4f8c61f120e22aa4f2c8ff11ed0da635185e680570034005800906d2289c8e48a1d073e27c44e883b113c2189413d8a05001a002c0048369144e472450e9169139a1e3c1cf89f113a20ebc4f2802700560ec44f090a923960a9411f876d09b23d8c500802d0052055c8b781cd0caa3c6438151cb8052009c2468e52a2d30e7c006800b00120da451391c9143a27c44e883af13ca16e40c091691dc142a6006800b00120da451391c9143a0e7c4f889d1076227843128009001a002c1b48a27239228741cf89f113a20ebc4f283b113c23d8c50085b90052009c0ab90a922de07344fc86550dfa1a843568d3914313d8e3108f62a39316e48e5916d0c4647228e5c00d0016002448a890923ae28528e4c5b9186624549165171943216e47ffc4491cb50da60058009001a0e7c1b48a1113e227442dc81811ffe286422a8909072e45c44e783ad13ca47240e388f6a2e316e41cf818108aa0e5448491c1239223d4451c00b22e2228a8e4c5b9073e060422a83951212097c47b88f5228f161404651438cce16fa7ffc00b001200341cf8369142227c44e885b906ea450c4e483ad1166285448a8ffea2870da4508839f001a002c00487c7116647b450a4f9d921222a24f8c1811f390da68a18a0106d227841cf85b913e2451c8b4c455089248928a3c5b923820604006800b0012451c50a88b5116e22cc4e089c714320ff478e91c8a28f16e48a3811318ca27e435086ad22d1451e2dc8181072d27c61b489e1073e00340058009228e285420e89f10b72060445d8a191cc211541cb86a118c9451e8a3840704f628142dc806300c2230433384371192112445987ed14322834659c90d1965451e006800b00121c148a34369873e0604014800d0016002401583b113d21c141b49147942a105c8e55143873e0604014800d0016002401590af139e0ec41b789e8a15f18ac8a3506f8c963f862c287de9e3b213c36d88fa9e0b21243c44e4184de0c348574e3991f621dc47b4a09877e27560898cac8e8f044c30a8cce8bdf0c2c137427b80160024006827b142216e40c08747143217bc00d91e90f161e8c4e688251176271c1e084491e091d1e504827b142200b4015874720dd228e186826e8e8f47a43d18e390b7206040048747113a27541ca839d078e228c47b85f71f1d2756006800b00ca09bc045830d060a23ec4ea87e89c7316e41e28deb92123c72504c4550b712756321853c84f709ec504802b005a48aa13dc27b141a17be39491f687232434919427b801a002c004921f139248dc4e88e390b7206048a18a1908aa37ac7f087690ed6162411f8395073a0efc394800d0012002c4e780ef243e272412484d91c720e44896818113b627540168027003a00ac3b0889d0fd6219428d827b0bde04c44fc811f017a47526f5c5b92286286422a800d0016) (q (ReplayFast.packedGroup 6 0x129432b92718c9629ea937c5d924db01f403d807f0b5222e453d526b94ce49a607285d8a4cf14848d28522a4cb246c6e5526399c21f145454ef9813a026c77c52619016132c3ef85830965497e224925f03222e5292fc3b506d94976197888ca4b710c45cc525988463c22848c38101fe03e41be81af0ed6322c5c38cf7041a24d4848525791ca1afa3fdc6670b7e2efc06687fb119149561cc85ef072d494e00b80eaa4a30b1c3f3524986de0dac0ce9248a49f0cd41b5924d883e1084036524b866e1cb41b7836b0eb61d7c0ce855f24930bac03649c592662712923c3410686288a922c46110a223ea921c2c507fa0c3c3f05241883605ac0d1523f8b4e18342ea523d8ac20684036523b831e05da91cc42511a948de46b88d3084e33a291ac2610f0148be2758784a45b1b84915c45911ed4896481921f90aa47aa90ec9830631483e5358011001e004c51151f992320cbc44a51f786721cbc19b8f4b06660cd47d88555094612a43bf878904da398c3d68820a3e7168c49187248ff70b54500854b0ff5346e1be88231a3547c606f80e702ed470e2d491c31ac547a60598f8ea3bb297c0088013001e273a8ebc58f0cca28128b4c89b22d146b629191ad0a3d47560ce80e8a3970dbc0568ecaa393101c21c809d013211ac22a8a6b069e0df41038219047e0a9453140c78436031a8e0c49d0bc9302603e807b00fe16a42f286a314f500260048c08a35700248d55155801245528b9c00922e532660048c98a36700248d94d6b801235aa801c0092005465600491949a2b002468a4edb80123b6a851c009214531e60048c78a00300248004d438012350a830c00920c1421600490849fef00247fb4d55801235527e6c0091f99020e00480829f3300247cc4fb780123eda6abc0091aad020600480808077002401d4f5980123d62042c009010900f6004803c9f5300247d4403f801200fa7a5c0091e953f3e0048fce999b00246664d138012344a76bc0091dad33e60048cf89dab002476a4efd80123bf270cc0091c313b2e0048eca99d300246744c8d801232326a3c0091a8d314e0048c529a9300246a44bbd80122ef2600c009180101b6004806c976300245d84b9980122e625ddc009177545260d08195080142be44c8f04a11347742e05041874a03e46208bcf06fe45ec2f4838122fe1d9c8974fab801247044e5803d007e22648208785139a472c3118a1d0f1e3eac3f5803922923ad428e855b239141068e586230012472c8208fab113626dc84488d70a1e17740ce8b98a113002401d803f215e00248e58a1d2382272c7d5887f0036422438585e112063e628e5c0091f5626dc5cc80091f56226c82085d50abe470425a85d913961fac01f8039033a235c8e485210f161cf28e4c0092382272c7d58085110a006c2d289130e1e422450e51c190123eaa8cdc62501d1422644d908920823eac3f5919b001226dc7d58b9902fe1c4c4e8880f0076226c01f86071456422442c90410fd600e4042802f134a2644312861d139e287c2d283b11d6a177428e80bb0322276c2dc83530c9a086410d89c113921a8c1b487b30bca03cc4e684df170e2e9c414916da0aa35f28a4c009136e400a820c0091f5626dc8204fab801200ec01f8fab215f306c5154fab801245248b68689143e021434885a50cfe270432a803b007e00e42f086a31f561bf40e690d7236e273c5e78a230676398485789c6a2e3002444d9170a2db234c8b688daa313154429e517d85ba48ba844c009113200f401f878b0f2642228b8c60d1f5145b6004842d08e2120420e8f58a29300244db8c8ca28f064c0ba514585ba1f9a86bc19f0d2e174c2e7851aa15f22ec4e94fff85b60b2260ac00918293c86790890313a63ffc50c50898f0a27327ffcfff1e42240c4e9842d066a0db405d871311b6195445c89c10cfe17045134fff9e42240c4e9842d079611dc45d89c71ffe41fe38988da9fff002419a8caf010226dc7ff819502ee0ff45de82db06e13ffe0cf91f901d53ca60cb84949e4310b438988d49e33066c0f54e5b832a05da660c42d123230b2632c3a5069d28462b4917c8e2700243898809136e2e6421a880f1022200c01f8039010a28443498ed5033e135c2d2836d06e208dc14f851c942300244db8b99086a1fac40488111006284400d4713801226dc5cc84351006006c40488110fd60cd43898a1191ae240c5084c15904620947a589cc8e2700244e389b710222ef43894ba186da0dc41e882369423002421a89d3010200f401d80831422287460a83cd122a235c0cd819f09260db45cfc33508d128464e587991422286645d89c6942310d419a8a11079208dc1b8819f0322235c23b8cae9423272c6718a0d840e1cfa451c0091145281635686f8940312f425d8b9e93f319fc2d489f591b638d42ee49e99852137c293849e8e0b1c1c38289e113d127b62f4856d0bcd1c1639f8a3b0e0927a681a8b8504fe0b445d549e1849241fc3b549db81ee179c0d5812e9147246c8a24707842e1c161068ba08be70ef42248f208b73084c1a9427b88aa06061de839a80cb03e409740619006222a015c6291c09009e3e188b0803b24848b6400d8e5e213490a40098b72009c00483bf13c100262dc802700120ed44f4400b91fe23d2004c00d001600240328a27003a09ec502821b0b72) (ReplayFast.packedGroup 6 0x1ec03f872f150e1e3c39e87eb1d4a2a5c37586ad1c1222e45458a7b24f2223a752c4b115261ca43a78a830ee22a3c3978a870f1e27e425a8c390e7927e62588a930e521d3c04f809900fe1cbc39a89f90a3a44ac27d4d9fa39223d24fcc72909622a4c3a788970baa18744fc4d959006367a4fcc07b00fa01fc4fc8a7b09622a4c394874f112e177454185d50e6e1cd44db80df20be036452f8771151e0ec405d872f150e16e405380a10f1e286c04789d914fe49d43058a7713b60da435180f90bca29ac5c38ea51c5636544188a969d4b1ca42588a930e9e2a2c7048ea4a4eb27e439484b115261d3c03d807f22561b924fcc4b115261ca43a788970bba1cdc39a89b701b2297c3b88a8f00fe01f403d80df20be0ec405486510fa227e2938c67f0d6949be04f809909a6147281ac5bf14e512c693784b10d6a0d5432a889911662a5c39b9035119222dc2038a6f1c8a1cd447989b70fb245ae0b98402a06b1fb4545890d1ba5392610c8e489b2b225c50d808f13b21da43b584d90c0e29dc60f84df13b61f1481a8a6289631cd439b89b7096201f403d807f116a29ec721889717713506208834e8e9b22641de83968963300c46084b10fd61cbc6ca874d0e6e1cd43e889b722d649c493b92751a8149de44b809f013201ec03f805f09f61b9428d86511d6202a42ec516b896223043978d95150e1d3439a8737136e1dc45478a830f1e1fac350873d1a8212d493a927b14ee29cc8e0861d24ee29fa3a6c09f01321cac3db874d0a3a148c2f88fa49b2b017402f8729104112c66ca84b11516027c04e8839121a224289cc1832272164a4d7c9af0b2512c644b916b0baa29cc258927b80fa01ec03f86670cc229fc3638a7aa4eb01f403d807f0dae1b3453d865b14fd12c639484b11a8145ae9378771151e49d453b86a100fa01ec03f87990fda1cf439b8735238226dc6a0927714fe1b1c30e916b14f549de2a48771151e225c047807d00f6276403f86670cda29cc25f85dd0c4a037c4ce8a5f20be01641d880c69a831cd439b89b71132225c03e807b00fe232445a88b7080e29ec53781731a82194293ac07d00f601fc36b8de7916a29ea6cac4a7096a225c02f872915063ac46f38a8b1b2a1e2c3e2850f14c617643a0821914ce1cdc06f89b6a4e3242c8a04de78ee22a3c25a87991c99365604f809d111e23ac44a47718ee249ba452c6a10d4649c23b8c7710c461cbc4528a8b0e721dc404f809900be3ac430b87c11b292296452878d1c39229693b872f24ea2a4c3f687390ee2027c04c805f0c463ac44528d959bce12b428e48a58ee2188c539862914fe199c54388a50f8e365453152798fae192a93ad275182e299a93bc6170ee149d63b8872f0c2e1cd454387390ee22db43118de70f8e22845318f3b0fd61fb44698a928ee31dc4939c909152e38fe4598e3ea4db1cdc4db4d9591321cfc79d88c9040e3652758c4a709ad382675888bb1c1229ba604c897013e026c03e807b00fe1a84604871d14ee29fc2fe86010d4e12b453d864d0e6e02bc4db4e3f922a2a4a704c7370e6a26dc44c889700fa01ec03f88e9117210e453d81731d661942703c1730ca136566ca8a668ee31ca4541807f00fa01ec45388ab16da1dc454988d30fd61cbc1e6905f150e1f1c93947719806229c3b88e069ba7027c04e8e3e8ee31ca445587711ba5371605d81348ee32a0c3b8926d152622ac1cf8e091e8629bc6bbc09d013635da3b8d26d152622ac453807d00f601fc6e288f50ee21ca45438a830fda0f3482f83d724e73cec531526f8e522a0a936cb6d11ae22ac46987cb08d623d2935c497089e10da932cefb04d92ece0598bb2a2d7198453950d38136026403d8cf2985f1e946174f31888220b44744e9787aa0552746c09b0132170c05d80cb1d1933ce0ab8155014e0492672ccf315152dae4048a929347268c5b58ddd1812179c4d18b6b19ca03bc54387b314c61e2c6ee8c091506027c04d80991d2e297c0a78f31096a3dcc28d4f31817601f403d807f0b8629cc0728e2720bd3a5e0778a870f562a2c3d98a630f1637746048a831436027c04c808f13b2017c07c80f314d63dcc28d84b51d2e29cc26b85bf0b86126c0c5873d0e821fbc3834e978e5e1ecc531878b096a13142808f3111d210e476f8e969e631cbc411878904d23a5e4db874104323de45334ce593462dac6ee8c09013e02647b985209813027c04d86a10d5a1c7453f4b6b93462a1c04f80990f4a30bc290852314e6136425a809f0136179435086ad14fe1c7432a85be9347178450d809f0132023c4ec8f311812268c6728a730bce179426c84df09c23a5c29084b50f7e1edc2e18a63151642fc41288e9035e434a4d1c9a316d533963b285e11c661edc2698a8b1d2e3392798c765013e026403f878b24cd30263568a7f00f601f403f86b714f6026c350809f0e3a19e46e54b6ba4ca29fc3568a8324ca29fc2f088df00fe01ec375878f16d6297c9398f310136026460485e71d2e03bc2e591b69e6345ac3a0926b040e1d942f0809d013208645318e330f8a2a2c67083d51e614996932914096d72a0c46f85e100f601fc53f86eb24e649b4937916b024e1e3c03e807b00fe1cf43f588b914f6372c02e805f11b6358c5b5842321cd49ce03e807b00fe017c53985e51d2e12d426b8d650b7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a0e0f98236a5031ad486c527b8fe235f293bc5b70b6a26da936c09d01320abc0f982ac9d4f0abc15681f304751dc603d805b0ee2005416381748ee301f402e89b702e60b2235ac771121e1ad22e3c4b10b8e1334753525781760d440728a66a28301fc02f85a90b5a16ac29e8bff136d3d7e2668f5ea13b215c3f046b58d6a29cc30e91409fe7112477c4771a13a2a5a35ac77115261ad46014e098136026402d8de382ae055405380ec8d6b243c35a4ddb872e3fcc1cd46b58d6a18ac8a049518fd61f7a35ace09013e026c6ed86a10e422db4704909d152e376c350809f01361c8435a8d3914d6378c52f86330dde2a3c1d58950a14f339c5354ddba13a2a5c7048de314be027c04d8bcf0bce29ac07790a70e4219546ed50a7a13a2a5c52f8771152649ec6edcd6d1bb542763b88dcaa0ff1ea46984eaf8b6a2272756c93313721afa741c3bd1dc139fe04e80990f161e4c3cf8e4e9cdb15c48534bb98b6e2ee270ec22b06e138263b88e091525254650d808f01f22f3c8bd8bd713da06cc4a892569bc71dc45498de31c1322cc7414de394ee18448a04d818962192c29d8e9c981316bc326864b0a76227405a8ead068226da5f5c5690ae2218a3b8c91b0ee126a629d864a8ee345046048a8f17d645044d48e6d0ee2235c6f18a832282360430e8a729b03027c04d87710e421a848a085e711ae101c50d808f13b218ac52f80f3019635b42e183570b7212ec50082191256061c49b9216935320244d44b778f4e2dda604c62922812f8e252889c9353234c3b8c6790d6912c670e89a9152e1ca45418771151e12c4549874f00fa01ec03f8d731206234c46b8cf50f96367c82f49a98e5226a42588a930e9e38245458919188d27e61b780a71d9526a66c0872915061dc4547878f13f229cc35089a900be3ac444b809f013a026493682071cfe1cf425d909d17c63abc39b8735041a07bc4db8a630eda136428e860720fe04641528d9314d52f8e41187290d4212c4549874f18122f8a757d09d0ae21a844d485e10e522a0c3b88a8f0f1e12c4549874f112e286c047807d00f6276403f861114fe1cdc39a89b7014224ac49789a109c61db417c894b0d523abc53d87d10c9542764d485e10e522a0c3b88a8f0f1e286c4ec87690ed615b427181ef134224ac39b8735014226da73fd26d0e522a0c3b88a8f0f1e27e453986a11352225c50d808f13b21fac16a8e7f0ed21dac26c856d03de181c2fe86190c22297c53f87370e6a3abc4db811914d6094c25b4e7f8e5249b4541873b13f229cc73f854d0b7d39fe2b8926d0e522a0c39d87eb0ee22a3c3c789f914e61a844d485e1112e286c047909d0eda13642fe86111cfe29fc4da8eaf170a20c42df86570d8149b63948a830ee22a3c3c789f914e61a844d485e1112e1d0439f84bd097649b43b6876b09b215b427185fd1cfe2682936c4b115261ca43a78771151e2a0c3c7873f0fd6236c46989f914e61d0425d84bd0d4226a42f08899112e286c047823f213a1da426c856d09c617f4610861114fe3abc4a582531d9e29aa757c4b115261ca43a788d30d663aba84ec4b115261ca43a782f9213a49b454b8c090d66184453f526d89622a4c39491ff8e9e30e284ec57109622a4c394874f0fd6234c50d808f170a39fc6048eae9cff12c454987290e9e1fac46986190c22297c53f8e7f13f229cc3948a83011e276442d87f1209647fc5d54d818e522a0c3b88a8f0f1e27e453986a11352178444b8a1b011e03bc0d886010c0e136425685070ed21db430c86110ae20be452f8a7f1296257484e87410976360408380a124d9427611f89f914e61ca45418a1b013a026404789d9040e07bc154909d14c526a603f876513d21ca44fc8a7700be3ac42588a930e9e225c04f809900fa01ec28e851b135203bc2f386a10e6e49dc39a89b714f649e6057864ca4ef179c35084b115261ca43a7809f01361a8c7b18a7f152e24043905263923233d283fc72915061dc4547878f0eca01f411f81ff0ed609bc13988230f8a0e4c54588fb19c22a5a4f4c4ad09f526a63948a830eca12c4549889913520e7c4f48399072e08fc0ff85ef0f8a2a2c6708ea592522a5a4f4c39f0ee22a3c2588a930e521d3c04d809914d60eac1d28a5f14ce053421687370e6a035c83f49a98e5229dc2588a930e9e3a9493187eb11b6378c2588a930e521d3c3f588db080e0d3c3948a830ee22a3c3c789f914e6286c04789d90e760b5410985bf0b86153406580cd018a297c49f8d7d0c5624bc4d48a7f0cae27a2931c72915061dc4547878f13f229cc3b28a1b011e01f403d89d900fe1cf439f87370e6a26dc050927724f2498c82f52798eca12c454987290e9e1dc404e809b085a33d4247891907921f2293bc7290e6e1cd44db80a1040e1dc42588a930e9e49dc53392790f92200c93fc8d324fb11c446d5279813a02641e482a4a4ef27e453987291506286c04789d924c7422450085bd031a0d42752c72915061d9444c807d047e07fc1378273052a498c1cb8455152d27e63b88a8f0e522a0c2588a930e9e225c03e807b00fe27e425a84a71d4a176405d872f0e6e2a1c4db878f01b2037c52f905f07621cf43f588db080e0d4293ac39d052a0e5a752c771151e1ca44fc860b14ee187453f850f096a2a0c2588a930e9e225c04f809d00fa) (ReplayFast.packedGroup 6 0x1fac61c4ddd84822a1c3c686b514fe1dac43188650b1a0bc461f4c398e721d3c6dc887497a31dc4411813b152e1ce43a7834718720904543878d0d6a29fc3b484d90ed629cc44f8127013e026439f873d10c621940f784b5097616341668277043a146c4b68631133e1784271477182762a5c39c874f0ee2299c46cc42d17a1229609d8a970e7247fa3b8c6b514fe09045438a7301961dc444f813b152e1e34093809f013201f403d807f114a1cf425a851b120618c447986d71fc629ea452c13b152e1ce43a787eb1206367c46c477194e60904543813b152e1ce43a7878d096201f403d807f00be13643b6876905f2209c1ad84e9114a417c61f87eb0fc21f7c29e86d70b5e1dc261fc241150e1ad453f80cb0b72286c04789d91e761cfc10d9097096e24dc0e89216914b04ec54b84b109d2365c44e85f51d290d6e26c86b514fe01f403d807f14ee13ec2f284ab09522292120cc3f151e0d6c3d98a63076609047068a9284831ad453f835b0f66298c3d58a8b0f1609045398a1b011e276433387ed228612f425d873f230a170406487069b9707cc7654daf8b6616c44db435b987e090409d8a97024e1ce4424835a987f04ec54b8849187d364e00c84d6987f30fc09d8ea2987f1ebc258877f1c2229dc53580f91b950d6e35a84b1013e026402f877f19ae13ac31884d70a45090609d8a9710921ce43b28ddd024e12c403e805b0482005c00c85ab098a13ac7c885dd0efe315c07487b3066609b2120c13b152e21241ad87390d6a12c403d807f00be30fc5e185a70b5216b429e86e5136e1fa447981fb0482240c7a44c3f987e29ac6c98daf070138964848dc6938b0ccc5e147718ee219320f7c1ef0e7d20d64e288349c1b04ec54b87390eca377403e807b00fe240c6e38cf511ae472482f4d2f88aa35621adc23f06b629ac09d8a971a5e13ac6e58c3f01de11541ce4d2f896204ec7828a9686b70d6c09d8a97096208fc07c8d2e86b704ec54b8d9306b5372e26c84f10bd229da6c9c3a70756298c64a8a8e86b708fc1ad4d2f94ee13c4782435b86fe10e4258813b152e212447d87890d4213642788fc514ed090641f8d2e82771ce404e809900fa01ec02e807f02762a3c1ad905f04821e2c3ce878f1c4a38cc5318a8714d6297c6ba8d93069e383c2038a731b5e0dfc1c08439087e08fc53782a90476275c1a083fc9b5f03bc07c8c3114ed364e1208e3314be3894535813b151e1e64545878f150e1e74531878b0962027404c82071b5e0aa411f8d9301f229dc41b8cd69af3267425f42419b9604ec547807f00fa01ec1ad905f0d6a237c6bc824114de298c20e8e0d2411393e20e88da9af322ec6bc4dfb813a02643d98d5e9af329bc6e5827500fe01f403d835b20be04ec5478d7914be0ec435a8a7f0e72027404d874f083a35ec53592291bf6393c24a891915163f2c05d80cb14e638347ba90bb10ca3fcc10d82cf069d42ee41191411d6a17727e5c07f00fa01ec1ad905f02762a3c6bc8a5f076248a435a8a7f1436023c4ec835306a2086c7068f751fe621944368c8b1f96252c0c28939242d3fce50d808f17023bc27bac58d1056218a727c7390e9e11dc46b4dfb80fe01f403d905f083a35ec535809d0136026402e805b091e10e45eb837d14ee08fc15282070476275c1a98e0f002a0d0420180bb14e605dc30591289af7027404d83bd0892123a6bcc09d013622cc45d8a9314de10746bd8a6307aa393c6bc4d7b80fe01f403d835b20be04ec54788bb14de22cc549841d1af637ec539808f13b20864904834f06a61d0416b80cd1d77152c9054e4f82762a3c03f807d00f60d6c82f83a5013a026c04c8e4f040e086453182a5047e0df41c0843901de123c71a814c9bfb18646fe4dfb8c4a37ea727c09d013602646328353080e02ec2478779029937ee03f807d00f60d6c82f813b151e026c04c89a314ee050c2d38dfb1b9229ac71683d52176298a716c09d013602640aa815701de495c716837e9c670d6c09d8a8f0e7201743c5879d14c60f549468dae9c4b04ec547809d01321e2c3ce878f1c9d0d6e1ad8dca973f0ed47f9435b8e721d3c21688db06b610b45cf8e3300b63aec7ba837101d602a41ff8e249eeb0cd47124ebb8fd604ec547809b085a02745cf849512322a2c3cc8a0c973f38cc1ad842d0e721d3c46f84b100b62e7c67a847706da3dd40754e33885a1ce43a7813b151e237c04e809b0796123c24c891915161e645cf836b040e366c39f4b9f80fa01ec1998b9e86b710b439c874f11be38cc25a835b1b2e4a2a4a4c319097e25244c14e3382762a3c39c874f24c62a2c3cc842d1c1a1cf21adc09d013601f403d85ab1f221774199833506b611a42474e0d8e721d3c6cd4def81562272641c01701d104ee89a8a7316da188c9488a871bde2a2c4598825152624546198a6b1c1a320c75d923f115604ec2808c1a9c1b2a1c3118e0d1c6537be48f8ebd1bdd4a4689a8a730c461ad453f809f0132384452d87af14ee0f041ec85210d5a29ac52f84d91f8944d603e807b00fe22cc5498c1720be4a441cf83d707b244d2948c8b31526245404e809b09321074712513594c644d452f528f87720daa946d26d04754a2e258807d00f601fc45c889d251316a453d52878cae1bf2942c4b100fa01ec03f88bb117229bc53d833b1be1)) (q (ReplayFast.packedGroup 6 0x1f403d807f1b56417c7198a5f076238b402d80e9015622cc5338a969c5b01ec03e807f116a29ec2d480d1150638b485a4e3384820f540688a831c6609047248225136e03647214e4984820344541809d01320f54722c7bf055d390e04d80991ca538f607283cf06dd36ae7198dab09623a72719c0d11506133412084b11c6608c43df875e9c67034454184cd0b5638b42ee85d5002e016c8cd4e2d8caa22cc45b88c9152e29bc2038e451aed362e1188d8a9c2308c41e4836a9aeb189c672c3db115930be12080d115061e9c258807d00f601fc7378c2f09a649bc54786250ebe398c2758a5f040e089482f8d75136e16b46068a6f126f0d0c44e424181a22a0c53189371c222a1c1208a8f0f3e3392708c0d115061e5c7378a8e9bc30b4c167827e9b9313640688a83013e0264269851b0c4a31e66c68a5e926f36ac49b8a8714c631e453580d1150612c403e807b00fe22d445b8d99113a29ec53784d906860d0452989b69b5701f403d807f0b52379a49bc93718f30344541807d00f601fc45a88b714f629bc2d48e84926f0344541807d00f601fc4598a97126e232420388b5116e29ec53785a918f227da49bc8b3152e212403e893709620344541889d1ade367e3d287809adf07f41364c7980fa113c1a1834124ca26dc27590ae848303447378a828277242480640d198f204ec54b80d10482297c6b789091a1d35be1208a5f0c5e034263cc13b152e03441208a5f18f223f480683d90c5e382263cc0d102762a5c48480d10482297c09d8a9707b2367a3b8c0ef06d11d3e0fa823681a304ec54b874f1206034226ec4dd0ed10346547824114be01f403d807f15261dc43f68e1120be03441ea920914c5034603f807d00f6384482f86b50ee22a4c3f68d6f151e090452f813b152e29fc04f809d0136026404789d91bc2113c247840711921cfc32a86670cd619b449b82070432086c39e8a731262298c25a8959054a08fc63c80d114d636ac1ad86250a3503461d2838106a2028c0684c798482297c63c860f14d637247164e119526090452f813b152e0f2c7218df7889e3be23b8c74f02761dc454b4ddd8c4a17626e9ce450bb9362616387e09adf1d3c547813b152e1e643b8c90d15151d3e547874f0f161e643b8474f82762a5c3a78a931ade3622621c5af1885362609d8a9700fe01f403d905f1526090452f8d9f07aa36245314d9f813a026c02e805b24d612626c4cd9f1bed1d3e547807f00fa01ec6e9905f1b12298c39c874f11a61fac6fb4d898482297c1ea813b152e01fc03e807b1ba6417c6c487390e9e38446ee4e2b84b60e52708c0bb00fe01f403d907520bd383600a80ec9bbb01fc03e807b0d6a29fc39c874f0482297c04d809913fe055c077861914ee179c1b486a114f6377409285b724f1377609d8ea49ba704ec54b87390e9e23626e5c3cf0c4a03944c047718ee22a2a6cfc13b152e1fb46e98a8a9b031fb479d49378d6a29fc03e807b00fe199c32d928914e5090609d8a9704822a2c49b890d02762a5c6e990130ee124de1208a8b02762a5c03e807b00fe24343b889371c92417a49bc937152604ec54b8241151624346b7ce43082e35da61fccf709c2468a604c83917b324345e3c44f11e9299e45b8a6f00fe01f403d905f0176439c1a8840717b1252627d851a926f0904545813b1c562a5a3b8c13b1c7a2a5a120c94904822a1c3b88a930fda1e3439e8eeb02762a5c258807d00f601fc4848937119222d445b840705a629ec537844f178e299c36b8c0894cf026c04e813b152e113c2478241150e2a3c3c684b510b21ce404f809914ee0d6c53387c90a39299e35a8a7f011e01f403d89d900fe0f246bd905f208229aa49bc94902762a5c4848a8f04822a1c3b88a930fda1e3439e84b50d6a29fc093807d00f601fc32a86670cd6196c5398a7b0b52177405d8c3f126e299c06f8dcb023e0eac8534c3f8962016c36b889d1b0202ac074494984822a1c3b88a930fda1e3439e84b50d6a29fc09d8a9700fa01ec03f8949151e367c6b78c3f0caa199c32d8a7314f616a42ee80bb01be372c36b8d809b971ad453f812700f629dc08f8ce714d603e409786f3179d30fe3f6813b187e2a5a6cfc07f00fa01ec82f877115260904543878d0fda1cf409d8a97126e152461fc8b7119229bc2038d76926f1dc45498241150e1e341d88c41018e1fb439e808f13b201644ce89371bba1da424e84be926f1dc454987ed04822a1c79d86b514fe1e341d88c4113b2023c0638bab126e011402c899d1afa253c77582130e7a286c414882719ee30fc0e884bf0266127407a8c3984aa1db25e8c829063125261208a870ee22a4c3f6878d0e7a3bac103807d00f601fc5e8905f1e7625245314bd184822a1c3b88a930f1a3bac1038f2d1c851dc61208a870f1a04ec54b87390e9e1dc454788fd11a623643f58241150e01f403d807f20be3cec39f873d14c6081c4a4cc5d17a20f144a44bd1813a02643e382a8929312d4120809f013201f403f8273052a0064453861709f61472452c0151b951dc609d8a971ae604ec54b87390e9e236403f807d00f6417c3b8882302762a5c39c874f1206367c46b47718ee216ec35a8a7f04822a1c3c6876b0ed241544528f3b0e7e1cf4432821b093a0bc44a4477180fa01ec03f8a730ee2208c5e8905f1bba) (ReplayFast.packedGroup 6 0x3bc21c81af06ca2a4c4818c03092a29bc2039029087631941a8820b0176028c0a791b70c3229cc53b80cd20f62e1c297c6ab0bc90d960688a830f6e2a2c03f807d00f60c6c82f83af0f4a2a1c02e835514d6092c1c0837d035e1e2c50d808f116e249a1aac0d115061edc545807f00fa01ec18d905f075e1e9413a84b1011e016c4ec8455077e297c1aa8a9304821fd462088b70fd61fcc537893f06760d942408cdd07fa0b1c137839d17ea047c4db81771b5e13a42638a4e86cb0344541807f00fa01ec18d905f075e1e94543878b04ea286c4ec8d7711ea101c4119179225a24bc3b484df10ea29dc53984d31ca50d56730890306aa2dac469405d81a22a0c3d282750636027404d807d00ba016c1b2826f0a5e2524535892914cd252629780d115061edc545807f00fa01ec18d905f075e1e94543878b1436027404d808f00ba016c125838106fa10e40d7848f092e240c21b83df124f3274705452f81a22a0c3db8a8b06361e9454386b50f1609d444f8a9721b22094537852f08923a72297c6b5013a026c247898f092d0d960688a8300fe01f403d831b20be0ebc3d28a870f1609d400a801906ca14bc53984d3226a29dc08f89271b9229ac19e80d1150612c45b5876103e60e62493c0d11506134c18d8b6b1c5914be52f80d115061e94297807f00fa01ec18d905f01a22a0c3db8a8b0d6a29fc06585c3096a2dac7218a930bdb199c6b6452f8b761ad403f807d00f60c6c82f889f013e026427d8631023e249c746436580320054543807b06361ad453f809b0132016c2978a7301da38241b2814d0c3203bc0928a771e0e0cf454b8455072a08fc6d189fc8a5f0344541809f013201fc26991350c4a25221b2c31b0136026402d85bb01da38240a686191acd0c6e18d80ef182e298c2f68a770a5e179a18dc365151e0c6c60b8a63075229ac5cf8a6f19ce397a60bc31b073e0344541809d013208c472245ed86ca2a3c18d83a9076629ac6fe8a5e8a5f0d94547831b01a22a0c35a8a7f00fa01ec03f86ad0d462a5c53d8d73152609043f5852f0f7e298c1d48ddf14d514be1b28a8f0636034454184b1233e1d6c531822b07523a8c535436581a20d94541431b81a22a0c18d8365982e1eec8c2431b81a22a0c04d8099151e17b43c587bf0f6e1e945318a8b150e365c1b291350a5e29cc46c8a931bbe29ac125831b14be18641e5848902a90c6e70582410fea1ad453f86671436023c4ec88271052216c37c87030356074c18d43658bda03445418d97096201f402e8fc510462dac3f08c7909a61d8411582c9089e105c77c8d7722820d946e94c7994ee3f1441185ed01a22a0c6cb87a5150e12c45b587e10f7e298c6ef8a6b049637dc1e58c789bef034454184b100fa01746fb82c9040208ac85387610a1e434a7e2c5ed0f1603445418d970f4a2a1c3df8a631bbe3a767058a6a9bbf2e7c1da8a6f1252377a719c333076a11541ca4dc9849637243b74d97951e034454187a50f6e1efc531878b00fa01fc54b88571b2e3a744598a9324e238ca74eca8715162a5c4128a8f0d6a29fc04e809b1d3a29dc35689a3116623a43188a9308720f2c216848e9d3b2a1c5458a97104a382c9428a6a9b2f034454187a50f6e2a5c03f807d10ae01ec2878751134629dc45c903514f517b654780d115061ad42f68a771f8a2a5c4d18fcb09a6131c5398e9d0c62365c4db83cb045642ba7e2c0d1150612c47e2915311b246167408a92a2a7034454184d3202712d435a805b00be404c34f4e9d951e29dc35a8a7f013602644d186310796035c6c5814c8bdb034454184b10bda131c6cb889d01a22a0c2588e9c8bdb12c404f80990bd944d62f0814301a243dc5415129887e0df285dc0bb06d93a7685d8dae8bdb148c28e85ed09d23a7285dc22b20e93a0612087eb01a22a0c25887591d02134c53950af81a22a0c258875f22a60dba740c0d115061ad453f84b10482199c3f58e80a14f00541158ecaa12f0d0444e507596d61d6a820c5a7113940d625885af17063a72809c65524e240d27f9c0bd06a53f2e0688a8309623f165b587589e0b0d7c44e4b6b81a22dac5414a6788aa299c752c33b08be0e52751c4b124ee3a2a74ac33302260ee41cc4e8582260efc6ed4e538bc2050c0688a830962017402d85a70ec217542ee82350c1e392600a80e896d71fac1208b6a93f30ccc76589f9002a4952721c6b510b217840a180d1150601f403f8c371b0e38cc216841d10ae29bc3d390d89c67034454184b100fa017440487e11b0e1d840fa841d059138b641180d1150612c47a34d75947e1f82601c903083a35da120c24114e61ad453f866700fa01ec03f8d75116a232445b8a7b080e29bc60184b1089e0ff41639277113936ae3da8c269b1703bc7834d75848229cc35a8a7f0cce017c02d88c10d3e12c403e807b00fe226c45b8a6f06820d0c4db88b5116629ec54b85bf0a76192c25a84b30dae13ac1ad4c2f81960e8c1a84a67886e123a2e3c4cd0bb909060688a8314ce2a3c5b68d75048230bc6c585dd0bb201f43de84b1013a026444e85c71b5609cc1eb82ac9b570344541809d013208940fe82a89b17034454187bd0b5616b44db83d724d935d65338a8f048235d46c584b100b603a42d68dee9aeb034454187bd1ae9362e0688a830f7a027404c8d8a94cf))) (q (q (ReplayFast.packedGroup 6 0x3f7458788091602066c0cf881111a2208c4278849205240d49168afea06b2c1c351906108ce071481a5061960e23dc0e39061206b2b9c5e78a9f206a27fc7c1506186660e741b8836d051209ba81fc7e70fbe0c24164503587720f4c1e78ae7161628ec55c502980b600440078013138d3fb62168feca0331f7c3f2873720270c1c1644fed80b622f467a8fcb1ad61a4c58983df11aa200c7e7819f02fe30b459a88110fd619547f68b3b1fff0f3462e8f829fdb22f43cc873f0b7e081c25d84bd06e617047f683c9157d3fb645e8a3d14f21c1c05f83cb15493f3e58488bd16713f2e02d86830d0a46ac6b54fc580b6108c6b588d71f73067c1b64fb380b622ec45984491fba40045864f7780b624548004f5f80b6134c85987590ebe3dec2b082e900d9009e1eb891f004d3d1e2bd84a90a793be602d853300da19ec0b2864c9dd32eac49580c302b60292612c7b318493a8e08c839c9d3b0d0c1a089d09d1b005c08f4e8190aa23ea63cc1bf18f139fe3298e6f87f21f9a732c30f060e1f8272fc16b0805394e27685fc94d71f145354e518a9e156c3ef4e4587562b3a721c82910c938fe0f487229c5b21144794e1f8f8a2252704c45908ae417a6fec32d093137ee08b80809bef071405c4ddf8fb6194a6e9c10901011c4602d871103ce38644484dc984ba0aaa6d7c6130bf9365e2c0807c9af70b9c1fe4d778f5e1e026b9c05b0f82168c31488af0e360f641eb8049235e14842508d509ae31a8c37c4d6796122c1455c8d81160d34ce5828219157134a6329864b032a05d266ac0670d3d325658487ed160931e6057817498af016c47b8a7311e5305e02d800f22e5300e3b487910f1a2b1a4f9c9f3162a19845994b9f821a03b40ab4b8796d6194c325819516db156434f4b6b8ae6153c2d24a979aca194c32581950aba1a7a549c1110c012a3e12f8394951711948de4a878dbe3292541c05b0022004c0078a1494ff13ec53bc51f0a42155c26b4a73838a2fea537c047055d29ae02382ac94cf0c3403dc05b00f5298e02d86e11fa60044007920f007a00ec1ce4021869a0082508c73514211fee19f8f768d33016c0c8806c8d2b1a540348698804300843fd4a5fa00a3fb2383c0230e0d28060118a0094771e5c7054a1b806e2e1a508c52924c127f60498e6493b3129c7af49b7940e40fa4d1c79b226d263e3c88a3a929316147d94929912e3f3a493c79121a91de604b8a108d6b1ccc7dc44b18e6e4942244c84918ad06b61de81ac86cb0cec8cc435b8e5640621aac30521290c6e100917c848307d47ff4143815e4602068c51f0aea148a04fc05b0022003c00989cc813b34cc04c408d815e023204dc4551206371a04cc05b001e004c0088f4a80ff036405c407d80b6335203dc01120c1017e5b48f07165d01761e3912280b701fc03e807b0636417c0688a8300b62a3c3dd805d00be297c1d18a6b24e630f202fc05d073e0344541805b22462a3a02ec07f00fa01ec18d905f01a22a0c02d8a8f1cde29cc3dd84b100be0f6452f805d152609043f5875b040e383a02ec05b151e017c1e08a6b07b2297c02e80d115061eec5b68915011e29bc04c846b028623dc45386a10c2e2f3c53b409980b62a3c48a8b6d11ad023e20e88d680bf0344541805b151e1eec02f91ed1525017e0688a830f763a0202ec0d11506016c54787bb00ba2a5c02f8e3f1879017e0688a8300b62a3c7378a7307ae01fc03e807b0636417c35a8a7f011e324c48a9123152617b452f405d80b62a3c1eb8e51192a023a02dc0d11506017453187bf00b629cc5b5835480b70344541805d14c61efc03f807d00f60c6c82f809d0132016c5498e1f1516017c1cf83a51ae60ab45358a97047e098c73f8ee9150d017e0688a8300ba298c3df805b152612c402f86550136081c83a409b80fe01f403d831b20be034454190eb069d017e0688a830f7e016c5498e1f1516027404c805f14d637ec1de8e7f150e24a41568a97047e3ba202fc0d115061efc03f807d00f60c6c82f84b1013a026402f8207055e1d7c1ea84b51d52297a02fc07f00fa01ec18d905f013a026c1b28353069e297c05d840707aa27fc3bc848e80b71ad453f80d115061efc03f807d00f60c6c82f809d0136026412086670fd6016c02f8a6b013e297c1ea82af055a081c11f8353017612244ff409f80fe01f403d831b20be034454180cb1c1e171410384b50ec5023e0688a830f7e027404c807d055a49b4139405f80fe01f403d831b20be22dc53780d115061efc04e8099077a34a46bd405b8d6a29fc333807f00fa01ec18d905f00be016c2dd88c10d3e034454187bf013e027404c839f074a0ec41568a6b14be098c704861906b635c42df405d80ba023c8c2436580fe01f403d831b1c1e417a1aac0d1150612c4677408f80ba387c545808f14de09d40a18b6b01a22a0c258875922a630da0a1c31b2501023e601841d00ba023c0688a8309622dac6c3875912d6404a047c85900ba09d418d80d1150612c403e807f10ae2dac87f405d80fe01f418d827501a22a0c35a87b70f4a017454b885721b229bc4598a93083a023c0a18d86811f0344541831b0962268c2878b6b1e8d017602e80d1150601fc03e807b0636417c1d787a5150e1ad453f8275113e286c04e809b0132023c4ec835514d60f74125838106fa) (ReplayFast.packedGroup 6 0xa444c833d26561e22014c26b073a00a42fd86b49d470cfc007826b1d4545ce42492328ee745cc3b98d38a2e7005498a917308ca119c97f5173a62a0cfc47d877d1d451dce3b988fb1d024c9c76f932b0c0e3f4c44d803d07391dce232846711da4bec97f8773010a1cc499783930f111dce8b98772a67b0cf4040533b986e235c2188c98a673044c99bc3bf0735002e423800a9ca7182c729533584be0e72999c5db1ef603a2630c7b318c14cc619182a4a65f004c2798fd2a4e7214c939532d88ce043c1cd532b89ee00fa993c11b25c500a6014839d1d464b8c9759327007500a62338028a6374c5c98d532994ce1e125bbc72716ed4c9e27b8788a64b0ef4965532388920ffa990ca731d054c7e1808890a63b065c0f5531b839216141879319801e004c4e953178b0a07241878010a62b04642d98606a61b4c341cc531388a601f419983b508a2305c1cc5311a5d61e22987c0bf0e0d4c369848788a61716cc2d889d2a61321344258c16a60f21044218c16a60b25c449f53038dc2046c23380871dbe1df47e986070b660202980c53b207d3b8619983b71dc14bfe27b84f925fb003c01f52fb84d21ccc008885316e14be6009800f002228aa97bc333076e4b2a3b9d27101321dcc44b8606a5eb1b4497652f38e56485a978c6df25d94bbe0cf80eaa5db213c47d4a8f86660edc54752eb8e661cc401d52e985c20cc2973c6210d0e1762972c22b06dd4b8e4298855182d4b8611992490ec13f4e7e985b10c0d4b7e22f88fa9df31b2477c52dd86720cdc4e952db85fe0cc296cc561122a4b6424a849103360f6403682df08020ff479281b7068619e40bb52d98ac20b94036914905fa200c19852d787ae12442498329033601b2101c7e50fbe080c16452d5877e32b2969c45911e94b4676188f5108a305a966c8d125994b3e070836ca59b0db40708ce8a597098c1cc52c9885610a403652c5a58a1932963c5a91ac64b16325816b0a6601b2961c5b50b6e273275ec91f1d794b062128d009987240466152bf876e0ccc92452bda2d2096c01e4e758c461f0473a52bb91aa234c34891aaa57308943af52b78aa21f9a95ac22306d5206646b88d3103246aa958c915200546fe48692b1108e21140088459237d4ace1618010a56323cc47a81c90da2115c00852af9206400a956c6e511f537362d385a91646373445e8afea55711c480152a991762bfa952c89b044e10cc1b84fbd90aa23d22e4c5c9086610d47de45c991360dc495285c91932236a953c403038205da952c89b01ce0dc2951c41b083201b2950c7a501394a7e46d929d884e4a6e212806ca52f235c469842719313ef644b806d19323ef26e6c5a70b522c8c6e688b9166137362d3929711364a6c6e68b2ea537169c2d49299916a2c8a94bc5a70b5a16ac1638a2aa52b0b1c102529388920e52948cb9911b54a361fc9012a51720ec41e800ea513225c5c8528581b23772940d28115861e5c5a652818f1e1e74562525b96a61e74565405b80b6496a91ec05b2479492602d9248a49f016c927523780b648da925c05b2495228e02d88a28013016c00451ab80b646aa8aac05b22a945ce02d91729933016c64c51b380b646ca6b5c05b1ad5400e02d9002946f016c51b519580b6465268ac05b1a293b6e02d8edaa147016c8514edd80b63b72800c05b2001350e02d8d42a10b016c8424ff780b63fda6aac05b1aa93f3602d8fcc9f6f016c7db401180b60042007c05b001d004e02d80129fa7016c7e94d1380b6344a76bc05b1dad33e602d8cf89dab016c76a4efd80b63bf270cc05b1c3133a602d8ce8991b016c6464d4780b6351a6a9c05b1aa5314e02d8c529a93016c6a44bbd80b62ef2600c05b1801012602d804897f7016c5fd406d80b601b25d8c05b17612e6602d8b989777016c5dd4e5b88060ff40e08e5aa4f30d3c1a987410312152c49f52778f1e086c39f82d7069d49ce2778782a4e3016c03d800f0026004401f8782a4df1e3c39e4c1d87863072936c05b0d0219f4036526b913616ac2d6926386de088c01d526185ce08ea92bc3c3205549461748370a18b016c00990c49d43016c36d86dd1d4149362af85610bb9485e02d8231233e1d7c2af9248a3ff016c3668cc311e6118c5fd85fd0c0a47262d9811ca35f016c92651a385d60ba41b94f8381c20f2c7c149678b821bf485f818302520754067895512cd466602d87af0a3a14643178048a30b016c5cc87e0a30317f430386190239431e02d8013218d29ce02d83990f0a29cc3c0517d8afe454e2d786531886192c8a0c19518f144de23083fd061223ea72cc1c91cb144d644c87851f120c3413650ff802e005426b806b04751a1e02d86870d1601b2875c67d0ca1435685785b70b6a434e50a88b313a542be83a90a796d2425645a8b3ea0eb22cc45c8b3c9f9f2d844598b629f8b016c67a8c11101223445cc8811032a067c7e783351f8a100c1b882c7206b0f2411b4fed967622e45b34fcf80b63fb467a8fcb1822200c7e78809160a2e640cf88d10fd640d419b8371040e088c55c879b0e7d40d67f68cf51f963f74587903520c321448f5503580b63fb467a8c1117323f2c7ee8b0f10062024582819f102223443f5903511ea23cc0e490290afa25247d8872f17420dc45b78a0ca06b016c7f68cf518222e643478b031f96)) (q (ReplayFast.packedGroup 6 0x39344e5540b9aca354400b85b51ea94ece1f6855d0a024ecc0e486390daa4ffc0098c171836135a9e1d2c906d94c7e187931ea56f098c3c4520d811611a2884c33d067e02127aacf550ca522ae391847511553d560ca81c102e90fb67aa83ed0e924834884511f90ae447c3f0520d9b0e109421383eb256e01b2884c3ed0e9239947aa9109241a4f0c0e493fd098e434a9e1d20d1eaa44244d48bb921a5447e1fa89f69cdf46bc1b843ed9eaa39bc2d493c311b6109421383ed223e01b29e1d20d1cde4f447aa93c328164ff488484c521a5502e2258f54a72f4e5c5b153c39cde4f447aa910913522ee46b183ed11b648344e98083010a4dfe4598a82a41b113c7aa4e6f9eaa44246b293c31c0e39bca05941511e24c6c2c28013241a4dfc3f383eb11b5505e3e087af10ad50563ef87e5112e0fe4328540b861e2e0c0414e6f8c96193c44b8e6e9eab3d542698f550e923994884940b03922524268941527822a0aa0ac1c9282722dc81453e78b5e4f9a93fc00f0026289c363927ea8173d543a48e65221212d44d4850f0a1a1344a078ee72782502a773c5b71dce003aa07c1c1010216dc326540b944e285404285bf0cce463c38e847d0e354f3e4d48a27010a12d432681750a1e14340c7871d24ff450c8c74f55a4fe4f3c8848f5527a216a4a07800f2816470aa07d1091eaa503c26294119f2a2852a07d3cf22123d549e885a9172e2a0c8848f5527a24f3c2d48b970026003c4e584b5281a23c4477850d0a1e133c2ec8013001e1e2c3a0873d0fda006c3e289c90432417c073916500d950362d4864d28174ebc9ebc50f0bb14f3e8848f5527a216a425a808b061e0c1c1808e6527fe2e0c39785330106143c28985010a1a17649d780df014e03746b18c1b00da115c37593cf0f8e08e4176892127ad4f3e9e093cea80b0d4457253cf86020c2c187878b278a4f3c3e482a5040e5012a04cb67280f22cc5b25405a76e4e82a01c74128032c1445d8b549eab35949e193ff1eaa4f6432589490b0a3ac403590189eab35947aa80130ca2135c44b806b207d4ffe1878fd520314ff6007857d1c0f16dc70353fba59238c619c8e30a7f32c2c45d8b66a15b11dc85653f7a77e0ed42a893ef275e193a9fad0991619277e96483708e871d0c4ef53f395fe2f3c54f53f1942a289c8a18a1ea7df0ccc1b753ed9a662b429f5cafb074a2b929f4c3b517c130ce48f8c32a7cf1b54009800f1f514f9645b8b08a7c70f3c1b653e184720bb29efc00f00354f761998d34a7b71b6c32593d98b6a16dc0424f558026003c7aa84d6a7af11bc39253d5840e0a929e7c477279d4ebe05493aea623180c0579310a7a716d42db8082a79f11d43925391844e0bb2884d39122124f449e78010a7a307240e08d62a79f1cdc732538383ce01b2884d39122124e0c3968755278e4f3c16387e10f4a1edc42b53cf86820c2c9e6c2c104094f1e230846300214e0e9c19108a6ff225c46d83ed0ca1442600c801526fe225c3a484d71aca01a4884864aa6ff4e44286850f096a4f1c2688e6500224dfc9e693c127714f36732845900214f2e5858afd10ea2a7a9e4cacd16ce2b941d78acd16ba2f5457d53c7a72235949e18011061e1f7a9e2c92311214f0e0e481c10c9d4e469c885a90e6e14e43ef93170c954eee9dd90d916194eee86c8f92a75f06440ba4fe18afa3f829c8c53927214eb60a98155032e03b29c8d391275a4ebc3968fe127754f0662988daa77f4b249dec3b506d54eee0448015096a193c0ba8193031e143c286871d11b64ee69d393b79f2a4ed645d8b0ca76716bc9d8c50f0a0217f29d7c6db0a0214344278586a70f4e1c58b53ada72202246b280150032135c034817500d6193c2c29018a7571b6c327447388ee11cc44853a9879646c29d3d39316d14e968a18b4aa74722cc5ad53a18e822d529cfc3d125694e765a98b5b15963704571539b96d22cbc3568b48a7134e24593539996861ab45945397959a2d545ae8d8115c94e565b18b2b0d5a2d129c9cb4b22862c829c8c53909614e3e59686ad168d4e3619482eca7171ccc44e53898d5a2d029c3c66716814e161b58371079e03aa9c1cd6509614e06213806ca6ff1b240dd871c982b3054412872f13994df65c4837ca6f701b42998fb6a6f346bc72f5377838a06fc2025375837e02bc092537380d201ac21b5371924638fa9b7c78f0ed526a62da89a8a6db10ec21e8b84a6d708c41e48372a6d30cdc1a08ae5081a2c3a9b3c1d10dfa06c4099531980224c629b2c5570aba1c929b1c32326c3114424b535f865e1eb41565231977a10bc3428679146611240b88491092a0efc0f550918866206c46a4c23866a48c22b7c24b0ed615bc848838106fa322c27181af18454d7696e83709c07380c2ee535b898614742a784b2a6b301b496492ce9b93088c6e453578aba4b2269bc5a31a6d3a8e30e8ea2a6ab227419b8339007d4d4e44c836ea6a31c9c3bf87890f4e09b29a7c7b326954d362d981170c0d4d2e397884919ad4d261168372a68f044460b534592fa0c629a1c18313f94d0607290cea67f1c9c3d38780a65f0c2c13653279aca147298ac6e10dbe01ea950c72725414bee19f833d1f5545ce23386d311f53a8e39387a51ebd1dce3b986e10dbe45cc47788eb0052298c44c809880531b8436f8ea304d6) (q (ReplayFast.packedGroup 6 0x3de6a3e8f508e8b1f24397878b0e8a4e2c7bc9410a8fb1cbc7858dc70dba23ac24487e1060a02623a2d3f521b2325458293ed0e8951a63978f0b0bfa30c436c8c1726121f843c482b906a950663978f0b1aa2135c6b2806b0fce43d4959903ea807193c38e81b702e94fee42a82610f114fa6116836aa7170cdc9c5539185ba0dc29c1c8970b52311c6b28f968247352425a8123112e16a46a884d71aca01ac3ef87e71f2e40fc41c883b25664ee4364947c82470e2c25a878b29224e0c2ae8d510ba649b41f487c5065a1eaca4e92c902464e4443b84951a7a06dca0c9448a7235274833808127f6081ca0141238aba4b243d58d5124da0cb43e283e90716048c43b849509220f2c78c41238aba4b246a8926d0ba612d43c59067272214e431c864129161f841768899040e4ec49f493a9024602e4a34548ba5920ae416d800f2632027c8148373277e27241cf90e114454e467ea87e51f6209044ef5383a92212d49c190f50a6635943e2850f0f56522c43c87db294652749c885d8a94707848f9539181ce037c964806d27220202a45d38321ea1eac28785330f8a3594a4884b5292e358c2ec86c9293a039c06f948aa93b43645828ab927da43245835383a9224e0c41e883b276e4c629c1c50d0a02143ca48949d099e50342ec94830a72527ca5086eb124647cc8b29382a943180c0538fa8a93f1cdc95987e0a93b135c6b2806900d6192c32887df0fca3e8c05787370592180c0458327278a1baaa4dc3390171526639b82bd0fcd525e0b2816f2917522c036549580da0b2406e8082a927180c44e81190e6e00eaa41c64b29061942a48c8390716523e48688f4a91b1934a0686990152522e83380809d532d1c58e86671d5152269d78370a90f0e5c1ca803b04ca305aa42c43f15d1520e0e193aea903137c2f2547f961a10fc57c547d8a1e143438d547b84322b8aa3cc67f1aa1340e007817487d319d46a8438b87164ecc1f443ed879a0db21f4c3e907da1d243aa911c87db0fb42ae83e90f820e2c25a84d70b5219fc93687c70f5e0afc227911f11321cdc6818641080646bca3bd39d28eb22cc9cb4d038fca0c3ca0b85851a060212a33c33528cd0fa61c593b307d151ce183830105d94ece25384a30b6a1f9c7328b8307f2194c0e493b2a8e32bc41d28ada9cff0afc3f344758b7e2c821f4c3ed1cfe19d423a867f07d21f14492926d0ba6143c1c585130f6611342248419065251c415f911f05da226414f840309324dd40a98f18a8e349b420c85a9057e447c39b889922d63ea2a37cb5516c639345b443e99cfe134c23a838b07da39fc226844b07d219fc3e48f0b28db4dfc98c546b913a0d0c1a08fa8a7c31d2444e43e987da39fc1c593e10eaa1d2493685a907d14f861f68e7f24da174c1c5855d096a1e2c225844d08320cb49f083351cde081c16d8227080605cca34c74113954f8615f8c9127c1519e1a08238a833226439b941887d30afc44e87e110f20fa2a32c6db109e2ed2a2fc6d7128d39be19a8e6e9cff0fb41c58d510e921e943db84751cfd513e036911f9cca0afc3f087e70a72215a73fcd511cfe16dc31e8e6509621f7c04288569cff3994a30911f0a7239fa88fce65223d3d565de8425214511d6227838a87d30fd41f482ec87170fb41c587491cca11d400c8f5512920724009447588ea0e2c3a48e650eaa0fb42ae84b528be16a431e87df0fce1e943df87b710ae4f6490682bd00da19eca27545f87da519433a945ea8cb0fb423a94638caa12d42df943ca8c318e43ef858510ad517e23a838b0e9239941f684d30eaa1d242ae8655096a1efca278469289250baa27c655277e50ba23ac38b0e920fb4a278474a8b32424668544f8c7223c43ef447587161d543a483ed0aba195425a8f55289e19ec33a806d0a1e143423a85b70c7a1f9c15e945088eb01b423a845508b25162a2ec8b716155166732945888eb38fc964847528b70dac1b9833901d5513e1f68f550716134ca27545999222274a2bc3451d56515664f800e9eab16d47aa544f87161d2473283ed0caa12d4a2785b70c7a1f7c427845928a70044a28c5bf144d513e732855d08b2508434f81950ca614e4a0e544d939a28744e48a2328970ea45ea5449913a3e6c19c80809eab005c29d8f54a88f24546a35445a1b22c3aa21c67b00d9510619b83391f5150fe041927ea87b2bf4a1dc8bb164150e61b8836b077203aa754cb1d155e3aa45705437833e06841b8520d81124832a1ac3b727dd50ce57f80f9153d50c6964936aa85f4364a16c5bf15f911d623a84770e454efe19993bea84b081404154219206351a71fc90f1c7d502e1dc93ee87170fb4a0581c90c724ffc1c58b8327671614009438b87da502c31c93ff039250849368c910cfe174c33a863b0c6e4ecc2ae84b50f16144c2869425285a1bac2348f990b0a44243f280b904820b641c5839327f60a949dd542d8cfe072436d800f1506272c726801aa84b0724648878b0f8a50b4375846922124fa4a12542d91de23c48b254218aba354475880191292004aa05c3ed2816508433f942b9f2a4fd2a14cf931619509e3a08b5299230af400887371921509686c8b0527da1d02a11c33327d150861f6940b0cfe1434280845908ae507ea0f884f2839507e5da941da8262a0aa0dcf9b0101506605c8080a82b) (ReplayFast.packedGroup 6 0x4fbc44e81f917c14dce1c58123029e52f426b806900d6143c3e087c71212334447b88f526e61b747638491092a0f640f554e9846e07d43f354bd8f76048a669ccd316312c965928b2ea8772d843338b4499a752f45ad43d386e20dac1e980ea93bf226c32890f51d55053e4838cd28247048c3aa814f29d61efca1d89dea85f22ec58549df8cf219fc32a84b5285e19fc2ae8655096a277aa1dc123284253aaa16c89b2881277ea1689df01761714a1d49dfa9d2277aa75c14f0246134c25a8655285a22dca7254e9866e0ce4a2854e7821e305aa72c5bf163d538e45b8ab9160e28ec57354e18b5e1b0c32552fba5f622720a7c123029e236c2688c5293f30ccc81589f8a9bf188493454dd80f6305c1cd54db815e00ea634c5af18d153665868b030cce2bf2a6ac1c729a9535e9c78b66a9ab06fc32754d381c61762a68c0e325cd41be29c906ea99f0ae418f82eca1c30ea487053b9a5664ee2a66c03b007a0602a65cb030d5a2bfaa64c333076e0daaa51c6f110d5527618c886aa87f507c36494a30c99053e0a7942aa84b1b0c4a3541f8a721b1432553b98fc2299ca1288569d53299c1cd4745a27e1dac614825300f1053e0919421029d09c643582d110c5053e1c587450dba3d440a7889b0b5216dc47b88fb0102243c04381230eaa1d2425a87bf09a2507c1028271277e3b249dc8ea916c9507e3ed82bd0c9e4f3e0b2806ca7734efc76494ab29924ee45818b15154e103443a53b9a28649fe45b8afca37722dc57f414f8e8a1b74326816f02ca048c0df81b70e92512426984b501da143c289850d029e1c74a5591bb29921034581914315f946ee45b93ca8e8b048c26987449e67064c79942918522123a3a2c38b23760e2c25a87450b6e3c7493f8851293e4f4a93fc011231e2a0c8a18a269e530674794474582461d245cb84d10a26143c3a284b5113a49fc9e793b90d4223aca4f87df186e191c055800f067202c4a0f806d293a50fca55549d83c6053aa1fd49d0346078ca1f54c995a6450c56c549d8332053ca1fc8b727e5500e8028a7ca7731d2444e8b970716193447d80b510a24ee29e7c33d067e285445b89c6a4ff2e5c1c584b511ea4f3c428801124fe2a0a592cb250cce2c429e7cb97071623e4428800f277300449e78a82986f1b6ca1f8a148e8b1b5c9d8412382461d14a3c93b9112e16a42db88d311b6135c2868d65080e01a42878513293a022404394030fbe30dc42b842d0902121c3d980ed02ae43649e5d3cb15a130de3a29479186d531e3a0873d0fe24c16982821c8317170c0c585bea93b4ee42d484d700d601a46b285b7112e1d14a3c87df0fce527481f54c581321ad47a553b98e8a51e49dc90f5298714cc9e054c181fe286a9dcd3b911461d12a5fcb3128332bec5e78ab2a7e74fcc57353b98e8a51e409193b90a1e1404a0c94ad899e4f02a34c0a700755066a3c8d650c9630dc72653b98e8a51e41c58f0b28325034287850128d23de43754745824612d43a288970b5216dc6a884d70a1a3594034806b0a1e144c3ef87e7297640fca4e93b928071b24a0153b9811209042db85a911361e2c9dc87c910ae1b7432781b7037e52b407680eb07920552a56c14f295252b2a5ec667168552a61e4836ea77316a442493b8a93b05d495985850c9d1d160918745293a52a2a5dc7df06121f9aa5cc3a507622a72a59c8bb160952761f486c70c961934287850d1aca1c740db940c8e8b048c3a294a8a92322ec584519d91762c1a74bc8b3263139366a884d71aca01a4035865121ea31e47d180150c063e7c3758d038fca022c16447458e8a1ecc09185011d2e1b7428694650a2612d43c58d032922393444c919d24da507ca58519d8f1612d409187450f66143c74b85010a1a51942898d032922133c36e85d929664672726c1230e8a1e2c2898e970a021434a328d030dba12d4a4e926d0c7252dc7268a82a96f21447ea549d8f16048c3a287b30a1e140428694651d2e1b742898d03099e527425a85d9233b02eca5b806d071612d43c594b110a20c7415c941f06220a3412f82ed080e52eca5e919d15f252e457154bd95e252e456d519d8fda4672a5dcaf515be52e61d28350a963003ca5854b781ba52c442894b5a93e020aa4ec4b52966174ca4e926ca967176406f80e700da52c44289067010552c6541809f0022272ca57c01b270f1fb49374d038dba12d46a884d71aca01a4035865129063e8c7558d0310a21f941aa82fd270e43fc15283d5295b3934a55cb1f15c63614558538787920db41b78407040e1d04a13938729153a5e0918e97295312d43c58e4d27e9529e1108204a94b0f540a954a3810e215ca4b548d8c9614e42ec940d291a504604388569d2f1d143d98a970a1a1404289838b096a1e2c74b8681282249b2a4ec22d13bd522e46488b7192939369f288b71c9a2c12a0fc85105721f82a08d46511f62144a0887370fae194c681816f0101504647b832911f62144a32889d2822515ca0f8081267a02c405a82730396122c1528207291552465a88b651c9a2d7aa45d4270e8251f645b8b04a8af0ca4100822103fa0bb424082a4a67b0cfc99e541f982e299c008818128ad5046a24941e9d2f193432587450a1e2a5c26785130bb25034a4687d7037e06dca248e9721cd1d16091838b096a1f2428094190e8a))))) (q (q (q (ReplayFast.packedGroup 6 0x434c39b8fa3277122867138c371b82048c1c594fd1966109c21288d300da23f445089130aa2381ca1f4cb38716048ca7e8cb31c4e30dc25a878b1ef253cc00d8a150f7650527bcc38b024653f49bd838b024653f461b8dc10afa3acc3d7909d1139389e61b8dc102460e2c7b088db1c4e2ee49628083010a0afc5fb8c0f282d389e659838b02463d8461b89f91c4e3de4a7989cd0036274450a87bb13961f1c839cd811391389e1c581231ec253dc9bd4d4f9a9e1f9a659c7c1186f389c6e08123071612d4a338c3729fa32cca5090731d66381c32890f5143a020c04283f30fca215c47588d3296141ce25a90730aa24a74a7e94f529e65232a50ce27186e32cc1c5812328ce53f425a94a11d66236c703948ca943389c61b8cb30716048ca3394fd1b8212d483794a11c0e4ed43ef88eb11ba5232a50ce27186e32cc1c5812328ce53f425a864711b60ffc1a1948c99671f14659838b0246519ca7e8c371b8227e4a5054fd8962191c72a54a1880e528444c8eb31c0e28744e8803d007627244e5839d043231945114eb39132191c75954a1a0e6154494e94fd107252843f054fda0e6191ca7c840529430afc20d806c9967048c1c58cb31ec30d047b04cb3986e140428794671b82048c1c588db19664dec2a886471aca0ffc20085d906860afca508f9900da079c8f954f5a0e6191c72a906f213a101415f82c500da067486994f527f942761a183ef01064272a7dd3b529ef191ca7c83fe986f1edc61b537b9c0e434a61bd37b1b0e37043a4906f0eaa519c7138123071612d42698c36a6f71d24a338dc102460e2c9bd94f720e615443238e55253a27dca7cc34321a541ce8398650a9ef37043a4906f024620e436e94f30fc2527c041831b13ed4dee3aa874928ce389c6e08123071612d426984d1253a41bc61bcc37276a191c9bd8e5586823952a7ac1c7017130de36e94f3186e0d04a7a54f38dba0d0c0b98db327f9519e7138dc102460e2c25a8bb90c96193496293f10a7205c415f94f328ce1f1420c83fd0682287404194b0a8cf53cc0918dc1258a0afc713838b0f9210641fe8bf728ce21e417654f59f9a3eec00854f38246370496282bf0eaa53d4a79938ca9eb048c6e092c5057e1d243f088231772389c1c594f507fa0d0419d8a1d139a272451d8a22a9eb048c6e094f388324b12a76c64b0c9a15440b5806ca8f700ec01e839f074a0e6c5114e2782460e2c785800d1c4e0d04163801128f305c42024e278f4a1cbc6e0812313f21e2c3d984b5126e27444e48e2713954fc66e08123258a4e0e21288daa6f724dc86952c3868227da94fc5810b0a1e227d1c733279a099c0084f69857608126e0c12313f212d42d485b71f461ebc7b48d650f8e12c44e889cb258637044e44fa39ed24dec9c1812326f6236c469929f0b523da46b285b7112e1f7c3f393f711d63e8a9bdc5a91ed2359409193f126f612c486a543ba8f62b2a9bdc5a909ae01ac034889726f54fc694f85a91ed214046b2850d0b6e225c09193f70b5235942db8897096a12c4a5d946528f2287294fc1231c9e3da42d489f90f661eac6b285b7024612d43c584b113a2272c50a801b29da27227b4c50f1ed147d6a1d8b1a9f470fcc3274f698b52048c268929f0b6e048c1c584b51ed23e8c8fa9151144d3da62db84b51ed24fc28fac5130b6e27e425a8fa3144e274401d85c3019647d44e74fa382460e2c7b4c4b11136192472a49f982460e2c19a89f91f4615742e9926d235e3da47374fa38a1e3e8aa74c335082e4ea2a1fcfa91f313e8e1c5812313f216a42ec80e7066a133c8d78d019a0201b24fcc12307163e8c4fc8d509f47143c7d1414b86e2052c1b54f798a020e2c7bc4fa3824633f41c58fa31c0e12d4a1f84b127e1523650e8083010a51e604094b0a87f048c1c58fa319fa1434703943f0962434aa1fc6c7121e1c6a9e6d3cd00214dee41c937aa7ef12c404293b58fbe52ec42b518d8c9e41ce1f987e693f31d5419a84d1235e27e27d1c3350aa235948d7875513f30ff47178e6f057e1a62091c123297a27e4a3c891511a527e609187af13f1343ea6a811e93f3048c3e089f89a07192c32890f51f3e3e8c37580151a0532d62d494830bb127e66878edd02461f1c9dd89f9099e048c3e394bd1dba0f349648cb520e6174c9368373044e434a839c9f9099e143c2d485d901ce01b406f85011a1e3b74a4690731f365282839cf991f3e419a687c1230f5e343a726c26b0729343e09187c1024652f476e84b50f161f1c687812313f2187c8ab80df0b5252f41f484cf1dba50fca0f8f9b010651b24fcc9f9024652f43d787c70f823b7425a878b1a1f51bc9da88bb1acd27e609194bd0f5e1f1c3e085130a1e135c2808d651aa23b741c5907313f2225c726864a93f301ac0348d6513f20f344ef8d0f29d20daa687c3cd1c6e52ec3f385af0b6e09046878eca93f30f346b28ca306664634a6a928327ee27e4a77cf9f0fbd41ce091850f20e54dce412876e9c6f52ec8378e369a1f0f34687848719e653540aa4edd82463b743d793729dbb048c47e8edd11a623546a88bbd05ce1d2488e537382464dcca5e87c10a1e14043e3945f1c2a04ec1e683c129e22d6c5658b2f15c62be4a778ab0a9e322dc6b3cd6715a153be125852aa9db1fb482854eb8fae22729f7c3330776) (ReplayFast.packedGroup 6 0x544617388090e5208ac8d58533207d543e1198bbd11b5541e1cf95071f8554369e488090c8535d69e494631026190c6ba87290ec208cc1158bbd207e361c29991aa9aeb4f24a3188130e521d846ba88d321460b9c5de5505916e2c3a9e4d3c92a0a2c3c45b8b688bff16bc36186110bfd542e329819523652dce3128b72aa13042c01d550781c20dca5b9c5a916e554169e493b6aa07181c2838600aa032b4c1d28ae8a9ff1ca474554438b52039ca2154fd875e0ecc54d54df8b5219d4a6f54fb95720ea457354638ea21d229e4c6430ea6202c8d9816b28c64f24a7ad2a32645518e0b58335235e50dc20187d529e94f2632191b3101a202ca3187bf281205ac9e493fda54653d43ea853b29d6100c8b58439068251329e4c1a11ef22494a7d93c908724ff48a482fd066153ee4598b5b15962be45b094f9904a28eaa7ac6511136100c16390d4a9e74b14327889b0faa100a687c39d072a0efc687546588320b7c1fe54639002190a991c33b26454ff6248849503c60f7290ad26d1ac5447e9fe8bb8a13b1b6c7164f5587ee14d43294891908a2242321c1230c861ca43b092151eaa35d4a5e909d177a361c213806d0a66381c9fb509d8e520b9c88f909d1b0d35d639487b910ee35d27aacf5511a545ae1a1916aa42b33f41198bbc8c87048c3db872928ca518ca5e89d30b6e48547f086431cca072498c54bd8b6a514aa32c729068212c416394510a6614e43f0822900da215c0b58e651ca9518e39487b728c63f843218e6503924dfa321cfe1276a14ec32386430c7214cc72a94f529f5518e39487b702461e2c7e788b316b620943b5823f28c616d42db90d527ee0b1c29c864928c9518e3949453242a4fdc50a85330a720d0416394630409519672a87e11cca215aa31c2290fc24b1403688571cca452290ac34302e64e745dc8653223e3994299853900da485400754538a7612cc3ef85832769514625882c7040a14e43f0830d10ad510e93685dca74f13a4259539d82e62ee48d083ff0ca649b47bc81a10aa61a7a9accf79266d2e3e5c78084a66f1c8428a871ea48f0f2c9ac5215838a4852862c00f218949162da85b7010148560cf80b8a0e70cec9234f7d907a48527bcc677288535ee6bd82349dbb14e441d87de9d63112499b4e9b8cea175271cc3b31561377e8d0926c8417082c12281f099ab14d400949f980d633521c5c72b0e5a00ea091c749274e0e2c7a88122914316d400981710ca5048e45081230cfe518c45081230cfe2ef42ae89f91c71048e45086551bbe048c26284b529ca22cc23a4ddf91420e2c74d926d1d62128c32091a11132377a758ce9b0e922284936872f1cfd3a6e4fc88a10aba3b726efc2bf29f127e63d2874993f21d24450855d09ae3a6c5de8ddf174a0b745e44ddf93f21d246b288a10aba135c2da93a71d36194c34280171d62377c0ba8089276a27e43a48d651142157426b8e9b177a3ac45d282dd29e5377e4fc87491aca22842ae8e9b1bbe2ef274dc9f90e9222842ae84d70b6a005c287850d1aca4e9c54b86530cf63df47bc8175036e3a6a7bec8a10aba27e43a484d70b6a4e9c54b867b1aca194c00b850f0a1a3ac47bc8175011206dc3918f9727693de6450855d13f21d2476ec4d70b6a4e9c54b867b00da38e66b28ddf9d6239fa3a4c749098e52f23a4ce39284238e43a489f9274e22842ae838b096a140428684c728ca3b7434f816b034245241ff88fb1136377a76ed2450caa19ec0368e7f0c8251448d083431db938e64fc93a71142157432a838b096a38e4036816b034245241ff889b06820d0c329853b0a720b1476ec08128a538e63db874911420e2c263909c9a9f2aec1258ae893f327e46a784c51db9353ea7e93a711421574a7f850113f20e2c71c867f24da174c2d484b51ef2143426287c720e619040b88173248a51946a79499218e2a0c04f905f1efa36044e55073a8a2468474e8343273a272c00d9073139953fe3dd94fc9ef339bc19a82db1ef153f6450855d071612d4a8094fd098a048c33f926d29fe226439b91a102e65232a80c8a10aba0e2c3a484cd024653fe93682bf1cfe1904a7554fd871627e49d38e3893f322841c589f9098a53f409154a784b2529aa7ec67f24da427444c8737234205cc869509d9cfe0afc320853928a2468484e8400a9ef00fc01d860493f31314a7b88a124da15741c5812313f21f1495182bf1ec208e4a7e54f791420e2c3a484cd024653dca7cc67f24da1f9c320945129f24682a7ec32d25460bb2a7bc2bf24d953ae9518400a8730c241828788a7c30ccca1c53a7a7c2129c4508639096a2e947f094bb2912004c36e94eb274e518aa79cf9711a94e9e36e8655057e2ef49d388b329c953ae26293e0a8a30d0415d8404a7c322841c581230c72195425a94fd27c222641a187e7057e49b4a2853e18c7618dc20293e1057e49b46a854a18daa1b6400954898d8a1b24009546795de199c5745415866a105c1e693f187fa0bf42485147a28e5222450c8a1094e128c65953b995d23634550537b8646123c14a8310a5372b4c10c8aba9f47236c264929a9ef346bc1fe4e2784be0c426e0c5770b0a2242659c5b521ea41bca5d8012986f241476148a1986e3704091838b1c4e22845dc864b0c9a4b149f88bef02e20b9c65994eb11f532ce3e085390246)) (q (ReplayFast.packedGroup 6 0x482410c88c5069d249e021864316aa0cd420b89272aba34065ae878b0d0249b43a495491c320afcaaf8402924f105c021955d00862c8420b8b6916ce555c5a589f91a022bec49383a92a531f1456649278f8a190c021878b124d340620b84491a024c8c7b0856102e654a44e9492796ba2d5456689270caa34dc20b834714b2285c54a95631192450c3f584bb0b8202ecab28373076a2bec2b78fa0aacb08dc0fc81f52a59558e1ef8a17152a104c32a8e66aac308fc9b74f6986823da2aafc64102e652644e9555d977226a44e982c706823d8420181c102d63864a9d555baa764c644e982c522d5555e33d8f791c32555c15f9529107620f48b5931913a605c4aacc3410805555e15f952920ce45ac4e950638392418aaaac30707fd36f63258dbd0c9d554e15b83fcaaa319fc623470d892a1c340f480490e92146a8c7c013231d553e951844b092955361e4822d0549552e71587fb299938ae19e8e2aaa9316a429d953902d61a04328554786761124aa2d2a31375550e15f916b2a6a2872aa0c5a90ba954fe20f822d066a0daa021c7c5008554ee39b8edd2a760042980c0190e6a4c02a9ec33704464e12a9dc83d293d54e639a853b096636fc7db5537916e2c0aa9ac221057a0bb2a99c3d503d21262a98c7350a76290aa97c53309614e765138667143d37de1a1939d1bee003aa96d3790a661f9aa94c7350a763b747be88a09f733ee4036552782d6194a9bcc33526f201b2a91c8970c7a39faa03d1ab11ad4ff658593d7916e2d92918cbbd065a48c2021cd490086501a9d3c5af02e60d0c9ce8ca1080a1b64162800e9f9b1cdc1a08fcca70312c47b0853325454b1e1a1939ca27320bc2708768a19309bc1cd4e399f3653da6cad1c1097d152e225844d2189010e32180432a3e152c6ca8803100e38645a9926d116e43245824d958a96190c021951f1c7219fc6ca828522724e0271cc6430a962582440d26d258d1c4639a853b274d152e0218c8d0086547c2a5880710fe220470c926d0e2238e486c926d0fd643245689209157143260b5841b26464ff271cd26d0b52510c07393d68e231874392819722ad152e9d180430246547c9db88bb1166284c5488acb0e222b8ca1d83af2412432493b8353069e152c0c4920a8e232dcc71c8710aa3f2014299859f099e19f42b1551d812e024c3818a7ca7931a849e4939a8087010c6a493a2808735240215139a53a200c46d48798caa16fc37c8543227221e29c0d0d91609464600790c6a27320bc4c7c5670ed121e632a8bbd0b821bf437c82cb22711ff64dd92c127010a168d588da8087190c4b0824500860a14a018dc3050a190c3c593b711660b443a48feb0ffa0e7c1d483af15f22b8c6808449082e01ac7b0823719c51ff652a8a1310b21ff420b871100d62014299859f0ac612c432a82370b8216fc05d84bb06e60ed457c856f1b311ff65098ae328763cec93b87fc8e233a6c680843917aa2be2142c5a3050a263c1d787111166168c142887915c5263e2d18285131e1c4636486c5276e22cc5418923254620f4193844b0e2212528adc8b31521263e321898f1b861e2ca908c450b460a1445988792a4e2b8c411915a9d3746bc19a89bb87fe0ff40b59524931f168c142878b2a52547a021cd4900850b4645d91908087010c9d14285900a048ca914043808609164598aca80873a6ca8e86a100860ea41d988b327362be48408ab080871e2ca969521188a21644598a91163e2d2435886b3048a33dc0298057131e085c16889350e820a1413f84bb008608fc12589bb0e0a2be457180bf06660ed42e083990de603bc0975487876a0ccc27684e926261feca434a4f8e6a293a122d52d2a42311435686b10d664284122894a9d37190c2d1951d0d421d2474d9523116621e63c589232592549c4118879107620f47058a8315f207846d2552d849220c43b5552b963e12f4a72854d8a9a1cf2a94c09501221e2c8418283040e092c9df8a68aa4f168c4919527100e4592a93c06d03ce4d62680d2c90666112492f8d00aa4b0afc0365523900a14cc33b85629d371e2ca908c450d422164a8f88b315c62c7ca1d83af22b648244f08741104620bc2a58e9b13761af45975521806e00d43b6551f94ca0ebc8a5551d8c8635244b05517977a4b126cac6791b2949e6299856292c322cc5a9416192c22e9c0b09220848b30841224e9b9246168c30895170e36201c7bc4e1b8b52187474d47498f1612d470d87488e9f0b6c3a750a18d664282122c005048a138c3b64d37897a1fdc39e49bd924607a469b47fd875e1ff44de8943019a0d4a8adc219075e1d0425d9209225a49dc8ad49bb875e33dc4dd92770ff9456e93c915b06a5546e48b88dcaa2f248c2d186110d8645947bc871aaa2b2b0c7058af0a793182c4a352e189d200fa6bad313072d351e03592e08c8735d49e494631a8e246c39488090c861d84a8695152889544606f9212aa1b5444a8b4d75a8c64f2440487290ec254346ba9515844a08bc81f8bbd298535d6a3193c910121ca43b08d75297a54343c588a32a3228fca8a87e10fce14cc29c93c110ae19545de867f059608a4a48943d0106436419f89ef15a22c0c6f88aff0b8235b43568f07019a297aa8cc42d2a2f08cc5de8d86aa2b228c4048729147e1f8441190d9160e2b9ca89ce0b1571) (ReplayFast.packedGroup 6 0x3f45c24b9b906220bc411913d168a2b7c1ea80471736236c5cc81e302aa03bc7838b2b183a238c6808af49737293454486550cfe2ef458d881120ce048c5cd80ef1e0e2cac2d78711021a006a5cdc15302aa02ec0e685c50dfa1c0c25e86b3173544f61ea80470cf2246c0f4862b1a3e4cdc89e86c50d9233cc9b18c16a66318942ea511f8d06234a850c5a91bb93f2e17382e305493ece412878b10c61624710c78b104a1d247104f41a73223a25e8cbd11baa0f242168f4097a3010c0b0864317a21f227abc161085a190c02187c907921e2c5e88dd51e83236c3f5873f040e0dac44d8f01885a0dac1b98337085a236c4078b9910223c0406d94830a763c82780c16b1e1e4de26eac3c9085a19fc5de8685045a516a5e8c3c9085a011c5e888db130a2e6419980e103c6068c0ab89ff0c324dd25e8c5d7085a1a0c5de88cb045a0ca4aa694cf277e54d413949db8c560f3c07081e5130126d62ce9278930b236c9f180e117311afe2d2851a8baf3f2c67a41618c86010c3e4878b281205845ae8b5516c62da43f685d716961afc572870d164216a45ce88b7040e2c3c3a4874713662cc44c289d302e626d4951853321d526d61a1817322d60ffc18382bf089a49b488f49b38e22274c0b993a7194211342259318930b16a439a853b096613642f287690d42208c4b0ca4311011d1e39b82c70682081411f825b0ed62bec9f5882306fa10e477e470d8fda199c77585c1069a232235fcb6316aa2da41e48eeb040e25822ebc6ef008605845b1864316aa2da43f68b5d142e2a54a0487c904ea1e2c319946f19761d243868b3113662b9445b821b161e1d1c55983b1188226d46148985164216a433a861d0bae02ec873835113b6101c35f9323179e2bea3a3cb6907aa07a4315804702ae055405387471c362c823a3c0bb15ca16ec2e08c0501da231c034835129ea4faa386c64302c22d543a48b69008650243e485af0d8618444d98ae5116e2c3c3888747156626d459086750e1a316a4dac875118e35b24c2c9b513722eac4c2854310c62f44436474795ca18441ea81e9008e1d1c0ab815515f64fac05d80ef28d20dfc1a89369058e10e478049b38c86010c0b08b6916aa2d745b18cbb040e1f241e4896199c63e520b0c64302c2258249ac0792226260ca4e41618c86010c3e48161126a3f3c4598b5b27362cbc4128ce10bce0dee1bd88e8926b010c0b089250c8650243e489b30f1624d47e78dd50b5e22cc5ad8ab115c6209467083b10e9223a411f93b70e2210e49d38a150e6e3d841638341080e3d5c1024dd5a74620944598b4915622b8c1d88a2f09b24f246e180cb0b86383c6b6873b0de2218a4d9c64300861f24a048161124a24d47e7878b136622cc5ad8825008e18642d78749145e23a426c93b70872146c38893a70b122dac86988630fd612c24d9c6190b5e1a8481c88b3142629545488b5b16922b8c57c88250d620e949b7825304a249dc51790a109b24f2458f4935926a3f3c2d793a3104a22cc3a488e9276e10e43888417274e3d8450a49478c324d044a384c5288124d64d9893527460f241a385af0bc209d43c588251166284c52a8a9116922ac435886b30e9241545178ce1047e3d0457c88bb1baa2c3458f860b2a7e49b42ea4f4186663ecc1ca4dd59be6094c25b894b00a63084a6384bb09c526ce35085af0c32011c3fc89472746186435085af126a1d245178b871ba9251e9a0926926ae4ea249ac8b316c10586321816112c11c3687385d682c34e8c02186430f9222cc0b08b61104a28bc67088e909b21c3432285e706f710e411f80ef06f6060457c470d8b5e1b0c77a41618e1a0582286c71d0a1a386a472c259266105860218dc311662d844128a9114aa284c32194090f9209d43c586330e9228bc67084d911ca2b8c4a386452a561af42f184df13662ac406583b11ada04bc09885b9030e011445d8161126926ce37783d503d218ac023815702aa146c05d80a701da16242e0817f04e20164339c9b30ce5251e350894691cb08fc26c86a116c22094a0489470c8a178c7a08ab111ca4f1295ec5b50b6e4af27a0c62b1e814f161e4823f15f20ccc94993b691cb0eac472837e9e830f240f4804702ae146c07085890b3a21ac03683132a99251e30889469a83275c1524d01874a0dfa493c19703320db23fccf4128811fde33b859d0e3519164598b2e808735243e2804316d219147ca470d8e92386a322c64300862b345b489270d422d545ae8b67142e2a543c5870d169619142dd8d0115ca08641d792092a3e1fac3fb87f92546048c3a09549278a2cc48e08d41132d4f1636a86d92ab534065aa8b5d0f160cd420b8e591a021d24a88912b0dd615f42c2954917fe274a322c9270d42190c0218b5516ba2d9c3c58b210cce1d2437e864515ca0ebcaab4645866a105c72c93c50c8a05ac0b98e192a7254ec4e953c5866a105c72c83470d424c8c7178afb0872112c1d4824b26320e0c36a81a712ce2cc2386c0430c86249c36286c91246168c98c8327278a2b345aa8b5d0e1a3cec57253c5864e1fac41e93c48e1b1b14364931908962d543c58335082e4fc438683b509b23e82a94c91911ba12640f18ce8924f35240218b69124e3e52934c62524d1249e021892715ca2da43218b672aae0ebca94555796aa2d9c57287c5159a))) (q (q (ReplayFast.packedGroup 6 0x1a8457892291e6224d416782cd18c9152e32180430f9205840168b4f169a209445184b7139a152c681caa915b6195433f8d6d162d27362168dd511b6203c4e688e9117610e474d8b04939b10b446d8b9907921a849c489a90b5e3c04326822302d23c8225bc02d0c86010c3e4816111462d045a68b4f104a12dc4e68b991022203c68188e9117610e458287fd02d6226c78794ea9a071a849c485af2a2e52ca4e6c64300861f240b0802d169e228c5a084b70a9722ec7278b04896f049c50186550cfe1a0c5de8b1718a60b2c40883292a6a048c7588b270b5e1c444e58b9b296500b625b802d155e05844e68b9910221a1402d942f02d653cc99186a115ee152c5e78b2c8a9716bc65086510a964862503c5a90cfe484c72793c10a66520a4e6c4b702c2281c4e64b458e7e280439e4a07896e048c02181610c861f245a2942e936b16bc19f81192a0618ec05c46739146058225bc78b1eae19cc56e802d1556010c5ab8161136a340c3f58b9902fe228c5a18f75096e2c64749878b10ca1d24503912b05e63d02749c1610ce6010c4da878b1eae00b46818add15562d5c45187eb16863dd425b8b19173205fc4168a0795ba1e2c5a18f75140e29245ce87490e7a086c89592132732439c6b191c30dd6069488990ef136d12de5a1881117320ec45ab8a0714922a1406585b911762c1c5dd816b29e61a849918af31e6248a443a8e0f05a612da339c78b0c86010c3e481611eae26d43f58275173205fc89d8673104a3ecc622873f24de45344328863225e54845178ce10426086c178858d00b2250c24e899d134e25e425f84e31d260952339c6730086190c3e4827502c23d5c01689b50fd62e640bf913b0f16340c3a4926f266e16a4909912b21ce06746b191c30ca21bac3ea920729214cde3f58aad0e7e086c1d88a4d14162a245cc817f11822c6ca4884bd14020f7c4a1917913121052339c0430c861f2413a81611eae26d43f58b9902fe44ec3c586ef0ce63ece4128c450e7e49bc8a68863145e086c2a18fb28ce71bbc460878b0c662a245058a4d0e921cfc9378e1b04362c6c25e8a0100b219cc5df513b8f162b7c8528a6513ce228c56c873f10ca415467082cd03de4c127d9c5672275340e4088bbc936b048c0b080431f664cdc9d1806900d614cc4da92790b2a4ed444b8e4f1a054e8e0b08fb327814cde7d98123005a058402185af0e224f0429992791c6e194428285151132180ca4981429f6700b47ab81610c86010c3e486550cfe1a0c5de8c53266e3ecc45d938f95a24da66b68a9e9f670afc5d28fb2a6832dac2d285790fbd44f645d8ad09f670ca4a9a82bf03ae2e6c17689cf13a2081c1d88e0e9c432b441d88a9e97370afc8b54831860a07ec139402d805a010c7ab8ae1151a294432187c902c244f45a3878b10622cb45cd87eb101e2e640bf8e210c4a2c7445d8b0b02d653d457b873d1d271cfc50080ff1e0d38860b0802d10622e6c5cc81e30d0a204402d87eb165a190c02187c9227a4e3c1ea80470f16055c0aa819111761794585873d09b253cc25a851b0aee071c3754b9b8c86010c3e48161024622ec5858e4f168b10745de83292a46550c39a9452939b393ca1748318c86010c3e48161227a0f5402385af0c322e6c32180430c3216bc01687c902c20f540238123168a16bc3888683177a314c1949543285d00b632180430f9205847ab883115ba44f45a18b5707aa049c3c5802d0a2a1894287861916324e6459485e71c4203bc4e687eb101e2e640bf81e313fe02ec0c885c314922a1445d873f160e2804a7a80ff15e5273693c93c0805b44f45a183d5008e27349cc8b290e92179c07785e502aa13640e6802c9c43281c32a867f177a2c641658eb0939b44f41ea80470b5e27345cdc80f17321a140f1815702aa038c0c88ca1173527362d783d5008e048c38889cd168b236c20e8c53086214cc328948318f2054a4e6c3d50caa19fc3418bbd1632314c1949535139a04345ef8152906320c432180430f92058489e83d5008e3d5c3c58b450a2a1894287861919c208fc74987eb1c42314c34192789c431e2c670823f188a388446d4e93904a3a4c39f4e2187aa049c32a8bbd059620441949535054a275c5d28fb31c424cde0eb91e591762bf2710ceb11c413ece515916b25513ac63568f070b821bf40c18a5e9c43287c8b58c1d91762c0a5a2c64300861f240b0913d168a1074629842f0862016c34185330246158c2828595276a225c681865118f2180a5a2c8310c86010c3e48047168a1fac7d94b9b8b4a19443268d6523c92d165a288db02c12d16418864300861f240b0913d07aa011c7ab8683177a20441948ce11c4208fc5b585a5054a15e44eb87e490f305cc04248318c86010c3e481611eae0f54418841d18a6016c34185330246158c28a8595276a225c4699483090e2602418ca0b151244f43c5883110f218649ca8b2b0bce1da426f84e1117603bc584876b047e2f947588af490f320c489e8b4507aa011c3c58879101e2e640f1815702aa064407787490ed23c1c26c8b2b0a3632842d248798f16048c46d8683177a0ca43b58769047e1364152851b13ae2dac2d285790fc920c689e8b4515be29345058a890f1620bc4188b9b0c4a186458d9395165621e47f58f0711b61fac5cc873f24de05fc10d8a011756) (ReplayFast.packedGroup 6 0xc3c89852758c16517a8e8c15b11e600b28b9c5391e913d3e016815b11ee23cc187884f1e831164a094ee9861e16bc7a0950317f645f460b4e67a2e61194541415b805a243c0ad4bd3a9ba043c19992748a2706ec0e281548a1b193438e8c7903ca050a0adc64302b6144c3e4802d0f161434411885111da399c5b08a1314aa2a445ad8b53161a2c7c5a48a830ed641540d287690e9208fc26c85d7243a2be45e98df304a6474459784e109be2e145f28d039dd21fc439f82cd10c92f4e11f84d90bae2c7c58686551a062cbca7284e109be170405d823f034a2a4452a8a13243a2be45c48bd3014202fc571808115620f2411193ab008e3d3a681c65516922c7c5488a55142609d446f86330b5e1c448a98607269a4874299811101022be434f8ab102fe067c0d083ab27562b8c68193c381964812733c64302b614343c58e57116e399a8e8c5af0c9a06fca814e6795fa5364a458e6723a1477e007801123be272a9d5c3c904460dca8e8c823160a27bc5848a6d16062bf465d90550e1a0b4c209450d8a2600b428691d09eeb0f249e14bd3897642241d2834f07c639da286c6430a2614324b6c2d3126b062420945178a662f4a286c7c9005a1e2c9ea88fa82b7056c33a8c5b0c3a145c0db850c8a2f19d47ba415b8b5216ec28986430f9209d4016878b2756145c5b08b5b161a3f2c0ad89a91ac6192c29988fb104621443b58a83047e06940b2921d00da2be416580c082b73f2c5ad878b27562c345b085a90b7609d493682cb0652474441188510ed62a0c11f81a501822be4a02921d05d60b745d240c1965e2d245a9876909be138482a876b152229545098df304a62f945c4893519ee056c4b68993014a12fc060821d284d48761de933d0729474647d8fcb88ae11645414517805a190c3e485130f164f5428b8e57916e2c1a3a2c329091d145e9d585a90f1623ec411885128261d144d48d6323a205bc0b285330f9a1f6c040806d0246088419482ed090235fc7e585170ba91d1647d8851282649b419482cb0caa069441185a904ea1e2ca458407280a395c3f588b70ed62c245368aff15ce094c43287452439395e32a948b080e49b419485a90f16048ca9a8e570fb60bb410393e5197651f272bc8230ca605bc04087351cad50161de848f037206dc1cb86530a764cf29eac45708b211ec23b8013001e01ec00889cb0072006c9ea8eeaa75716a430595032762517c38885091b7a3cd44288c17022e06fca7b8653242a1cdc3e69457208136f622b8f41182d063e2cb80890b0e4eac6de8507031e1c72289c0890c8600b442785390a265034a178f491042225ca02542f80d215846de540d8c86144c29c802d109e022c3ef87e5112e1cdc1649405972e243c4fc4eab963e35b457145138a7200b4427808b01121f242d48b970ca61a049368eab275e05d400a832911f6115423b847104e60db4a0282e9054a145c28985daa80b16a409187e50bb6275c28b82a4a793211c22b88f8a78b118c04092c78b6e4b1a9dcc7291db9353e6a7837d15d14e8e58c8d4f27714e8682f840d20514cde5de881b2471258629c8960a453243490cc84711e947ae70c8edca2cb004400989ca9bbf18ec6ef513b88ca23d2898c46715053d0636b81c52a05190e01688391e8221fc4018c09005a190c47986db23d65072877c3d5092d3ece2308fcd01053dd6a068f578b5219349d785dc9e831f147a04cb38e6a14ec6594f41805a3d5c41c890d0c8654ec7ba93010722427447a843908ae3d027bac839121a190ca9d91650b320e4447a843908ae004c7a04f57981200b27a0c00f28993bc603394429d632f545734a4f889e3a6a35dc8c9116e5362339c6d711e5190e22c86dd11f1175e2da8a4e896f23fc2eb4161821a00ea021c8ef251a194a016c02d0ce62d2c3218b5516ba010c5b18b6714b2285c54a816111821f2413a878b0c6612dc57286bb0fd62e640bf86851a062c842d48de30e7e086c4da8749225617748738d6323861bac0d2911310c621b44138ef09bc7038c8504d038e7e084c10d926f168a12f425d8bab00b225d44bf89a1129a26d418c886510da209c889815d244203f407d84e31871281e02383d50c324eb24dac8290ed60bc443246bb82c2048c503802d096e2b945b38161164226d455980cb0762340c5728ab30d762c826dcc40b1af926d625b86730c8600b45b3816100861f2480089b507aa011c09193c111b601a493c84870a2a378a681cdb928092f461a989cd8e76170a4dacb6316ba1a0c5de8c5305960ca4a9a854b161e40045a5878b16422b9432a8bbf024e048c5aa8a59142e2a544e693eb0b7e170425d80bb019a26d45988c2917363fac5a28bab1afa1abc4668ba7170a093e127876a9737297c2f348cd9052216c4668b84936b16bc38889b513a527365728b21177e2d5452c8a17152a41945a287ef240a35f405d89cd0e7616fa4e6cae507aa011c5908b5514b2285c9d0834f09760f945d381f1047e09441528afb13ae2e944e9810b226227fa2a5c2bf17362e944e944b7805a190c5aa816100861f243c58bd0859f0314500402d805a190c02187c902c22d444518b41169a2d3c41282750f1612dc55489cd15b6340c2a587eb101e2e64408805b1eea0b3ca594e93859a0d3a167c17f0fd621941d88a451502280c0b594f329ea)) (q (ReplayFast.packedGroup 6 0x1ca444e80b1068a07dc3af875b09fa20347bc850c8edf01742d780c120420f041e683d718ee54ac96e88a70bfa247c26c94e3288a43644128ae71572092c3ca876ea5bb185c02e4c778182242463b52bd8ff227da925d01f0462474615782ab064609ca810c05d1e72278a1c7c92118f90176060805d079a3e741c793f4a03f08ac925438f818201741e68f9d1f29063e11892170ebe131c96e405d8182063c61e890927ea278c0c7805d0182063c61e8909071e2a864598ae4871f03040c78c3d12420e3c57e94d926d10e3e06089e3031e30f448489210782436495e872923a2227487c833d1eb20e3c01c862d88f60ab20c7c9e301824084316818f161a2cbc5718af915620e8c07c944d203e2da20c7c0c10c5a063c5888aff15d62b54551840d185d063e060862d1242063c5508b0715a22b9c54f83a301f218a445883d71572447e12583809543540c060862d154222ec394862d1242557455984b501961d642e091b30caa079c314871e95432c845698ae9223e0a3c550418f818218b4490814f031e23cc21c8457109e38248ee828f241d4086a2b8f950182242447b88f31152115c22c83d9109e4082ab1cd6d15a1557e48f8027065e142c44a555d96422b946c28ab2a043004c7048011001e47749ce8d6d144d0f9e40683e68e2f52ecaa143db87b6448a316c9210c5a40821f4c71707d2148a6b9c91d1ae50fa629084a107d1278ea15944d13c655741e683d729e15576a1589092ab9278e4f1942aaabb03044545557969222cc5a55169879a0f5c9dd4ecb866616dc2da9169286a3b2aaa4c0a9032203aaaa1c2410fcd54fe2b085591129428e602814ca0d7244c33c906a903b428c40e91aaaa5743645835279a4f20a12a21c2e9234654ac1b540c181823ddca215539a33a2d72a95c0ab01d5548e1118eca9caf395c5ad550b87420eb454e5503a1a22b42a79c43917ad539600789caa9c752445b154c7861609caa60cb61104a2da2a08c089282152667558ab0a90b1584410547d96a650ec39f546f84664172373c72d0dcd1afe01f80850d7d518e792848ea7bf00449ef545ba8d22f82a21d4430182515e9fa944d921223dc479884f1f9545960079164a88722cc06088b7161e242447b88f308ae11644279028a883242469c53b791be4edaa1ac1f300794fbe1dd8f9b06664fbc44e92550e6a51a2a13c0170239447ea428afc9db716a433f8eda903b207488f540d87422b828a0c64b2282194aa02c0f9074e0e029eac45711f54d6622c88fa8c7b2ef431e881129310b3e06682ce818300b468780c127f945f640f82290ec1431e5de88cb04661d827a7c23128693be62e08afc9d63022400b853502ea194a060c0c11a1e00b26dec117182d343e48190008a9b15242a64bb5845a5322104c3b9023d076e4878d38831f243c91540c18182082477c802d0e523ac40c78851176a2a0c68794630ec209045d2882303b63d3a5dac02d1df22144411820901821ca4758818f28c6431c5da81db1a1f46cc3e6867b1a1d076e2da85b7010221443948761048208a43f3853300da076c4879358976b1ca444e8dbd101a417416d8ba51769431e04f800f218e243c69c88f7241e10e4a254ef9805a082448788f2831f213c29c8e771ef2063a6decf791df2192a687c1650c9d294e2c1917c8413082441193d516b603043df8acb0f16294c896802d109e214454181a5161a2a4450994630c8636f45978d0f15f20ea41258bd507021dbc21d94c0a7ab294c06087bf041200b4428884f1046518c3218dbd2826343ca71527593f21932687c72908ce49d444d85b50b6e3b2427d80810c62012428d8b6b0b4a202c2ac876103e6343a93ac729113a4cf48e8c9a913f20f9a6dec7290b5e1c44a81889d182e06fc08b803b0ca607dc3e6876094a703043df8209005a214442787291046518c2d48a531b7a2a0c7a7cacb16b6227499e8a3b15f136f601680c128c608243df884f10a2504c52985a90e52208c44e8bb5a67a538a529c5a907ce203482e896785b62e921f3c53b1352542c98042098182518c5298dbd005a190c0ad8af91d622b2c1d48b5b04962c345a48a9114aa284c3c58b1f176a2f54597843d08760e0407f8c290eda4db450d83e712ce07c4104904a92cf092c1d4838101fe10ec21e8d9907ce286c2f1820b12cd294e3948ead14a63d5a758c7bf01811d2e44c874b06d536f601680c102b61efc6de843911f536f645b8b07157253ec7584bb58b5e36f42768b87176936f601685af1b793ba6536841294a716a475690b31ac614542838a529d5b1a0493691b320ba0b6c3f04a5382ca46cc5299279292d36f679a8dbd2a0539de29c8a4282b7115447d40c1805a237c3c5863302b603043778f4f142629545488b5b11e6208c73b8b2f18521dac3b4884f09be44c457c825317ca179c4288a83034a3ab2060c15b0c8600b43c58f4f16c2284c52a8a9116b62d4c5868b4901822c7c479882320aa1dac3b4884f22622be46f982531cee2cbc27084df17ca179c3578d03170939de77488f681833d3c586864316c2056c3e48275005a4744411884f22622be42dd8b5b16a62d245488a5514261e2c3a490550ed61da426c9275165e138426f8be504a6030421e8e771a020eac5718b73156103065a98a9114aa030467b87f1132612fc937513191ee) (q (ReplayFast.packedGroup 6 0x18b61e08cad01de017a1edc89f1656511c1ed8f2d082e0f3431687b5217a247c7ce931b046608ac286954d10024ecc34c88b313a63ee4aad4699942a3ee4541462d87b60f343168909212518b61ed83cd113e2cac19a841706da3cb4119822b288e105c19a862d137601b434c844d0896067ca3689cf8a724f6432843db87b6227c59587b5288e1ca4286954d100212d47be875b139e28fcab884c7254645ac7478a1f22864f7472f8a26943f463c72f8a1e9d1f2a0c50a8e5f889a4e024e7c7b52abd0f6ea23889f16563bec1ed8909089e3eccaa08f1d11ee541c009920f001e1a845e79123139d0f6e44f8b2b1df60f6c5ae8af327322f3c8918aaa8c5b3a3c394880b0a664fdc9ec93b487b70f6c44f8b2b1df61ca44598afb0c5a2b341258e5f11360d041a189d30a7653bc8d9816b0ca61a8489194189cbf1ca472f82c71d1e4a8c4dd840302d646cca274e8f901654ba72fc8b315ca3bec57d8acd0742511c86a93f7254638ec4dd462d913e2cac77d88b315f61ca4316889b06820d0c4e9853b29de46cc0b586510ca6066c3508f8b179e3cf4559462d8f7a1ca444f8b2b0c5a0b1c11294511dde46cc9518e5e8c5b227c5958efb11662beca2390d527ee4a8c4dd844d08964c6413985390c5a1a84325865302d61a7a316c3d70f7a2f3c5598e8f008e18b2891c3d922450f6ea23889f16563bec57c94c116c24e6cabd8acb179e0f6c55854ef8a7653bc72e557b84961e543b55579887223a277dc72908920cec1e08eaf21f232b41ca803b1df64e0420d91b2aaef541ca8192f8a767132c9d98e9a9f7305cc2db8335011255d4abb836722d639647dc557782e616dc05c8fa71bed55d606b81090171541e7d98011278e541aa30c51700d92fce410948517e53ee60b985b7066a4b14963865307d614cc7dc54538b6a14ec71b94532976518454b53c58dba4f12ab9c59f112955c640a8efeaadf019c1198c009c0f381c4e953f78e52202c29994bb276a38dca308a110ca605cc9fb524f866a46bc927836d046603840364e8f8f763a3aab6c80b26f155ae3b081230eb555a67d98f1d2a0e4be2ab3c641080155967d98f1d2a0e027a839d1c109c92ff603d8013182e483c8398bfc80871fa49ec8042aabb0cec1ca4c3789be1da2482caad186e241484e954123b955363da9102aa831b7423188f6aa5719a4a93c1d30df954362319506a9cb5394a8391651f673ecc1a181731b65541e0b88e552a05539623093c708c6004ca725503810e1b74a7193c499cb18bc3e38ce4a9c714ec4504fb390a20b147d98735296314ec3f454a58db63c7429c884f17fe4f649ed865313f252141fc87e4a66f27e4a42523792224cdc91b54818e6a47aa757c7351d5d515e167834ea89b14e4a9391ea916318a43dd88b0a85312641808492a82b22cc57c53d79616343c9eb51038e52440aa07c7c1184d31761e88c5ca73f0cfc08f4b2ba37a2caa013c6290b46009c0249266a37b4e7c8de940f1eee50a2a07d1bd1eee42628dec9090dba1b6c8de9061205146f636e86db1eee242445b8a831f9646f2457c3d90c5e22ba9d6c62f27594fc648f87c118794f9e6b68ab2a37746ec5975099916e426290cc45724314f76007801327b948664829218a7bb00445134b45977e2d129e6c55b0b494f26194822f13c5077e31581df0e3d4ee6268806c990b18ac2d18c84937f2e9c4b28993137e150c260539f80ba2cae5958b0a99db167c6764b2b916e2cac5b2537d9fd64b645d5904b21f54b663f8923b84361cfa2b7c7910add424602392d897a72a3c5e94ecb8b5e3b2a7c1c6d927cd00a6232802891a323447974e6588563e0a210c421247519ce42486730e5e371c66d88f30dc2399240cc91721223b5440c53699092241c47986c70e5e1b4447a81c91ccb01f43c48099060e1fa473285551e8d4c2e1bf810101fe4df2382c7910e0941a68a69068a113009484449b3a61626ca9b1c013296137de0b98df6a5b31894a5246bb91821aea35fc0390d7d2f4e1e78bd287d31c541f449b58f1a26d2774c9ef1dd1477e22593f08053215401448d191a24b62531c6df14c53e0e0338f82a18f004c8ef4ead8e523ab240ed0c710394876229921ca637112ca0a4b8fa7b22e3a972d5071fbd4b760e4940ea2a70d049e64eeb8f323baa89ac019226935c632b8d70a10b1b5c8a9502584d642126aacd5520491fe644d87f89bc71a046f149478b4e251a7d9c8511f654af6194954c8e2316d43885285866e4e7a92fc5ad250936de3998db69b3f1c9c6cf523d877a4d8a03fc5ad00fd43ae2d490eaa4770ccc92f51e9921a4f228bec72d22f9462633f9540a1530ed49ee5021866e4b9251bc91b146d23c6478931a9d3b0cd474e501d836e48ea2fbc5f723d136be251918898ef0bac91e4b2b9176343c5b34a6f975635f45c2824f174d278e1ea8a6e937f35b437c87030d5e07523b7cd7d20f62e9c35794808c2744bc26044dd8f2649dc5a282130fde41ec6be882709ba2e9a127c829049d149e4138b84893f127c2f286ab0a4d143640093b889fb1e3c7f59277137e2d121c4c729101254343ad434589b242a2058cb2b155a4e5480e405d9eee278c02e85af0ede184c95e805d13c603043b78613115a16bc30080b1071204641c5889c816301742d7876f0c2618044f180c11b5e) (ReplayFast.packedGroup 6 0x4a922c85309ea1dfa48ec5f126d2009a2f8c0270e5e17c23f1c91f187917c63f185f102e2072472a92450fc617c40e481711caa009c99481c7123a02041a180b92a8a02ec29990f50caa51d650f88b31f3317045904a1f8b822c7a48ec53b0fc617c401381c9265243d40b886d90d4213ac259855d29ea295ca5f88b3143e2cba2f8c7e3004e17c42da85b70b5e24747cc8f550dd544d67aa80108be3009c3f1891d0f5e463445586eb09ee17c4a35491d804e1ebc362931b115644d4362891ca8bf1794575518d8b0216143bf4e5d8f5e4c6a48ec91d109a0b143f48cfb0a7600fa48ec6c92912003c9c04309860a0c243c047e3804e1cbc0138e5d123a1f8a62bcb3115ca2bec1478ab2926f4f9c590491d9eaa14e44258e7727b23de432547e39cba009c3f1891d0f5232a2403c2bf100e1f823f1c0270f5e009c72e8c570fc651d49d191348fc7009c3d78e5d18ae009ca0b87e3276624dc98d92c7231a4e04406853b002621347a44937804e505c8748937010146f63be888e9cbb009c397945f004e39747aac53910962ffa72ece5d28be4f648de889d1eaa0212a2fc0270e5e517aa3ac44d2635517e72e8027089a4c6ca28c7af004d505e2da85b727014c6e455807d17f61e0291bcfb91bed46f62db89369cbb397491b92c7004e1ea439791bd10821dfc27a931aa37b009c3d491bd068220dc13351bda46e009c3d491bca70300f401f8784a37b4b1c9d1918d106e386404c8f4b02d64f4c6314e5d804e4ca496394171cba46f4a289380a8a713bc8cc4b8d89ea2e32a28c84b1f9a406c27a8f4aa37b39740139329237a4ca43d1918d101646ccaa2816b2292226c3ea8652a653234448a8c929cbb009ca0b93291cb9505e39780269cbb5144a238bb9004e4e8c89a85b5004e4f4c01f8f4b282e3972a28cbb9004e26a496284191ec200f401f8f4b0106505c3c25447922a023a9ccc0130022325a9c0cf0b0c5a4cda66ac08b011216d466a864aa6532ee442589a926373f3404251bda66e1ebc8c6d2c7274600340098011007e397289acfcd109a004272ed329298935ce275913484cf1e0413381fb28f249c25f7cb6b0a3922c6458862d8d064a745de868517320afc31648b19162226c3fe880f0a66463446d48b1913a545c5f7881111b522ae3c28a670efd1fde425809c80bb15fc2bd877e804f0f6c01386c7181e01723f1c06b0cee4b12013c3db004e1b0c02e8c572731009e44f91bd07b61f8c45787c1004e1b148238d728fc70f6c490862918e21f8c19a8f2d082e0f3498d92e9116212641b6874f03d2552420147e387b624843f186290fee1134225946d0d8a165c45547f787b624843148c7111a25144a2387f70d8a51b41628e5d0fd6478c3c594529cbb33ec9c08ba521a51fde1ed91e30f1618a44908c7111a2514496387f7254655147b090d31cba1faca29d47528f9514682383daa2d73ee48b583410105513e395872d010933ee1a18cfaa88f1b249d1543f85d208eaa07c8010e523df29fbc729057e46cc3f353b39ef24b129d6c75f05d21d629d3d41515f54e8e8748171258e395404050e9810e0224a714c5792261f8a1edc3db0b5e1ed436b805d0c2e517c30084ed18ae23f48748fb3182d45a622788f6a1d30224a864f398112540a3dac3db0f6a017436c86d50d423ddc75e8f3922d243a47ca93a29e7345a479c53a396b62da4a60947f11d143a6a3684510ff643a48698eaf0e6a14eca29933713be490e034806710414276182830d0fd1280e5018a451502364264bc03f0076181a3dac3db1d7a0f6c7bb909d2732490c36c86170f6a16bc7c5943f192e3abc3889123066a12d4a3b53998c2e16bc2fe860109da13a47c585af29ee51a49d3844b1bed490e36c86d5274e112c007521999762d528c1cae315f22ac4878c3a31c1d427662583da8f6b112419d83c107b655743fd85af1c2e07fc75787b491a32454468808e920b044c1e389052055424e12f82ac9f7355542014c979f52047464b4f8b868243c27c1c0cb02693cf6290851f0aae169279bc51f094e29da77dc6d50db200447c14e8f8d0a2ef464c8f369a47044c6914e5f85ce490a669c61718e1241603e83988f6b00ec01e83988c5b559c73f43db913e2cac1ed862d089e1ed4ab4462d87b62cc47bb864487b718b4a0783da8c5b0f6c48f8859113e2cac316844f2432427447b95410d422ff45e788af120918b61ed93f1113e2cac31681d715a62aec57483a1115e4e8a316c89f165624b41ed93f11a9218b43338cd30d5a2b946b688af1565334e45788b3283118b69cd88af143d0f6e44f8b2b0c5a3cb420b83cd07b624242278f9d2636124414e92e887b718b41e6889f16560cd420b836d01763ddc62a8e5f07b531567728cd30b810f6e3168f771dca555c1e6889f16560cd420b836d0176460c3168f7707b60f3444f8b2b066a105c7968b6927362be4a6089d318aa1d3cabc83fc9cbf0f3419a841706da11246518eaf1ec251a250fcaf913a72f3c55847b5889e242420e808f0d061a6696b88d08c5b0f6c44f8b2b1eee18b4484844f11ee52947d995410d42541c0098c1717fa003c5e7803923ba0f649d6462d87b63ddcaab8ee50c5a199c4598ae5272e0f5c62a93e68c5b555c44f8b2b16b62da49cd8b61298218b4a0a8bcf15620f64abd8c551595))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x290e52188b715fe2a7c5738e211b19290e5978ab115c62be41d88d8c8a6b02d403283a71d024f5493682cb0cfe195443c95072a1a477429a90c51506463c04f801317fa4be41d88991005e006c4d280f90f2631045eb838122f63e041258c0b187e444c411897d2939274603283a727aa3a0433f867d24da02d42d48625149e03046158d290b4a290c54989d09a53022429c8d2894872dbc06085a50a32136427d89e90a76290c7a4c8231d5b1da472b4a4f90f2541ca86909693a303042d486250bb6146429180d90272515430084fa874f01942d489a90c9614cc1d39511149e506c7ab4175810e3ecc0ba43a7971e0196abe80650c720e9c93686810e523ab48d9905d10a2550a1d3c06513a202d495786db00ca19f42d2863924da55f436e86d71e3239d442882b9296e355c63b88990e5e27a4aad8be91f4e0e9c28c845726f539d636e86db28390e9e42883a70e6e355a4e8c67d0b5218942ed80d92af221446ab87371ce90196abe86d70b52560403292691de2544490994830a7614cc5b58fa500da51bc36e86db016a556c697807b0022274495e4d2f81060ae439b8337294d2fa612f8d2e83fb01a40338f49104214eca5a4065aafa4abc36e86db016a16a42ea862500ca3a84541905f23ba4e84ab440a78f7e4ae2032c8512afa16a490994830a7602ec2ea8625016a4abc36e86db0dae029c394889d0156466c8ea80832566527c5f481fd03ee1fac3af878b0f7e4ff40bf82ef25ca31b422b83110626019418ecad1116e2b8a032ce0306a65554169886d063a3efc03280350a5628e27dfcaf90fa322dc57340658fa222dca9b8aff222601940d48bd68fa32d245868b2f222610f45eb431d956222dc54f40a790a21b5cac0957d0b52484ca418fa516d614cc29d85d50c4a02d495786dd0db61a84aad958301ba02ac0538fbf00da227415c87d1266a0c749fe533588ca4cd218ec31d08ae0c443a884072b0a3916a5c8e45153556167018a9b15aa2f3c56755838b521754312921321ce466cac18082ab031cbc42490ad2afa5602ac1c06717e6527aac0c8490e5e16a42ea92131786520c055853b010607f47ad557da55e1b7436d86d70d423ecc5fe950712c2003c97c95810cfa55f435f55819f662ff4abfc5a90baa55f631293c7979e4772998c7a50e4e4eb2781c3d51e052e3e2d49331206d107e269833524da19f4119841f2afa554c5c78e6f278e004c2e786beaaa71184aa9509780261afa5c7c4d30b52513c84b8b8eaafb118c0b891a0aaf72b8c6328af8aaf31b7436d896100221afaab4c3b11c0555565b08adf081a2c22a11c1d122252a3e2328a8f2845356eaaa8d5a9f4b12a47d255678a92150c37c555f89d612caaadc7c900921472aaac7310e66020a8cdc5a90baa466c9095391aa1a4312758d0670b52022c29c8eb1010a1f947d880df04824e42a4bc9a90c96193429981651c32525aaa8c4591e6930fe07c83ab22f630faaa6c16f0ca5550639493ac90f3213c29c8bff10f140de2d49036a70719fc4089382aa0722dc5ad53d590a24f52a77c3b9072d0cae195822d055d538e48688f6a94b1cb4114875aa8ff240c76d547d81ca0dcaa3cc32b055e0ba444753c78682004416093c707f90f3e1e79216a8832d4c571920915953a064248f510e5e49b473b8e81278b116404c533f96c21e645a947518652123c14482ec82471d440914e8188ae3a02915c9011db5487e486921ea34b23fcaa851718aaa236a856c6db0dba02625c6c731171a004a7c7c3411f553a660ee8e989e73098499f4ea9a34a3cf273ac5a90baa176c33e8d5701b21cd435f4e09811a0e7266cc33b1bbd327e23288fa92c31b6c36e801290f316a436d884f0a722584329873510f114d679c8fb30b5214d482f87350db6213c4b049d1801e004c01c45359f664f144e8905f02e614d2615c7291ebd27c6406875a93930ae418e8310923b03642ed43a78b5218ec6ab85cf11321cd405c8082816b242491580b5243e0e9c3e5c013001e01ec008891c874f1b6c66c40b592120e9c05a922b12124184007414f8f7630aa05ac0b52456242480187290e6e1cd48308a15139602140a788f5089e271c3118e1528b20e7c63891911e8638220a7c7350e6e02140a787cb1391053e33a861f0d8e053c85689f0939300fc01c8e750b52188c79e8123027651e205ac909245602d48308011074f1b6c65240b58b5222749158909074e02d4830800f0a6b1b6c64f43a7a45616a41d386db010a14d46078d28874f16a444e922b0276242475490610026027c1d389c907ae188c70a43a7a41e04ec8ee801322e228ac07c83a7223d3aa69158909288211541e086d711ea3e3c7545479a8b24ccaa3bc4550782376a915c9090dba48aa91ac84d2469017602e84a9115551562da853b1a514da642687e89d63194c32581951d61099e01385f104ce1b742318f5084cf009c3d78266a48b01ec48ec03f0911099e2f8891d0db6009c13392451f66003a133c733068200449e3885504cd49162f8891d0db6009c7d98013226b1cbc9c0491d8be2009c9949369248a44d401387a30e5e24749b480270be24ca4a2a8849013151562f8802710a64f640428b8d1d3e2a5a9b4c0270be24ca42db817328a94ca62308e80a48b49140088f55004d49162f880270e5e4e04922931b1d02) (ReplayFast.packedGroup 6 0x1bb42e04175979e040407f8b8512aa265406785c32ace130205ac4df020203fc5378a1b0fe2084439f406580ca20e405a815b02ea1a049368e19121a088204ec72f013905d62d48b9703fa05d40328839292e4694541890d11f2113ca0941fd82ea47a40324175816a01940ad88390d421b5c36d86dd121a05d475092f903fa1a049368e1904430cb444641fd80ca02d40ad817510720e4490785a903fa417c93493c683fb01941c8920f016a056c938809f121a55fc25a84d322ca1e3c93787410fd6086492e919082eb0194486951f107216a4193845702ea224c3408f292426142c2ec41759c3201b4190888c82df011c8db415b8f56190a08bc83f0f561e0a074c46504ca0cf41ce40ab94ca452c530407f864a389a032c0650d8e316c30e807f0152455a03fc0650d8e316c899922b0b5219d45cb89a900fe02d405584b501d2019436386750c3a316c0db890f0e3d03a603d8011007e1224a4640ab9c36019203fc08710a205d4041873703f901962d4806509a6133c03f80e90156088419c80df255e0e9c060815b051e0a4c044816f0c9a55d405c85cd022e3aa469780488527003c773884f1d6249b2147c0e927a9056e0ad88208443019403f80e9051e1314a3f82210156134c25a80b50b52506c9b190c4851f1314267947f0442134c2d480871f662144041949f066e208417582e9228e0dc42e9864c81d301fc03284cf09a616a436b86db0dba0a4c00a833901be003c4288a8f01d2497c7d380b90c8e05a40368fd502b70bac1748e3081d349b431c891d1fa901fe03f80e90b52056c729860b0c02045c9ea800e82b701fc07485a90a220a3c0ad90f9109e1f5caa6800e851f144405a806500fe02ac25a84d3063a03a41d3841f01822dbc26785a9051e208c427800f034a05bc71c864d059619542e68ea91b7a011c521803520b90a3e288831d00fe03a414783a70b52189406c88fb11e6116423b847d001e054429c91408a2301fc9ea43a79f662742055c5a91d023d443978849172e4f44055431d80fe51fa15cc79d158d02ae03e931b0a021e2203fc6db01d21b740078fb300ca134c25a80b5255e02ac5b7841f1cae0ae403f833f17d236349378741074e50ec10c87ed15bd01fe03284b509a61b6c07486dd001e3ecc95780b50dae01fc0558b6f083e395c15c8851002a115c6c6926f063a1fac9368639296d0c7672b85a90e9212d49378741040e0c7410c83a70646144411f8a428a23133c26289c906220aa4a4a8510874f2b2c3f68ac685732c245869387160902ae36d86dd001e21442d4872f1786355c05583a70bb101fe05a806509a64abc36d80e90dba003c42884cf096a378c92f806d0c7618e46ab82b9296e226439787eb05ca01fc5b7841f01de042c22b8311047e14d439e94708a6b1cf41c08af0874f13fc287877e81d30a4c07482218b5221e469440e9816a01942698293074e2dbc26784c5096a16a46ad8d832a1a02048798e3900ce107c29a80e90442182c2fe955109b23d2229ac5a900ca360c6ad950d05260e9c05a8625152637da20fcb5f16a22d943f6841e8443133c71c82cb018206942698b6f096a16a472b853510461dac11f80351b723efca7886550442144628885d88443088419482a89c734f3c90a4df78182134c5b784b50c4a3aa40238dbd9eae1d049f688b7287514d683387eb0a69360e6ad80b500ca134c14983a7098a12d4a4693d50021356e149947e874f13142d48e811ea21cbc4248b9727a24c6c28094c4852702d403284b509a6131414992af074e1b7436d8e7510a2020ca4f87eb083e395c29ad26f1ead107e5af8b511d122d621d3c6dd0db63ecca8394e51d42027ca578a8285271b7436d872f109253148568f4b0a02356a032c0b50b5201941d3926d0cfa19fc740853516e60a4c00b833901be176c305841f0182550448e8d2f1b06213c7584d838b4a13ecaad4d2f81be293e19c8f74923b31dc928441f8b523ecc43c8df6852714d403285a90526182c3888e38852714d45b98065074e3a0433f867d24da02d42d4841f018234a4aa085a5123a507452788231a5e14642e782929a5f2dbc26c8eac852755042eb851d2ab602041168737066e0af41b78293040931063b48b5a949f49b43409531010213ec39b8337044e0af428c8bb11b052476043945509f634bcaad441f8cfe19f405a8fb310f2541ca868a4f083e004c8b290c51506173c00d8eeb040e39ba29ac065074e4f54740867f24da16a429a89d10182550448e8e530c1636f4300491d988202d403283a71d022dbc2d48535123a19fc9ea89d124da0b2c32a8823109e3e040078037034a05bc32987d721f2425a620c065074e16a429a891d0cfe4f540ad828f93a202d447d843927fa310445b8ad115fe2a7c1478ae698832cbc5588ae315f20ec45eb49d190f25434007491d8c4a247229ac065074e3a0493685a913a24ccc3058535018255041d385a900ca2744999860b0a6a34a405a8e8127aa19fc93682cb0caa2dbca0e81a51882208c7c0803709b2175c04090f3212f4ff482ece571f7f36e4a9b93e5291622dc8a689ef15a22bfc54f8ae7160a30fc208916c9b732d845098a9116922d4c5868b2f15622b8c57c8c3f20aa0ec46dc4f8196de3ab27abcb051b1b22dc5a94c41874e19fc03293d50a6a16a469493592839)) (q (ReplayFast.packedGroup 6 0x19944d4933d1d922ac4a5583b1019621d470784b50d7610241038bed20d111965718793186e295450987390b7e2efc8978ffc87cf53fc1da85111d9509c66878043237612dc0218d0f044209c47a080650086343c110827101d212dc39488b10642395c8c988b729c61ca445880c115ce2c2477986670f2616fc25a8a3113de1ce46f98c370d6a2b443af82312a2509c607484b70e5222c4032832115063f2ca7180e90182395c5a48b610a5e1e4c57c8a1315221ca439c88fb104630dc138944b26162b2c1d2846515c6226c8cf83e7289109c65b08793186e2d242978af9161a29545098a91087609c40ba48b19ea221249e242219a1e010c03284b701d222c404c845529c623ec4118e570642030449d88b716de2a0c620876b09b208fc3a4921d267a3b24110493b92762c0a458cd0f008612dc458845928263f2a458c0431a1e46ec45880651a1e03a402194e31cae24741d3893b116e01940218d0f16de395c1d3893b0a5e321c27e80e90c662a445b08af916a60f947f5853502ea24cc5c289ab064a17a426f8ef312ab37cc6814535905214d249dcb0d29b21704582878f29162c240c4841e923b019419048b1896e03a47a888490e5e4f1243cc1fb04d902667a888490e5e119c04c47499352423c2eb464384960a0a021c4b701d2019402186132722213c29c8bff27b24f6c32989f902d605cc03688b11439184e37690c521d2118c3a48612808712dc07480650c8621e40219577109e14e45ff93d927b6194c4fc816b02e601b451588b18e6a145a43cc37508be3c749d18bfc8faf213c6054043889e010a3b7c5170d3d010e32180e9258e4e8c03284b70086559478e88fb27ba2a0c90780130022463c4118839132200bc00d939d134a1e4c2df85c1225e30dc6f980bb0ede1ce435a8e9d20be105c1b683cb23ba02fc7fe476f80ca4f743c98a8307be53948638eeb0e1a25b446446ed909e1bb4479474982e2395445880810fb233ea321c0e90c851bb629c8bff27b24f6ca8b88cb057e1f92021cf5110921cbc23188f3013214e47aa8e7700851b764f181f304e51b6e57583a515a91b5e57a83a515bd142e49f8d7d125e142c07f917a8d770d441a9840923a51ad687e8bbf137e16fa323c83f1275190e48191688a5f1384297461388c623ea29ac2530ed51446199810f29dd142e67b8ba701fe27b227ec037006617a451c42b989fa2d7c15c8b4e89fb3e1c8b08ac8896f03a49ea449f802e13a48c0446587520e941d58acb15c60f3c558441f9a6e32ec38682d3116e3ba21f2c6af1d7d0c9635785e301fe1db45c484bb093d0826199839504120e72138c6af12662e144ce86130b7e1bc4138904a863b07e411d429396d64c9a127c851193d03a603286db0dba03a44b0807b001e004401f824f0912009a127c6dd0db603a40088961001e463c36b92f900ca1a847508293063a2a0c9ce824f17fa504a127c09f00ca4f74008800f007e26944c8802f007202d400d86430b7e12d4819851c816b1e4c2df91c12ace17042f385e5179e42fc37e810109c2060c4fe80b5049e3ff218ec0e90db61b740088961001e0c746a4801a863b03a436d86dd231e3a84149809f063a00444b0800f007e00e460b807b0dae019442c942108aa09eca6e87c9077e18c479e431d9182019436d86dd27ba1b5c97c801112c2003c4d28991005e1a84907831d003612dc82f83a521fa179c07f942109fa459218ec0650db61b749ee86d725f200444b0800f134a264401786a10bce1794a108f2122ca417c87e80b581fe138426f810117121e4c7f580b510521daa149c0e90db61b740088961001e49120fec07b091103a60748065004e07f471242118e5e1ec491a41fd80ca009c39786dd0db63972074cfb30dae343c8dd81fd06ea0c947d9831d05de1a8410880e90cce22dc2e085e50bce44fca0186fd160e42fc27081a70252040a074c6a100ca343c18e8fb316560c940fe821110a20e441778b6115222d6c5098a55161a17942f384d909c2137c07780e919ce06b41498ae3159643f41d79049083e1994858876f07ca082a20fca131d56297a108cd0f1f66107a0fecfb30dae343c8dd83251f66019418e8b2b1a1e214417786a108ca07f448683270c86224c2c485e50bce44fc37c8667042107f617781750cce22dc5188b0715ce17042f285e7179e1bf42708101268505d65b08a9116b6284c52a8b0d15f21e4c2f285e71852137c5f280ff0202084450d8cf70b1e142c1a381fd0bca137c3c98c290bce02d40ba450b95f2284c5488ae3074a43f41be8d7d07c6083cabd44659a1e0e9e8c98b48863b343c18e8b651f66517218ecd0f0dae3ecc8dd872f10a21a8418e8f7321d90c76192872f243e019468788511f660bbc36e86db0d42321c2f285e7227e136435a848911564fec9e9823f060a1e2c3f087e90fd614ec32394c5074e107c45b85e701de2d8457c8acb179e04045588465063a2b8a232d13f21fa412488990690e0239b44fe441faa6e2d221d3cc8716062c2458694d915ce53ec55c86bb0df204048dc8de122250c960328d0f1f660c8693f8b1e863b035ca4d4293814242fc04185c3051f12d42eb4265901242340918760844318c40248a768333124424b92a325920bac0cc843684232d6c5a48af909c21be43808bcf020219a44fe41fd8cd2) (ReplayFast.packedGroup 6 0x195c35183448b0f010c5f689030d2a0dcc11693ab11de23b422b845908aa11ec60b93750726068c28a850700da14b42c34bed8926116422a8125172f0ce41b64b87943a010c02383d5027a2a4c0a086190c4a18ac0778407085a105c5c38a5f065e243469d8a6b1a12116403e4b8780861f1452fca5f165e2d241b48b3c94bf27cca454a1d87aa04f430c862b01de28741b9842d082e297a549cf4f0f7e492a52fd5571f2a017a50ec3d501de18ac09e8619170e2e5c103823115262cac9648d3521520ce409281c51d320a7450e8a5e972f22649a98d35040e08c45954b87828204f41ea8047065e1f1453589e303e60e4c964842b1526167c6f4803b132a3864945888e9527088c11882070c3204f431580ef152600ec5cb84c3170e2caa5cbc223152600ec30c813d07aa011c2168d352152226c09281c51d320a7450e935a970f011c3e2859f143a1472549c231040e1864312813d0c5603bc1ea80470672042c69a8b2b0f8a167c50e8a9296571914aab85e700be3c1c9ca921916b92a4e11182310a3a12d46b284c30abe157401d8339016634d4549832f111e0ab4186827295273b94aab85bf1c6e2a3e4f986571679297e30c9375044608b4118862f027a0504312862b07aa011c964806d14a60e4c0d1832f0526297c28e84d7002e049404481c510ae124c4928caf1196080a52fc6190c5616940448a5f149e049252fc3331ee90e4e52982ad091e0e4c1394a538116021c19182ad00fa123a521c3d5008e2604290851f03c6155c515d2c9269201b250ec3d5008e287408684ed09d2044401d8d27182d28761ea8047143a0ab44f181f3145626ac764810b04be305c27389d0935709cc0458087135528ae19c833304e6021c0924a1d89b203bc1978323145612149d58a1d06720cd401f84a909ce215c7d84a2b81de0f540238a1d06720ccc19b91d1024a0d740e281dd092528761ea8d3513db17a4322c6451661274601d81251393088c12d82aa937f010c37288f8935713ec00b8124933b2da465d8b62932b04244bcc1dd13fd25b61d88ff292cf1c9c3d28758868b16fc03186f9096a0d124b0c42d122a23524aac68d2355063e3e383d1031d136e12b897512f224ac03c86ab09b6179248ec899256d22c602187e904023ec4809808b010e4ab23ebc72923661d84119822b207e154c03645d18ba206448738b9924f11dbe4b393008e9304e430246ed87aa27fa363c3e516611aee0d481a706fd191e87e8a008c271c9c3d388aa8087010c3638613194a184c32346b584661d6a323c0430c8e1ad483091c528251ad602186c71a1e3f2c47b4647a39e010a309c90f0085137600993de896f1e9c8cf4465953e30bc56843e7845e30021e9cbeb1da2218a1c2c85511e50c961d2927721fa3fac29783e51b2103a60ee90ee80cb211c89d404380ca010c0748e13004d0266a1b83d28087010c9eb8043096e03a404c87d72721026602184b701d2184a021c0e90132010c1c28a53064a16bc03283e719422e5c3948d2902d21dba1f3c0e9008602641c28a5311e6243479a83250b5e019429c8b9713f2521480c4385813203a43eb43258132010c07485390dda13b48424271866a0db204cc0430b5e12dc07480991a1e543413880c1064a119c08d88f7188618041c284e909fe4cf41cb839d077a122c13781cb03e605948d98762870b046c62184d908ce3cd441c88231f010c960748043096e16bc04c8d0f2a1a09c41c2832508b23cd4060891d07ce4d348428c690a761f340df803b0c9a1b9c32a938f116e2ac48c18ae3040e032c3b1841f896a17121f3c04301d212dc2d780991a1e0194a868271070a1164a718f3510460c9448e872909b213a49aa841f07ce540c3c98768883f53649c74385808601942d78d0f01d22a5c25b80992a1a09c422c94e3064a1c4479a882316de2e1c0d28e5706423ab401b84d9269a4214634955b192e14cc07781bf0c9a195434f817f0342067c9d5838507ce22dc8a68a1316922be45a9918315c60e948bd8bbf09b90f9e9f28b60870b2c0c5848b05161a107c9e543258b5e0a9e088907684e303a425b80430b5e02647a881c509e2310a110c3371be1026600793988087019402180991656212439782210a7239dc3f4835509de1e22110c04301d2019404c8b2b0e5e12dc4584175a8ae16fa04cc0991e3a11540218d0f237603a40218d0f0132213c25b88f3121a3c7423d84770442030421c853900ca05d413887291cee1fa4120835520260a9c80f8fdf1cae1d7c25a95372286353a138c0650086343c04c80e90442213c78e88f308ee11ec48681751cae09c445b893a84e3019493f417581d2030425b884f1e3a10e429c856500ca18cc58f8b5b15f2512c565817516a61ca473b87e904820d54153417596922be45ad8b6107ca1e4c5868a5514262a447f5853502ea24cc5c289ab064a17a41c284df0ece2552110c0e90086343c04c8539109e02243978f0b0c8e39dc3f4942f06aa367c8b9409980ca343c02184b701d20884138809908aa538c47d882323760c840608e5707ce54dc33388b720523be405d8465153e35b456894ff076a3b2a232c3bf021e07744ff8dda87cf2d245868a8316c21e4c35a83e708c91ad6896876b0ed22b2c11f84d90e924872232cae321fa1e4c0d28a5514262a4439c84650caa))) (q (q (ReplayFast.packedGroup 6 0x129c25646e58446239400844ad824a011c1ea809d02a6035c0728929007a28546128e95095a1f1c1909052895b492c53b44a7841216c430142098dca010c3754125824a027402383d502a6035c07288a10bf23c8425684ab1e0a011c1ea809d02a6035c07288a10bf23c8478181dd09ce004c19184ad095242741524125808e0f5404e815301ae039445085f91e4210b468f812500da08b495e938511320ca49df89e30f6609cc09ec30d060a4612092c4c30a3e146c3e2859502134f342ac88da813b0f5404e820902120494216813d0ff234d41b58137053a129c247413d813a04f410487c7064204244a388a1024a04342fc803b09d216c44d5842d0222044c02389ed182e1ba4191891b2a6527b6045857704e6146c95e84c300d926ae216890311b217f446a86cd10e3158434b4125824a129e0848111021a04f410487c706420274450817702260f5402389ab13da21c4191830b054a4af4111806d0076130c29884e9094e12ca438cc1708d213b420b833508060afc163806d0076130c43849ed8222044c08683d50b6200ec11188e5231611a24d5c457182e13b436f89ab150e1fe42d88471256a00ea4d5c6df0bf922861ea80e10ac7078c4c044a7821216c42748111022604f410487c7064202740238899094e127c28d8577182e01f422b92bd0dd21674923412582120444086809d07aa011c092856309d216c428d88a10a9e1cd425948a1813a0f54450898103c628aa450c3d501c204dc0574563a85a00ec11188e5182e13b428d859525920daa092c1090222044c086813d013a0f540238125026e078c2b18c171456130c01d822311c9158e04585630032130c13992bd00d9158ea169262824b042410487c7027a0444190809d07aa011c4c080e1015e130ca34822311ca305c97890ae8213082404e83d5008e0424087810b066604942b180bb01c204dc4d588a1149e27b425a8a4314bf170c7724a4f8b2e167460b8451015d27b602383d5013a0824084810b066604942b180e1026e26ac45080ef0a3613644f68a439c7e11543688bd2935710b42fc93e128d208b414e806d091e130c98984e710e122862b180bb02120ccc092813d04121f1c19080ef14bd158e0848333024a04f410487c70642027407783d5008e260485481cd03d20e4a092c09d07aa039493585db1eea15749344109813a0f540848dcb01ca49ac0ee85db24d204942ae8a4e821304f410487c70642027407783d5008e04246798125039a07a409b83391a6a0e4e1d38a43074e0e4c94c8b2e872717a41b484d9167a27cc8a18f1b0e050c86021802c821308249ba813d013a03bc1ea80470112021c08481c503ba071c4c080bb01c202bc035839309b2140428289e909f612a419085610ac63b5471f89ec8ac7006481f88a1195e1a52190c1c5015e071c9ba871d29aa158c5cc83a7172a27441904393838a02bc05d80ef072651a4261851b0b3a15642ad854f29aa297c21688da8727071405781c70f7e1f1407780190bf226ac1c9851b16d61564a6a8a5f874e2744521cb1106d22c4a4e8ca8f0b810e4e2fc801901de35946a894d5072654f24d5c59d0a36354438e45f984460cdc21693848727101c20b8a5e841304f404e83d5008e0e4c0448111021e07749258dcb0412006453f4209813a0f541c981dd13020384088813d021e011c0449267037e0714a34820923a2147c1af822d06ce27a4254806d0ab60ffc38b4393827a027407783d5008e0e4c4c08a43152607a42fc8c1709da3f44273858313a2005419c810b1a6a47441398207055a0cbc246847911f22caa2fcc09d148604f41ea80470646278c156822304be26ac08684e90bf217ec64b4393827a02741ea804701ca035c0708137072651a4104851f09ce13a460b81250646424a1c9c0190446407c692801113a213b453b4209a8d2130c964806d06520e4a09ec09d07aa011c3d98dc917ea04f460b84ef1486148428f80e501ae51a42bc84c71e6e337c66b8124827b1ecc1ea80471b92027408481c503ba02044c084eb01c2148428f8557015f4b243a2806c813b0f54023862b027a189430c82090f6637242c3809d01122e1c203842d082e4b240578bec813b011c1ea82090f662fd404e813d02821864312862b0c5e305c2778bfd2592310c1b982870f0a22647ba4c43a5921ecc5fa8c1709de161c6af8125002e0ce469a84d7093214742cc892497fb08243d98047015e28725fac26106460ab25f6c0ef0212020497584eb26b614742da859f14bd2e1e09e82090f660f540238dc902820dcc5298c170212071404092eb091e13ac1438784943b13bc059c5950a3902be09e82090b0e02743d983d5008e37240a086190c4a18ac31784c30abe157401d8339132a042c05980af1a6a0db46b287b3080e105c50e82ad04c211a424b8925260e3f2250ec0ef065e194452f45878b0e50c204ec2090f6604f41ea809d06e6278c23684851b8d161e2688e62813b08243d983d5008e372404e8323050e161a04ec7b3055a098404e8459038e3d4204ed2e30139161e9398c1702120204975922e8413050430c813d07aa28745c383730b0e113c717848f17ea4dd40df82870411161e50e83d50c5604f431286190282011c5c38bed12060dcc0218587091e0a747b788ec91df1a8c05a48ed963e2cbc5a48b3d068b) (ReplayFast.packedGroup 6 0x4f42878507029628ac03680d7028e08b495e85f9015e5324a63414b885a0f540a58d3527560ce479086dd0aa645c20a5c42d07aa035c0a385f91e42052c191848f061e0c1c39a91848297035c2fc8f21028e0c8421683d508de09cc0a584ad0dc6080c671836b054a05ec44c889b039611ec7f84203895a022442b806b053a123c2268b990a62080a0a5c0d70bf23c840a3842d07aa004c29486dd02960a74322848e8dbb226444d84b28c8b02ec21683d5053a0d7c24c890308d2075c1c3898488df4f841468c50827b0c2c45081250c4a0f54023813d06520c8c03683cf01ae17e479083a7098637a428e84ab08de2272256c90308b2124a237c33306be47421e7c42d013a0f540238d3513fe4eac19c81dd01663c8209ec30b11420f5402382ad079e42a469a84a7113204f21e7c8a113c608b4036822307aa011c156830b085a049406b8147286a294c1e780b2874f10b42ac855b11b50e4e06b8f2086f710b445081250c4a18ac1ea832f0f8a3524674952923f2156434b430b824a18bc30c88a10c4a18ac04e83d506f602ec4ff81cd03ba0c2c19c864507260cbc535846f06d90e4e1bd80bb07aa0274092862f0c56189430c88a1008e2a4c4ff81cd03ba0c2c3228393040e2dbc1d38b53163e2d2447680430e824e6c2de86fc874f0dec05d830b067202741d380430b6e02e40b98f94874f0f541bd80bb024a18bc315809d0c4a186445089ff039a0774185864506720e9c4f984ad0dfa05e43508fd7089e105c656913711ee1234253464586720c841d3861313e612b437e81790d423f5c227841711f644dc427800e861702741ea837b017627fc0e681250c4a18bc30c862b06160c8480e83a7095a184e58f8b2f167a195c68b44ad93e61bf47eb88b518e63daa185c09d07aa0dec05d89ff03ba22845158047152604943178393040e088c18582ad065e0c8c5b780b3142a272c04290c70e7d02ce26180b300250c2e04e83d506f602ec4ff81dd114228ac023803d09860c2c03e80b389ce02ca185c1250c5e18ac04e83d506f602ec4ff81dd07260a1c237830b114228ac6378491094e2494186859f100a223a185c1250c3218ac04e8ce7094e022c186830b041223ea237c37b01760e4c1438207013a0f544ff81dd114228ac0238a93024a189431786190c56105c237848718de129c045830d0412266c47c8ee52812395c49d88bb133a2d521c9c09d07aa27fc1b9848313c50dee04e83d5008e0e4c0e6814d01ae0dec11887bf2496407c155833325e600f21bdc09d008e0f541c981cd029a035c09286250c3218ac25684d90c261914772955718aa17048fa86670de62d4c5b494c100be0dec670464591420f5419787c514d60cac4f180192869184e09286250c56010c1d3861313a22c7a309c3a713a2075c93f44ad8726049431286190c5612b402183a713a22c440318b12895b1864312862b1dca1914aab85c10de617921c9c1250c321894315839309b212b40218ee50c8a555c2e085e50cce4e6a1e7c2870dca09ca1c9c8a107aa011c3da839311ca035c30987bf079d184e09288e5028e035c45087b50726022c30c86250c5618bc04e83d5008e184c36e82ad094e278c0f98ce706ce0cac4928da491cb22843da83930116049430c86250c5618bc04e83d5008e2a4c4ff86130dba129c637833308de0db2450c09d07aa03840f189fe8f6b02741ea80470f6a1efc925833308a61d3490b47b5813a011c1ea81dd029a021c09286190c4a18ac31786130dba278c25383670dcb114c74c46dd8c260c4c19784ad16de010c772955718aa170c25a85c10a3a47d43338589298221aa253c3d5008e1b741564393824a1864312862b0c5e0f54023839301ae003c5498a2b0646129c309c3210959129e0078209055a01f45338305094e167c447855f0a39129e2568293258e50bc3f24393824a18bc253839300860c84a36809d008e0f540a6832314a60d9c4f14393824a1864312862b09590cae1ea804706560e4c03644a7808e0f5437281250c3218943158147152628ac25384ad874e12b44e88fe4894f18ac30c82090c4a18bc023804306420e4ca36829321a64f4c261864b0ab214721c9c3d5008e0cbc2cf8a6b0a3a130c01e4125813a0f5402381531a3e228478180bb01ca035c0e681dd024a129c47286e5135627b4309839300861ed41908a428c2727b4472809d1e06077402383d502a603943d9861317ea004c53b4a43a4ce147c79e8557065601b24f6c09d008e0f540a980d7094e3c0c0ee88e50dca26ac09281cd01ca02ec4508d1f007e13ac25584a90726010c3da83210c962db493349ab8c0a13a4a7b48e5894e027469089ab024a011c1ea809d02a6039405d88a11a3e239402187b5064227b4194806d0b2a148c25a8a5e93db26ac04e80471a3e0f540a980e500861ed419080d711420ab44f181f3007a08c411693d909ce3cdc9ad806c9357228402387b309de14842ca806d125308b419489e291cb049404e8f03039a011c1ea815301ca02ec68f8392879f492ca278333079d0e4e1c983a7095a27445888b130bc6018a253c125013a3c0c0e6804707aa054c07280bb1a3e1a842538fd10f661f1c19083a7095b274437e89f3163d129e04e8f0303ba011c1ea815301ae347c10486e525c2011c1ea809d1e0607743728d1f0412)) (q (ReplayFast.packedGroup 6 0x483c0218a7b231e0044009800f007e305c62492f92302306c3509287144d327e60b807b04f6483c0218a7b18b2463c0088013001e00fc3df88ef23ba07ac624806925f250c482f8c1b2046289a477c765182e01ec13d920f008629ec62c918f087e43140098011001e26944c8802f013a129c8488a07065e289c97c801b0cae23ba64bc5a30f8a148262ccc5917a64c623e5c43f218a0044009800f007e01ec3c587990f2645943e5809e97a7010c53d80130022003c45a8bd299133c8462dc8b5150531660098011001e22cc5e94c43865e1f147864bfd8f4e1f2e39387848553004c008800f007201ec15682a9073e0f241ea820720be383c8ee45139776144a35fc489013d10fe35f918f17fa310c3e58c890f76027ca2c905f0022003c009843f0036272c4f69191043232ec5e94c4397fa1afc8c78921114e4c645fe86bf231e2484008800f002610fc00d8c1522c60f5c1e09191241e1e2c7028e0b013d2ff635f8629231d1afe62186bf0f96027a35fcbfd25f2310c0218a7b0d461bbc21f80110026003c01f8039182e01ec3b286bf1e7a18bc8ee8bcf144609eca3b46bf97fa4be43b28c43008629ec3518c170f8e1afc31791dd28ee2f3c90746bf8026004400787bb1886010c377843f1bce285447e86bf1fee400c6a846bf807e00e435f851b101e3ada621c00f0022004c62c8c43013d31663d7913498872ff498c86ef04121d940098011001e22cc45c88bb142a27044e380270b5219fc9c192c497fb185c009800f00223ea42d78a7b1886289c01f8c170c0a2ff4366918f0cae24247fd8cd123ba35b482f4bfd8026003c0088fa90b5e29ec3e1c8b9263110fe21f8ebd25f110fe21f804314f64fc490780110026003c01f803917fa22bc8c78c4923b910fe3e0807b0026004400780390f8610fc613905e8f871f0c62c443f887e31542f88a7b0022004c0078a27007e00e45fe88af231e408c8ee4c558c4611b221fc0110026003c4e3803f20fe4fc49079319087e46441d08bd5013d310e3068c4297fb18a45fe4c438b4e3ea25fec7c1234d2fb603382bf23092f4e4518a14972f16bc64b4b8791e623d43688e6696ef1844278860496db2c843338b6896570ccc90b4a938bf6071c4554a8f8192170253fc603129204443744a5f8e4e473480d4a4f8aba0dc4a1b85d30d2d290e05d80e51f3127ce6e685d8878b0f1415149ed924218a463849ab98ee068439a855d09464514036499d9966381a4cac04315da2ce441c8390930b29e40218a9492f31ab4351893b95f6010c576492991722bea476c61f22ad23962be82029143519c57c47b5906e22323bdcf7f16451d463d48c268e371b3438d446fa53a11bc1ff46e596122c145178b068c8b4fa403645f98bae36fca98452b91aa235c4088ed68a531fbc93d451391ae204476a44ad84c63092237c3431f1d11b648f8cc6879f1974a9343a790c61da42c6849d09c50dee39f886503de0b3413b9304865727cc59e8b490cae2c7a149c8d511a6109476a423b95fe2b9c568852b153d080e0e38208820724cc4d385e70bca040c00184e481674f249dc403d808e0f545fa80b30c4a1864315803c8167148428984eb25f900f6397809d0166011c1ea8bf5024a01ec0e281dd029a02ec0e081c908b210e40578203007a067c2758f8905261474411864f096a3f5c47485c31641080e07680ad1bdd049615682ab065208ea059c7270166116498d40b3a7920c2c02383d517ea02cc938844d040502ce9e4830b008e052c09283d517ea0cac28e84b509a201b401e82ad08da080c616844d03ae2a0c8a1918e807b01ec059803c86570c2c1ea80470efa2fec156844d0652080a185c72719be2ddc2298bfa8407011c0a583d517ea11a40ee81c5029a020406a806d09a246cc4b34125815e011c1ea8bf5013a11ec23e82ad13c601ec28981c5089a1164317862b0c4a05341208925024a08ec393813d016650d40a5c4eb098e147209ec06d19323bfa092c067045e03b487f851d0ef61df48c240af808e0f545fa832f26be278c03d81dd015e0ba416d82e70ea2144c698877d0a0651e2057c047013a0cbc1ea935f13c6097405781dd00da08ec059943509d6131c28e812501d212640e2819d02990496442896681670f5406a8994815f01a4035859f0476134467c91bd0a3902761ea8047013a228405787b317ea372409e806d01660cbc9af89e3024a01ec0ee814d01ae0cac2759434824b167c50e88410abe223a059c1250c4a228409e806d013a02bc02383d50f662fd431580b30672035c4ca800f0b0e27fc2778a1d0526157c0a582ad0406105c1aa87e5008e02bc3d983d517ea02cc06b89951096003a101c3d50166035c5cb414b89060db2059c14b114204f403680af07aa011c3d98dc917ea080c50e80b309d60c2a101c4c3010a0c2a059c14b114204f403680af07aa011c3d98dc917ea027450e830b0166080c4bc430b810228545fc80431d2d080e0928147114204f40368047015e1ecc28e855b0c4a18ac731829302960f545fa862f0e6202cc3c2820306ce0a1c247849908b22492101c13d015e0f5402387b31b92338c81f414b914204f403680af07aa011c3d98dc917ea0e9c1e780d71e4213ac261851c827b02bc3d98928815f228409286190c4a18ac317809d07aa011c185842d06f6) (q (ReplayFast.packedGroup 6 0x286606f85ad0bb9020e50c80818102020a50cc0850b561cc444e464587923f1c9648644810b1ecc50c4083810a020c0004a1994320cdc44d80df0e5e4e0426284eb2abe289e3e6877e94331cbc3d98a27246a28649268a22944f226c2d685ab2952088c9c04a238792468ca188f75104220dc8fb4a198792468c02d8ed71a6a4eac44d83391f6a3eaa4e3c1a30382123a4d2c7ad106e1cbc4c8823f138e2bec5b389a5015e427c5598f6d1661201641b872f100a223c2a787de942b05943284a07a546113424a49cb83d218ac78149c784c6270e3d689909087210c42080009383246c6298492934b13bc7d749918e5e30ea4bbc72f1f6d241e4598b6691df242461e48e385b20cc2470c3b9205520ce30e90b2905f18ac0238c968ffb07cc13647cba4da49a23e1c0430f861f843ef901300d63d1a3e1c043101620347a390130fd11d9e37086df00591afe01980350d1f0e04516462d87aa32c22e5c7bf19dd144e8e2890720c2329c00044dd8e52202446987590aba3452233c4670001120e46b868f1ad511e61e68c4e85af0b5c47443bb87760db204cc91501310b5e45c882516710aa65f187588133108c46b82a90132010c33f85f08553108c46b8039066a00546b58067033e2e8204cc42311aa235c2b08039066a396c16f8ed700da02640cf81f5174107f619a8423254e496204fc60d09e21ebc6d4803f9fa23cf201cc423185900464849061150e48b421f400f88662352000c00126320044009800f007e00b40fe809e80034dfc0098011001e2864007801300223c8482f8001232200e44e58219087e43143ce83af118226944c883df02490a4e1a9834f03120b5c9054125869e1cfc3a0835303120b5c75d4039801e00b404f872f0002004c0088f2120be237c01c8c17146e43644e3841d1b0e30b432a88b9138218b433f868508ee11f451380ed029a35b48ee402faace16fa016c02d263200048c8843f218a1e5c0098011001e00bc50a8f2120be0ebc092920f1c16238c5ea4125801e0044009802d263222e44e0802f142a04944e3841d0552551a092c02d11764c62017ce97005b010c53d8c5b00260044007802d139610fc8628001232200bc82f83af04323cec1a787eb080e2f22017c0130022003c790402d80260044007802d142a3c840088013001e00bc513804314f600045e9918f0cae16fc25a802d142a202439481170ec214f40358234822f20243949100805f4abc541802d8086379a00dc5130525000608b9319001e004c00880011e424dfa000c43f218a004c008800f20be00041d2802f1445000608b93190026004400788bb138e000420e937e8003004c007801118b2463c08b931908f200bc90780011176271c4e0801b005a1cbc092906d25f1049603d8c24805b10fc08b9319005e483c0098011001e00b42418bd7116623a497c8a150d4216bca8b832927060492241c1172632004c008800f087222cc50a82a90ffa22642e5816b11dd0aa64078d10824b0aa4513401b822e4c64009800f002211e44e080130022003c459801b1429000682f802f241e003c00880130072305c03d91dd00020f54203834f06a2081c05d82a509060532017c1172632004c008800f299a112450c40018022004c0078a07142a1afc8ee83d520be11e44e0843f022e4c6401c807b000222ec4e383fd0f962ef46c387c3024900060078011002611e44e08c59231e045c98c843900021acc474801b9a92006a000c1170872003c008801308f2270462c918f2632000447486a10d5a2e5c97c4001822e4c6421f837d23ba0f540078011002611e44e089a5007200bc03d88e11916137403c8001138617943b38c151065137608b931900260044007803900f620bc415809f26be1372000cc8b06fa0dfc13a8ff512960004051897706a6095c1038765005a0aaa503c1171d2d1f2e19482db05491afe8ee83d5001e004400984791382045c98c88990f963d6435f816b1166004c008800f142a23be31692908f9710fc08b93190026004400788b3142a3eac8008a2708f60aa43e1c7b306411afe8ee83d5001e004400984791382045c98c8f5926fe172e200889b113218b478788da88f3045c3e1401b982a006a08bcc59231e10fc86280110026003c01f8039182e01ec021827b14f6483c23c878b0f9613741978117055a027c1e483d50f1e417c8ee91652046289c269851f0c16312497c447980f60044009800f007e1afc60b807b04f6483c0218c59087e43140088013001e00fc01c8a0708f2322404e83d503c623bc82f80bb028e03b41d2835306a2172c10384070a3e146c15287c5279a123446a8bf89913226c60b807b04f6483c0218a7b18b2463c0098011001e47740f58c4900d2065c6e68f75144e408c82f4a07982e01ec13d920f008629ec62c918f0022004c007803f140e477462492f91836289c8118c8920bd281e60b804314f631648c780130022003c01c8f0307aa053431280bb1fc6289a23ccc1700f609ec907804314f631648c7843f218a004c008800f134a00e44c881cd194a477404e83d520be0e9447780bb028e0d4c7d4820725f20824152806306d2307c23c848d09be2f946d188f891df004c008800f013a417c60b807b04f6483c62c918f087e43144d28991005e327c4e5909111de281c51387c525f20c9429a801a994b) (ReplayFast.packedGroup 6 0x2ae419d8e5d15961074519816b02e64b045de8b991cc73d84659947a9cbb18841cf8fdf156a0ec454c8e531bbb384c6ee811320561fec96a889b067a3d642748e258c322de26eecabf1bba0cec55c90d91c4a22d45654e259c26240c73088f50b0a08240ee8e249bbb2b0455f8abd1c2622d45658e5d21b22ae420e8ddc9cbb240c7308ec91cb7363447a4ddd957e1a8c51982d9039a407437e80b70152195432b8ddd1575188655a839f1fbe0ec4310891b1596243c7134e398c561c7216cc33b091e38e416c83fc9c730cec19882fd07f9188654c81e90c42384c712c4970926384c1718ec725b6389447a8acc9c4b384c45d955d1571384e22a8449159a370645d8ab88c432a640f48e131c4a38e43108687065a126424b8c7708a600042cd8dc10e4538e654c81e91c4a37f45658e3900d6019c34e8e538086389a71ccdfd15963de471bc8b5157d37f66fe8ed49c6322dc55c4e2791662b32712c62b03d247ca6fec42f1bf9384e19393609c0f1b4c69c430388aa39848e288f50da20c0c0004391872220fc42282031bb538160f4862b0e490996344951a80732024394904d04ca00e26fbc43500ce20246c3904d286e360e19b8d829bdf1bf4a1186f89ab710b448d88dc90e3235c43888d492c324542168ff712c235ac4088d5a9bd32a1c5458eb90001353e56a8fe70d5a010c5724d4d9a9a353a6f3c03f1e7a17f4302808923910e2e265806c8553042c1c582a90101378e0e482089bc30f348f74dcb8e5a08d26e4ccaf1c2d36fe19b83390101293e3db908c8faf03841dc836c8073293c46d40098072202467a8c2d001206843eb40db81b602026dec81f0d691b4e36886d29b73375c9614d91aa920db26c6c5850411360e19a8339207e128c0404d5f8926126418083309ab7067c7ff4d4f8e52202461688d3034201b4173911c9a9b203c4698d2f97e2157408b46d38da60002694d16b1f7208041a1c3430101349e2c081c7000134964d28b5c9a43188c6154d159b5e15fc3f040d3826604d405180d29a2320ec41e80009a1f1c5c3b0496d995e37622dcc0cb0fe2170c06583b10b721cec4b68357031a47624c7c78d104e263c431492b925612e45d54d098f22382a681c335080533ee34a81a299bf1f842bf87e696e3212c5b84cc7912e16c42d78cb18fc21fa42aa853c995f16cc2d88080994f17942f486a31efd329644d8477079a12041ec90e707fd327e1de8cac992f225c8d783630bb215742ed4c9388b63532644c62707b222b263ac9d92a6249b491f4c63889a4e8a627c3d9189d317e32b8b3e98b70f5c62f495597264b2a1bdc78d25b21fc41bd448399ea25542414bcb9796481a62cc6e10001305e4278000982b099c34a83d7083a3cbc48a856125ae11242278c1515da305c63a8f3f164630ee5e78aa4982b099c34a89151e5e158420e92d7089e0f5c60a8c1798ea3f5a60acc17024e099c32a8695013224546498f2f0ac2107496b8439089e0f5c34b819b09320cbc60a82d7126e2b9260bc2670d2a24547978561083a4b5c2278c1711722aca60bc2670d2a245479f4c15966e22e45ae4699a546245434c40dd81ba02025fcc5d50bb2133c87392a307fd2ee64d48bb901012f8e266875e924f1c9c6a5875b0abe49220f5c92703d52e862da8c62972f0b1caac402d88b2115c0164a938b5a16ac0408897014f134c0534a278c062a4c2fe4a23800209b494f49df8e4e1e9421545f185d208da215d18d1155084644d91ca81072e5c59a405d813a1ec4215928500ba020c075c72f0aaa3d1c5134083813a10ac942872f010608442af80eb11360ce4aaf808081d7202c0358069250a1cbc5d080eb015a39ea108c09d08564a14108816501060f2451185f106d6465417488208be30ce404080eb00ce20842638e6280bb1ec463e890904221cbc0b280830be2505c73d889d0102017429d90f50ac24bbc511442b8f620274397816501060f2421592c918ee105c2aa8be313be22742db9523282d2f8e3d88c7d121242ba5eac6dd06d52f4e22683fc9793212c50cc84d0001271e3bf828d0f110c1e80983070537113400041c180d2019c21580e126d620820b2c3c9085a05941af880f173220440f180e1248e0dcc9d590a9066a0ce404089c71206232c0d1829b091e4a340e0846902fa14ec9b4429b86460a7414d805d037e05324e3c49909260c8c14e829b24020172389d32b0f122a0c03e4393853a12621afc8990e621ccc1c98d3482cb3f143d98164832f16dc2da808082cb0594465842d07921cbc5cc89c701b6065c1b5889d044616c438941979732232c4e3819701b61cbc91a88091232240c50c842d07921fac44d8337066a0d7c389932b1e0201743bf8a83091e0c4ca0088231fda3f745b1879910c92e5e3cc8b389507072473849c78e5e48d45cc842d07920dcc1b693ab066a0ce4389932b00ba1e140ec8287138d0596465891b120610b41e4872f173248d4541836d275642a419a83390e2601740ec81a302ca2e5a541c9031196246c1e48a8311360cd4199835f1e022e5e7eb8fdd297d0176397800100ba471a541cb9901b61cbc407891b010628643188919085a0f241b5889d04461c4c25284ab0efe1e14425828b0b4a148a50cc7b1010b245463e4083810a19142af85611432020c12e82230e6608143e787b30f01))))) (q (q (q (ReplayFast.packedGroup 6 0x7ec0404be3877e082410189e5265a3b240a6828b052e2f8c99e424f8116021c104824e8c270efc5a48127165e2d6c59e8a55163e27448578c1f06d2184c05d845501de069c4fe89ff05de376a080c809165e1bac59e8b5b148e2d9440091b30fd633ec315810083cb243c690410181de07945b08a9114aa272c5658deb02a20e7c1df8af90202092c51d837d1c0f22f464e4deb96c21e4c0cf88b916d2243c70285890b2e21b401683131e5133ee3158cfa9a432a2c7034cfba36607944048b2f0dd62cf467d88b90bce2da4350890f1c7e1c7c2cb8c77005a124a67dc39f077e0f5457c911f15952dfe0238b7e948f1bac4048a4708d5303e7958b1e97672cf45a486a3165d291e1eb8deb215d22c645d8b0088d72024375846b215d122e3dd8a47114e122c240892119f520363dd862309a6348489185a7009246b2235c7bb08d613ee48488a688d72ecc2898f010dd62034405880910021ca43dd862f0c2e012448490611f3a0cc46078dd7116211ac47a884f279a3c6425a902f0a3a006427d4f19865616fc7b78b1e9baf242483088f311ee213c22c843e9163418483180011b1a25242be8dd711622272607c909181e384c95190631b192ece484814e82432ecc0904f0f8caa177a782c6230bb53c063dd83cd1f3a3bfe40486eb215d3b8e4128e0a86031264180849296db2db45a54d69813a2982694d0f921e6020265cc3d71ad131b691a87f6920f010ca1546eb808620240c6942a82d305a404045b7924200aa0c6c18d1e0a099a0c6c5b7031a1b2436291b302d620347bc80010dd614ec40592a31a511bae78693d30ca10636021818d120e3c140c680431012200477f85b72366202c3f587291dc63c3c02186eb1e0222cc9f546eb82d605fca7a8407172e010c78c81c918da273c37580010b5e32e46944c6d8392101c35080430caa3c6c7dc8001194231b278dc6390caa1a84021834307ea31b43f4830f29413c6620386a1008610041ff82c50faa226c1a1865129421954636c8b318da13f4a018b6316962bec59886c7016a2f3c0ea4f0f916623245b6892c9dc7010c7714f0d9caa4c5c5ff4f05a36605ac4068f04831b3bfc40488010b6e46cc0b5880d10162d845a48b65031a2c7c782c5a924da194429d8ef9868627da0c6ca5500862da45718a130d4205fc77c8f0115f20e947988f050caa19945488a1307be05fc0c682d3241506365718af9074a460c1a980bb03193c1637e86f90d76163488982d321e227f2780c16b29e93be6350816b1df253d457c4ef994aa010c5b4817f074a21d455883511e6202ec0c686550dfa1be435d858d13f916de8d9816b101616dc9518b968b6f46cc0b58ba1068620344048bb91df2020463b819f0b6e48da77fd1b302d6203440591af1e022e5c3ea8eff0ca62e842db80809dff46cc0b5880b235e2e5c19a8fb91cb23bfc0004f018e5255b4a964eff866a4f644fb4ef997724f6429c8653032a05cc0368a1101010d0e1a083429dd30f2c9274e3983d238e23fbc7f700013b9e073929083fb067c76b867f01be0b6c0fe4ee5885a33d446a819f17313b462b084930922066c172806c9d9710b40b288d492cb23642b088d48883110464588e883ab17942df86fd0df247040ea856712ca267c2724ebb8dfa195494841ff91320e640ff925485530aa492a4eb981c242a2180c30125d135e607288d907964aec8d18ed69a330394854418d83c649020c2c185031a1bf25fdc0e30d021762482cb61116a3f3c0218b388ff7189c456452b87421e4481e4007800e35e2212c52b084a2eec76b88d28e27113c249410d821a4baa30dc3c70226186c44d8d19195d186e1e3861b20722de427c87fb03921c4c44c89048ff71fec75c47138c362de427c9039039224145fd833d067e1c4a75cd32b0bf63b7a758c1c926353ab63068cca92f32bbc4bc8aea9cbb397466b4eab91320ce619b83389d53126424881bb1e313a8627b8f889d3b118c0004e97a52e3b5c40f92389d0b1b344794e8196962c8459f90231565331e0fd8cc69c5b1b7c7164e7b91d639d665792b3198d39c64278851000116ce2d985b1112e17d437088eb2989317e62f8b209cdf09746124e6796022bf454f902315a10ce6199833926564782346c68d18a52796000810f08a6376a23fc1c725a1119e32a8ff680cb1f04401847e8017480c005806508cd02e605c80808017002c36989e488cb2b9c2328afc822b116424a403b822a00ea488d3e715c911fe48888d311aa314c48888a908fe54fa731c30d05fe223272ec6170f5e13c48878585144d384e4848bc688470cd42118c23080602a40c881fc9bbb23dc22c80008f6f07a449184988ee30ccc74a81131d924092310c7b72ae10e460328e06848b33047328ce88217188455a83b115320e947ef839f1bba042c55c90d9121a11541228abd00ca1dcc742424588aa178445b8acb1cc2002c1c8410b8c422b047ef8449073e2ad41d88a99067640ac55e810b157e1dc496a410b8c422ad41d88a991fbe0e7c02190d915720cec224824502160e5a122c62100863f7c55a90d9157211246ee8e13048a4c8c0b58e191cc509163108043159a436455c841d0489389e44784851115384e310804321b22ae47ef8ddd1c26389c5654e13923248c26eec621156a0ec454c8fdf073e384c6ee804321b2) (ReplayFast.packedGroup 6 0x2bf440687a9184e558a64ad2b118c1186e52b880c8c1b071408f423b84762484406802b0477376c57e880d192a2c243a8861b1a52183411d4d29992a2c2463dc80d0f5231ea11dc80d0f52189c11d89908c372c0c64a8b0900ca2c3432d8b01101a1d443d48ddb15fa1954694860d0c36441477d826b132134a64068c951612376c57e8e210caa2c0c0328b0d0cb634a45804e218e5e2032694c5a90f5234a26ffc6271905325664a8b0d08cf24542334c959bfe2c0c6ed8afd0cb62c042d48ab910b2376c57e8655101a188c52d91070baa0f345828c95096a2b443cd90509c0f25247034d299a5226a429d918d1c0f43d41044dff9bb62bf440683d714b508ee11f823a9bf307cc11a4ddb8b76376c37786571bf253626f5cdbf1139376e58185b7101931c62789424901b31c48238deb101a009c5818ddb079a399a6edc80d18e21eec0138b011f3a376a6f5d12318e1372e26993cd0b4a33bc3b1806b1b9520366f5880d18e137ae1eb8a4b18e1359e395808098e337ac6b3862318e24abc5864df99eee2c026f5cf93161a4ac46b34ddb91722c3a6b3c027160237ac6ed4c7192123344638846d1acd37ae4518b0312c22b446f58a9f189f18bc6274deb95fa009c8118b009bb722d45864d2383d20efc24b4cfb91463186586942b00863dba5fdc54d1fd1174645d93b70ba2228c58145d19fba4edc33f85a911762c244f78a6d11661bbc5fd8cfb2436462405d94830a662dac2e88d630d4234843f586eb17323184582817f1de21e6439f8ad11c420d4410d84152ace47ea690c67f278133ee33f8b09096a3184a564c93899e314a630c7eb0dd62c1460fc7990e792fee7ee93b70cfe428433f85a901c6520c5f7cb99298515c62b882f519ed2f8e6df8370971b14c481f4615995e3a5430a825f22a92e1e19785a30f8a37fa2e4c5c9045603b2537c6cf02222dda523cbab22f62e12338c671151d2746134803a86171e9c1858e829367240469049b18da623da495c73f0e7a084c495499d95e21e6457a49778e621ccca3449638d4239a230ac61520712386a908a6e86f7015c1bd48338f1a4df23ebc5bb13a11f2e02189b28ba319fc2e8477380862672386c7990e19152e021854a8ebf010ca5e469981be524a345c667119118f66df945a8c270dd43b9405d8ea2017224fc5b1093d178e19e8d228b8f1e3496c45ad8b522fea2c8c3330fad151641b89768a831a64a2345358b521f2a1d3c78d0a690d6e2da8b8c867f0cec64942f3866623820edc8491bf1070631e819682fb318406f40ed8b5605f206fc33d01d9020606f808082cf059c040416d82da020208cc1190101035606a808081b3036404040d781ae02020b9c173010102de05b8080815b02b4040417d8b5a0202054c0a9010103b619f8080814302840404017802e03b20bbc01702ed05ee00b817c802b00540bd415f802a05da08ec0150239047e00a811e820313b430c86048083010408091b30b4e182c2698f7a820320044048a4716ca01042f08b6116b61bac59e8a9114aa46cc0bf880b0fd62c7c0808b49065642bc0e0843902be3bcc35086fd0352381a0afc7930b7e2a4452a8a1310c621942c682f303b61bf40d489fd2226057c18b8aca83b7219417988630b1a1aa44a58c21074d0706404880116c22d943c98b1f16921bac1958b3d14aa284c8d9817f10161fac0e081cd03c61bf455886a10d52057c56581db10ca0c5c83441c190121bac59e8b65169220045b0879314aa284c8d9817f10161fac0e08d6d02be2b8c565835b10ca0c5c18a90690d5237ba1adc8090dd62cf4394882303b61b8436f8e75117a39f458641db96ca3bcc22a944b15f107062e080bb156218648218af903822b8c68080ef28963c0c56541c18382512c565410190120104375810102df243c857415f9ada170457180bb286104068579187150e3f2a020c10110122cbc5238b6500822ac43758b3d10022d845ad91b311722da40af8af907562f3c350890f03b628ec0b78acb0d162a4c41941db904653cc47c416f83ce1e4c3f588631476162456587210caa31dc0cf936b2931057e40486eb167a2cbc45c8b690202057c2f386a103b5057e4048b2f00822ac407980f7148e2d943758b3d16b6307c08086ef10022d843c98a9114aa46cc0bf87eb11722da40b7886306b61da42f1815e86b70bbc13dc6d303b5057e5c2893312c626c40af416f9046243c5c3415f8b2215042a28635117a057a080c8090dd62ecc5a48801148e2cbc5b2804115622cf45b08b5b0f262a4450987eb0e5242bc0318369179e136407780f701e62be46738455049e2b8c8118b1f02022b2c0b7839d04de07b450d83151c8505be19d88bd16190406269845519ce0ef454987bf04f6327c71583970ebe0cfc7ac828b17de12ca020c809165e20045b08a4716ca2d6c3758b3d236604045a48bb306b6078c0b78b2f16b62a445098063183e0da426f80ef17ca01020b7cb49152229545098b1f065602d2020c79301c61894269816f236e05442ef8acb00820e7c32a8a3b0506217c37c435b90122be44048101165e1bac59e91b302fe078c1df861301c60d6c5b48f6301de18940a8435b81c6078c22a824f06b64bb4000810f1d92072c44d933d032a171a1adc24f08aa0efc3948be3109e16042be835b0fd2442444e83950b5a)) (q (ReplayFast.packedGroup 6 0x1cdc7378b5c9a2b1d6425a93929953112ca5d85332a89320649881ab217108a6114854a98eb2d546408c7516d1329672c81ca994743d4104864a990332042698b6c990312d4269847498eb22d459f8c3d0e521bac3ac4c3d8f4a0c82606c6eb2ad5297e39580d694b7139481384be942b1efc26e49d18f662d72493c5bd06a1244610c8e9d2415229e0cb81a1033a285429d80b88a073934a73839689ff19d40b886c91ac5122e56680c1161e2b949fc83af181911ae06c85da87db006439b857e87770b9c0ce806c871342bc046c267285500ae1c4808d004e099c015823a811b02341c4c7290f760f3480f838908d61d6c3ac823309a2131c6c192c907da01b21c4c7bb079a407c19c8c810712297c27584ff1952259a1c4c7bb06720f344938233071e32041c4896713a2140c9e6884b20350e263dd83cd203e134426392c900da036c1dd408d8e521eec63a8a57071230f41e08a5b12423dfc6568911011a202ca7a438994ae1ca41c487bb18f600ac11d89111b7246cc8178a5f098e13fc77c8167114e3204652848a805743647ac802a98eb1eec235891094b739742788db5195d244639489109227167426885229223244c3ad43898f760e244888729211a2024489ca3f0eb234543f34911871241ac48943898f7602641c480990f7611e2314ccaf113911e6394908d10121c5c3ac8daf09a2131c04582410afd030606087bb08f2245426e44798c52030423c8f4116421ca43dd89110eb22db46fa49119dfe030223cc0c108f236ac572447980ca18a423688af0c462acc5908b6d1ad90cfe19f845d0001030648880c125622da2060c0c115ca2444311846d16c611e45ae8acd1b022d52488c0c108f22c84013862914b62da45a58c5f189e244252dc027212925861a1889c88f31ebc23c8c4f191218f67a48b6888f303045728ab30c5211e49588f771d0111e656680c115ca0eb45aa8b691e8608ec23c862314b6401c23b84811ec203b439787af0f52478444e84eb068511e61339094818303046f083cd16d2296c7a44339866635cc6df40c192c22b345aa80c10c2e11e475e83cd16ba1e4485383390b5e3e6c3b6876b09b2208c3018c750c792586060861708f22da45ae8acd049636b2060c0c112c2328a6d6cafb1b5a4252651cb691f2a53a47a440c18c522acc6518afb1f1e188c59883cd08f222b45b490950b523e6c5e786a10182220420b8f2d0be2152a7c7cb31004e33467eb8bce99472cc43148b4b19a2328c0778dad06d22cfa6d6cf8f004d33461e6845319a23a347c94cd186660f341cc9255114a07cc3118dad08e233427c9c11f0c793e3e2d493ee9f0f16ac2ec85d501c62e647d14f818ee639fc9364f499e923e527bfd0d904753db670b94449953202c8d992c907db036c1f643398672009a314c9210c5232a46688ae49ecf14c42594c97866a1cdc64b808106e13d8e5d88b96995332a43e088a30b6e2da41a39047272d3d6649090d88aff1f843f3857f0a793d5e7dd88569e970ff422e845b00013d2613390ae9e83448c6e54f3f87a20a8a6e5ca4b079a0f5c0248dca93a30f048cc945309d6114406f8e4d072a0e5c4e880009e6f022c043820926511fee1e387fa9e6b02041b64f319662501457d4ea99dae31dc1728ea89e57114c0f54eb39d6619f4aa34eb386763abc7594f29a9822d6a790cfa111761b92759c5a91c2e43cc5dc8173067e19448e1800125ba3aca78ec7a3202d0ce63978df128a20ce278dc8370fc1349639c889f1f821e3c6924bdd97ba3ee432686511e3315f40004bdd82e22f72171c455077e07a4691849305c60cc4763913a9e0310b4180836a9de70f2c7b342cd90c621b416682f51751372e26987bb0c46148c28f85751b95359e72a8fcd1eaa05c450c4be3868637621ddc333077517262e484339dae10cc77945c98b92359c64c80e7086a17743ab84cd17c5359e78c8f011ace1d841b388da9acf1cb46b34f198b921774780c4d505093bce3498ed7193208cc7798371113236fc77dc4cd0ec13bce76b82330d2632642e9876122fa359a74ec7f11739162e35286590b161be273ad0870c3204444ef85fc8d731b4c35c4913a1b2099c11d46158bc6185200dc913003539a6397946a9ccf067420045279052149a6a6c8f511e61184369400980123532721caa501962c4a710c73102311ae674e88f681ef1ae407b85e6990b011c4e485a30c56321429184a101ae54240a942f98eda0be43b44e1f877246c262cc6df18b1379e491832f0b46387a448c59b1121378e4858ec310fb1b4c47945a183c2248c43e85a1140d224648688909aeb1b6436a800088570f0c6ba410d96f6180c2fe8111021a10aa5bdc89716f632ba6edc843111d35d60898955259613dc06f4d29896a3eb2228c45108a6000265cc3331ae92f1e196806c91f31b4c47c483f921a20fc5e34c95992a06fc0af4c95a9b606fc0bb411583c2045263eca7307292eb63d383208c5b07a4491862c8ecf00b43b388f6901b17042df8bbf23b508ee630880d04760f04573480da3de20323d4c7af1759186e2be8de2847720343d7823b0f5231f211dcc9515fa186c54f823b2ac51ea630d87a928662bfc4848921161e3c1c58147a98c360dd43d4880d18f7185c83884f11242379c65c8048984f1cbc61247a998f6325411d862f153e) (ReplayFast.packedGroup 6 0x2bec0778b21152a285c52c80c916621b1c2df85e70bd203f425a84d91566175c1e58dbf1a69032621688db0d062ef434280bb01de03243a08207299e308c9ae8d7518f22e82064c0bb152a285c52c84b50e2236fc9ae836d1eea089c1cf83cb159a028455980c923b2090c1c0415d8fd610b446d86551f3104a60948b2081f72c843f5842d11b6195407d812997be42a207dcb210fd610b446d86550fde1fc45b38b4b142e296457d80fb0dfa0574a9583ab1bde45ec09485c082bb2c8454a8a171566027456683a90d763fbc0c185c081f71fac21688db0caa2d9c3cc87390d4203ec55983cb013a05747eb8a4306e60db43a78ba51b7d057630c860509b213c47d040fb8d422bec3f5842d11b619543f787f116ce2d2c09383ab01f62cfc0e08dd5159a057436381b10366426c1c1824b16b905763508afb16421fbc3f88b670f322d2c54a8a1714b203f4598909b16ba3e841d3856d126626e436040fd8756170435580f90192291a07dc6a116422d9c3cc8b4b152a285c52c86330d4a1aa47eb85bf0b8212ec06480bf23b223840f68b5d01e332bc84d405584f2001c3f5842d11b62d9c5a58d0d0d2201542d3860b128e2acc07886a11b521fe45ae8645159a0ecc30080ef223e2bec08d94870bf903c64a38ab30fd610b46868b3f16c6236c32a87f116ce1e6439c8a1714b21be41e785891bde03c407780fb15f60eac8bd40fb928e169c348833321522f0c08d86450ba6521caad40f18c16169c6188b5d189a0be202acb3f0d2219545a58b311fae018c1b486fd0df2136407781cd0b120154a0c83332152191402490d680ab1894779400796ce2d8c3cc873904f22d2c5ce873d040e12d4078817f01fa16242c6800700aa2b9421680fb1566074c37e86a1036a061c7eb867f02b9061e3058186836b09e421680fb15662a3c59041878ff20dac1e480490a36148c27887c880ab081c5b38a9514b208648448acd068e05fc25a879916962a5452c8b21030e18cc02a85a70c1644ac2ed8ed70d2202ec19481b51566459c0e983cf076230c4354813516ba01144da8ef6836b24d402384d921ad0156319805516962a5452c8b311fae018c8e086fd14b612fc0e789b52061061e59f867f23122e3c31286a12a4e2aca003c17f00aa12d450b8a590caa1bc432e8669167e2c8490d918902ba44ac3128ae519062cc472482132382028400340fd82fe014c5b38b630f321cf425a8b9d152a2964436886305ea03f432a81870cba19a43808b3f16421a848c4815d15ca40dc10c860f06322cc44be86af0ae10576216929081fb1e64431886d05ea014c5ce8207152a296438186f903a6073c5f58ab300f2260c18c920915ca10b407dc3cb14860dca078cb6316ce1e645ce82070e7a2d2c54a8a1714b203ec02b853f0a9212e42a190552ace1c0c4368beb03560bd44fe894b00f2260c18c9209041a0ecc13b8ae5125e4efc57d80f1070103ee5b38b630f321cf425a8b9d040e09e44608b4b152a285c52c87070432084c10d8acd059a35f449f8bab0b1216344cf8939008a074459084bb059e28042e086570de21bdc07e8b3109c603ec5ae87b309e214740238ab3076204d207dc94f136a1db467b88bf04aa05749b680fb036903f62f285e701fa13944da907c83a3285c54a893f127a12d43cc85bb097e12743a380bb03a22acc49a86250652462476b8b3f0baa018c6e6493587aa011c4f182a50f6608fc3b68b5c83a30ec40e84747a4362cfc0318b311b9a182c2ed41d1942e2964098813501de074437a9113238226d45988c3116b91c1e5b18b670f322e74103873d04f22b9421687070f962bec3a3849b093a36fc9ae93a906d6020455983c91f4224d46c78b30926b36a461881c702391d1e2dd8a95142e1d1c4cb47cb86664ef23a3c42d040e0b2c10b8ed7159a0f2477383728e0f09e4572842d16c62d9c5ce82070e0e085c56683c9013a338c1b9836b04222c3c6df9253033e3fe429d94828e0f1e6439e8b2109762b9425a8b9d152a285c49f8939085a2c843a382070f322d2c54a8a170b82195462f87cb0e0e2b341668045013a532437b8ab319922bea383c42d16421d1c2e0865511b61ce454a8a5904ea1c1c49a8ab31cca2e6249acc5f0caa081c09383b32a9224d459885af0ca215549df8afb01e2368249ac0f30bce1bcc09747cb98464d7400c8735135216d429d87111c0d1d1e1038a9514b202ec1b983c907962b349878ab284f32d9c5b18b4b152a285c5b48c750f321fb413c8b2116da1a2c39f88b717f60b4c2e0870d126909e65b48b6318ea22d459f8b670e8e1f2c3f688b5167e1e64775873d096a2dcc559820716623e5420b833519c60dc41cf83c9076a02ec5668afb1e6203e413c47cb8b522da43f687990c163bac39e8207096a3e546718711192e51aa3a3cc7516962da45b187ed15ca35cc5b387990e7e086456687470f962cc26b9c4110cda23223e5ca17152a1e643f685bb0e7e086c13a88b7161e22d459f8a590e7a1f2c464834d069235cc2a190552ace21b4357857105ea4d126b9c20704ea16ec54a8a1714b224fc1668939127a011425f91c10d421abc37a8881222604d419489b5156627444f147cb8cd624fc166893d0de236523a3cb6916c61fb45b387990e7e2da43f688b7161e22d459f8799040e1cf425a87cb0e8e))) (q (q (ReplayFast.packedGroup 6 0x22643958b67159a512ca22843902e646820c7c04306420aa4060408d8e52023402e818f041e009c17c926c841f010c460835c831f010c46080c104f23de4375956b294a081c11982e70a96122a046c043011a2b94ab78f7904ad02361a38043031e083c590808d07065112107c043031e2d2c57d88c100ba2d7439c8655142e296431989850b7622dc5df8b0f21fa1baca07850d0002069422693a30d4218e46ba86f90dfa52fc3f38b312726488c09382b10a5e47047fe8fef1712083c0f8418f80863de433b8923065a205c446889519fe1c64a8285a12a9e0002046d26d0d020f9a02ec72700860174177808d031e0302177c2b310390236021808d0e4e2da413c87a12ade095e93686eb1a2908a627891e0811b1c9c7bc82331819017604687a105de010c5728229156619541e7808d0f421c9c9368681180208bc02e408d808608a45598ae507b6023433f8dcb04f102360218ae504522acc1ed8727011a2ef434282b3193210bc7bb917d275a2eb412b408d8086023413c43db8caa19d402183cf9ada2c82177cf7912460cb440b87b48453010c17780c10e4e0f3c1148279288a2ef434282b3193210bc8be854a8453010c7bc867916d2541420c86eb045255aa1e7c04305de0304126805d1ef2248c19688171ea501760218d4901820934393805d288a0e0c4fc83cf0dd6416a1e7c043288a2b941038235069e0d0420381d2870749b434093ad102e106460084cd294a0b6c0b9834308050bbe02187a70e4e3a3c52b82ef06bb09e47bc82f9845e3032177ca5700862692154c7bd0641048e1598c990ec50176375804300ba2b9415487292ad608bc5de926d16d20bb45b38bad02461d62176c04304ce5412154c0c1159a0ebc5b3405d873e010c02e902105f208cc1188bbd1ef20304566827916ce0ea41d9824d05da0bbc57d8ab318ee0d742ae87590e4e0aa217cd35306e631dcab5405d873e010c17c8b6701821ef44548f3f0e2a173c1ed872700ba12da17cc19f0086227c17c822b046608c45de806d1ef22b342b0855d04f20ecc1268ab314be1d6217cc39f05f20dac44c8c0c85f3227c63b956b0e4e0c849ab876285df010c96482ed873e0db41b9833304622bec1d48acc8247010c1d883af15662b3409184d31641048e09182ed27923de2176c4b500864e945b442b3896a1954021867f08e90aae8d583710176171213bcbbd103e529402186792ad63a3c6de82e704af152ca22424d8f420c82121c9f919a908360b88bb683a71434a078001089a39649d141d18f5a0c820e7c58d0d4a1be20dac89b1c3a32ba0c3c279164201545aa9057025337d44b340c984f21954064842d11b61fac00340fb8f66098c0be932081932d9c5b18b2115ca2a5450b8a59000e03242dc8ab2819304a4003827911822d9c0648b6280ab04a4590800716ce2d8c13c88c100aa2b949f5920501962acc064c0c901f504a602a8b21000e2d9c5b18a95142e29645728129156616e41d893c282530efc0938ae5164209e45b180070fde1fc43f58b67169603240948b31039e06d462f81870a721cdc19e87e703f60e620dacb4b166243f454a8a17173632040da41cf942e2d8c3f88a950fde2c8487e80590a520efc09387eb11822964228839b047e073c2df8b9b101a1cec35186af0d5607c467b82b31299073e1df8451202a195462f8cb301be140ca6193b4836b1e645a58b311da643f454a8a17177e16fc37e84bb1fae1abc78588e116b9061e32a8c5f032e41bc80a927d1a8504a61df861913aa51140d68b7f0bc60774657800116f2160481c40fb96422b943f78a95142e4fac07d8619030e0a4c10c81291599061e57290d902530f54023912517a103ee5728afb27d6049c59087ef0fe21fac5a58a95142e296459886c721fa14a44a18bd11fde262405d8ed319ee0bbc1d38b5d01f6317c32b8f0b128a000486c81dd0dd903ee2df8175101a1cec20a824d056607c2079c3cf01e62382064c05504f2001c3f58b6711822d2c07780c901f604a446d8e4f0862314c63c84cf22562cc41b48b3f0b5214cc328412981de19fc3498b3f06d22cc46e6860b0226459c87985db098a046207dcb63000e09e4804805515ca1fac5b3879916964fac07d8b3f06d22cc46e6860b1c52081c10c8acd02523b5c467832905da0afc07e412991b638d44f940fb8cfe16a46868d21080e133c70140c981de2b945b187ef0fe21fac3cc8a95142e296459080c90c6603ec3a082070432084c56685bf0caa16e4334904b19662acc294894312ea0f542e180c506962e9c4a2812915f60e04680917b04ae4db421e8ba90a4e3bb2094c04701de044ca848b3104b617a426f89d1055503ee5b187990fe2032459080ef15ca1fbc3f58a95142e296439d84bb01f604a42de85b90cd2412c55989a102262cc42f386ab0bd21bc4357907d09ca20a43b582f110d504a625a8b21152a285c52c8bbf025207b40aed0fd23b104a60cb81292a1224da094c7350a76557c3af40fb95ca2a5450b8afb27d6319468083e30525032659080ef15ca2a5450b8b3f18be408c1b485bf15662cc439d811327d63fe4092405584f22d8c00387ef0fe21fac5b38799169610b446a88db0caa015407d812902ba02ec06481871a6a0cd407e4187879611dc0a18b9501fb3fe458740c9817610b446d86550252) (ReplayFast.packedGroup 6 0x152e32a90da89ff09ac48c872f106e200c3ef888b0a9e11ee6298dec865b0ea4534426b8a9613fc196839f0f4a1cbc13a83b307520ebc52e8a6914ca10b48548e6506660dac5cc8ec90e9e09ac23d8775230913fe548804d009e01bc038807300961e9450184ff0fda1eac544454b8f5e2a3228bc82322990cb6026804f00de01c4039804b0f4a280c3c58275012a02440558283210608fc10385170f562a24196854906e10cb619a8dbf14da13ac244832c8a93025404b842d05de2a422a2c4c50bb5145e05d878b210602443d2827501560134027806f00e201cc0258a03012604d452e80e514e2273427fc78b012a025c3d5886d151111ee397930c84d71cbc3bb826904d6035c00085370fbd11ce692879916c50c1e1038eea85bf1ca435a42cf8e5e484202ac5390b9a3df4000402191823e54857802108f601540e98343060e12c42b684731ef101564608f95004211ec857824d01822d9c3f586eb1c322d545b18799059e0d0439b82c700aa1cfc1038205047e0b7c5d8882314ce212c3b58b5c85bf08fc7b08b9700fa19247aa8bff1b462d7202ac0c116ce1bac5aa8e1916c61e6416f8f610892112c57d93190a72507c7aa8bff16ba0154411851685bf0b1c39b87eb18ee2ec4a0f8a67141a454a167c8c1215e1bac7ca802108f6386486a82cf08322fcc1f88eaf02e50b3e46090d501822d9c85786eb16aa3e54010847b1c322d8c3cc87eb049a13fc5908a59152a0b7c2a2833b066a2b949f58b9d0e7a0b3c1a888c7211115162a293b329120b1422583fc8a8b14ec0608b6700d654c4a3295471046112c4788afb2632192c425805516ba145e51d8acc85bf0d0c0b9840305be2fca23dd0af0cf605ac20d8b9721aa1522239c4190a9509363648c6283a71cd429d8cb31cfe3de2010c4ff1642230484c90af1f2a03045b38a59152a2d2c13c8b6d10b2173c0e9824d16aa34942df84b502b6170405d847306760cd457d802115c911ce060827916ce42bc1268b551a4a0c1c25885450ada43545ae869f0b3e11cc4118d110ed211340b893a3038e13642eb80b888e7145c447888b1c4e1cd423d817307fd0c1e29985cd254601b4654820d1922152a126c0270a1a503c659856d26320d0c299844d2a89074e46090af213213fc5908b4b018209e45b685cf1f2a2d9c20d824d1a4a2d5401381d319660d0a126c8c1215e426427f8b211696030413c8b6d0b9e16fc25a83070e5209343ac430789fe23045b68b2101822d9c5a585c101763e5485780692a8e2bec20d816b172e019c84c82790b9e216452c8a9516aa0084572833526f23a6c10683071a221664239836c8043008439f88c518c9173e0608b67142e296454a87eb0dd638645aa817f1a4a1cfc2df868b097a0b4c209821302b917161e48ce289ff3e5446090af0b8a1fac0608b6709fe2b342de8b551f824824572873d096a386c7788e1904f117162e287350e6e05cc2e6856d21d649b4951854a8b9b1cd439b817311321f7429992a3080517162e28ca90b9a14cc29c92a3041a00022e6c4b11f0117161a183410a763e022dec7290dd630f467744ff918242bc27f8b550f7e1ca43758cee89ff23048578f9501822d9c27f82790f8a3494197951f134a4a8caa38b5d0b7a11342258d110002166429c888f11262ffc3f58477298e3d1439f45bdaa3e16a44dd8343098a1c4429d85d709ce17e49368ca289ff230485785a91f2a03045b3867509fe16f4a0f93190b8a2d7439787b32469171693784b51c3516f63f587ed1bce2d8a2d0c32900d915b62588772818316842b68ccb018116863e380c08adb188c2b645718b5226a43258dbf0a6619122b6c0c118b618f22a4c65117ba139629d8342899b33e440b94d089730cbc4918d228917243c830848a85f3243c42482f88917243c17c91c5182d0f9e48583e70c1221cc38d4475a37e03b21f3c90b1d090f8e485884713610f6e3dc925c879f1ca42e543c5a31a3ac21c1c8f528ee213c1014331892a0cc4763808b010e26fa151c3d705450d7685e8aec867f1cbc78d432d91762a5217cd06110f90bbe3f6886c85db0ebc1d283b114c229a452e832f08aa348a159c04314790aa648d900284ef0c9c49181e90f6e125c63b931e84af01ac033869c841f130481384e483db0ccc74a85ef2055063e26c85e882bb2efc0ae85be80ab010c0138b550246195402a804316ba09d45b18f790cf219d45b48043004e2d543f68b210596048c5b3878f0caa285c52c8633130a3bac7ca85bf057e34dc2e088c9096a17e4167840703122b94681930503da05ca02ac2790cfe0152091c043024603041eb86231e2d048e0218f770c7902362628c830bb5009e0218027011a2da4091818f01820f1439486eb0eb21734176418f811a010c5b480270caa063c13c8f9506761ca4a07850d263211740b893a31caa1a8431b863919b235d41018b2116624e4c2e085e5096a02ec26c84b30171063e021808d2856009c19d867b1ef24fdc15f86410a720cfc2024123808602345b48027031e1e8c3d082791ef219ec375950506764fdc15f8f0b001a1904000845d0809023601380430cf22ef4159917d032e02340c787271bca1e9c7b6408d856655045de405d82e6100a013c04315f601745ae818f011a2da433c867f177a1a14159917d024609dc0138233045e)) (q (ReplayFast.packedGroup 6 0x1d8a0e0c00b14c21e2c6428a890f261e645428de51501063e0058a610c2a29d4a05822d044618ac02389db02a601b407795090b3a130c0c7851a810b039471e822d25cd002e0e08a750016024c04b808505ba29f2055cdfd23e5021616f8a8d01560ecc52e81e9075229a41d78a65073e0214544892303da105c65541ed89fe002a042c00b00de01c402680730096013c042915f136d070616f8a8d01560ecc52e83a914d20ebc532826b073e002c46f808504ea3a540f689d503e629b40e0909885070cec94940db916e29b2055c00b01b602ac8ad40db801601bc038804d00e6012c0278085071e26da055c0ab14ca10b40378071009a01cc025804f010a26dc04a809105be2a343cb8283049629a41999083040e024c1b58371077202ec06d42e3866610b49de40ab80de01c402680730096013c04289b705be2a343cb8275068e420c0558207149d002e54a82e315120c2454888ff05be2a34005839f04d60ebc1d98a6514ba33d421692cd11a9002e1848a9105c62a2454a8c8d14e226140058a7d0cae0b7c546806f00e20134039804b009e02144db8797012a0244049809705061bec12586a11cc229a2005c30915220b8c5448a9511fe01bc038804d00e6012c0278085136e0b7c546879704ea024440c800b146e29945348fdf1406092c8a7430985c62a2454a82df151a0c24532838b07520ecc5348a5d19ce24340898d3901de373c53a438b8612299454a806f00e20134039804b009e02144db82df151a1e5c04a8091050608fc1258e3314d10c261718a89152a01bc038804d00e6012c0278085136e0b7c5468797012a02441d788b706120a0c5368a69047e117c19d839d121a11fc8b442e387162a444c28a9505c629f4177c65b21b50b8e42c82df151a09d448782ef07520ecc53482e314b90bbe16f8a8d00de01c402680730096013c04289b70f2e025404881e505dd0e2e4518a9500de01c402680730096013c04289b705be2a343cb8095012e29f4481838b14ca21ac1848823246629a21c5c54b11b10cb64518a7c85bf0b7c54883a1152a26141968a7d0126025c1c588231d3e1a842508a710cae1bfa250c2df15220e849578a9487170b7c548806f00e20134039804b009e02144db806507162a221d6cf4100550e860378071009a01cc025804f010a26dc16f8a9100ca0e3e8af8a8887171e548a6432d85be228c54842df85be29d41968513067f22cc54a432d94fa0cb44598984865b024c04b865b0d461bfa177c283049629a216fc2df151201bc038804d00e6012c0278085136e1e5404a809710d620940088a9485bf0b7c1778a64861301bc038804d00e6012c0278085136e025404883a10c850bbe0378071009a01cc025804f010a26dc3e088af1d7a1f8c52e950b14ea29a407c911e85bf024c04b87c1071e3af463f8a7d14ea2a5416ec6ad0e0109f626285d484d70ebc1d48a65066629a211cca790d4e2a520e0c39f085a0daa06dc13514b902160428a9104ea09ac0e080db04722a343978095012209f417c8a9505ba136419c84f114ea2ebc53c889d032e0b7c3c0823f04d20cb414142df812a025c411883710d62a2216ec72f1a621dfc28b8a888593025404b82ee84fb29f4a0190db0d42195432d866714f229c42d489a91bd508e61e68c7f071e22b453e8a9528061ab430b8a7481b7070413580db151a0e3c11c40db84d6070439782750122024c3cf879d15122a0440083390c420b3c4b3905b05be4b24036924714ea131c11580db14ba0db41d983b514d208f607c81328473021454881c10ea22a2453e879b15023d0488c41c1810a2a4404a807300e201bc027804b012e013411c8a890382280c3f6879b10d907060e0826b0e5e08f4164875b04fa0b748d9878108360d5211ec23d059308e454481c104d61cbc04a809705921d6c41187eb10d10b260e0826b0e5e1d6c37580eb0fd108f6135872f04fa08f43c0427d838209ac3978bc4847b1cbc1358309038209d40fd826d047a0afc991827d10961f3c533876302da058c1c5427d8e5e1dfc13e91b302ce058c27a800084fb1d8c3ef84a10aa205cc7a3423d83f627c4164423983822994039807100de013c025804d20b2280c11c823f04320254048827d075e0eb454688af14b908e6135899083831cbc13a807300e201bc027804b009a28fc0e08a03047208f40f982e9067e3c6c544433f810a2a44135872f012a025c3f6879b0f02208c43341c184ea28fc532826b067e07048818a888383299413a8a3f067e081c135872f012a025c0e08a8d1e3a40b43f58781104621a219fc2070eae0214548833f15120704546872f04ea15b40218021174a17342d4802a8b9b258427f456d8e5e1f843f3884b1b5d13fe45d8a6c83830ebc3cf9082810b09ac39780851502423440484dd040e1d6425a891512322a34544879f038229941d79082838310b46c38655086616fc538408584d6070454691ed2562228c7bb808507b229c453e8a7914ca408c52e41c189fe2a243cd873904ea025404b81c10ada21b405587eb182115b61d983a9075e29745348a651d7210b46b541c18e721cbc13a891b0ada0e7c1d983a9075e29745348a651d720ccc854842d17324a4444e80e506d607043a786970aa61f9a2b6c91b14fa13fc544879b0e7209d404a809710da02ac3f5842d11b6) (q (ReplayFast.packedGroup 6 0x2c53080910126025c0998a5d03822a4448c8c8d170e29c453e81350e06032c32a8cf514c907060058a610266297408d8a6d010a024404990c1001629840998a5d0126025c0e08a7d0e021c0c06986a10cb6199c53a8a79197e29c20e0c8c11246297405180d314ea184466791ff215d04ce1978132823709ac08d81c118a610c40f6411b9232240c544811b152907b60058a6103da2a243e2832f19d255ca0f6c793229a209445e89848383002c5308095012e22ec54a890311aa1fac0e081071511070648187c5065e333469d802d092905f63df823106d622646958dbe82670f54535411b812a025c412879310d5043e0b3806c820f1e4c43640d3814629a40428091012608f2051c10714ea028c1768a7c8147034c0518a65010a002c53080910126043c52e81350176032c5388a9309a618742ed410f81a6002c53081e9077a18ac3df89cb008e26049e4810f122601b40ce819f14a600042cb8fd11c71041e0058a61077a02140488093020e2a4445b8a6d195a27548614107823629f408382391511046e0058a61077a04cc548817d02360cec06d411b801629847158caf072e0e5408c811b04be455400084f31de905f622484551f2904ce51b80d381a60cec53688b715220cb4069833b14da0134027806f00e201cc0258a0302fa22dc548813314ea07b44c286a3200905f60058a610f1e05f4542413381a6037c44d804d009e01bc03880730096280c0058a6109d2389452e81330f161e3c5c98a8482670cec53680df010a002c5308091012622dc548813303da03bc54a81ad1fa5034e026804f00de01c4039804b14060b7454a80d314fa070422484fe8383456c0518a65010a0b7c0e08a8885bf002c5308091012612e452e81350196323453842dd81a629f40058a61121e2fa436991691cc229b4135c8b71521034e04280910126025c06980ef026629740898a7506d20b744c240d381a62a440058a61077a01cc038806f009e012c02692cb136e1e3c0f68c67152907b60f68107151108e6049809703821c044ee8a94820f024c04b8919020e0e3c52e41078146299404280910126025c09a870101961a845388e611db608e2069c00b14c20ef404280910126034c52e88b714da04cc224900e81a7024c04b830b152a1c0486d838b0cce29c2051c00b14c202740058a61010a02440498a5d05be2974199800b14c20edc1ba8085012201cc038806f009e024c025804d04d60c244db878f01a629d409a81330146041a184c333001629841db82631dc21ecc3978a7281a70d1c042800b012201c4027809300961e3c09a80d30176254c4ac836f129e25cc1038741097e001426f8c3884d709ac53e8a5d010a002c530809100e601c4037804f0126012c0268135026602fc07792f7136e1e3c08382ef94ea0bb6802821d8d461ab44c2410780de01c402680730096013c0058a6101de4bdc4db834706ea17840838c5112b6257c11f896f13321db42718005093a08743a0426b94ba002c53080850122024c13582df950237147a7426b94ba0214048809321822974199800b14c20edc042809100e601c4037804f0126012c02692f7136e04d405d836d0f1e152416f8a88810b09ac544808515220e444818a9505da07060e081ec859308c4171408584d62a240428a7d059229941d28a6903820bbc0f689848593002c53082c906660c22164c00b14c209ac544808514fa0b245408231073e0dac96482c91502227c0058a6105de29e45d68eee85931e641644391810a29f41c8842d14ca0ec41d28a5d074229a21c8c00b14c20e44194826b1512025404b88d511ae1fac2b0806d033e21b43cc879303822a045428a690b0e0e945324391873e0e4453483a50756299452e842d0932078c6b54391810a0e7c1c88a5d07622994216833309223cac24c4391810a0e8453e438f87221c020f6c1ed229909ae0428a7d04d629941d88a5d074a29a41c78a91074340141c8c6a11cc22a5435686a714ea420453c438f86160cfa1c5c6a10d5a40ea185c8df116a2612184ca690756027452e426b801629841cf808504d629741d58a6906122a4453e8093012e0c2c32a865b0cce29e453887010d4215c2185c0852a390c2619790a9085a2464696849908a64c72042c08505db29a41d283ab14ca2974135c00b1ad102160428a5d0762299413582df151207048a68a8885bf002c530892307220b7c8ad8a9484d7002c530882304d6310c54442df92460cbc171842d045a369476a81e719d2356a135c00b14c20ccc411826b03da2a52135c90f08aa2fa447c4085801629840f48085151207048a6882303da2a544878455247a23e20f6c823001629844128a850e5e21ba0e0c00b14c21e643c98a81150a063e0be830a810b0e7c0428a6500162984491862d05da112427f8a94810b002c530889f00e601c4037804f009601340428897031e18ac0e08a0303da1e2c3e287b315120c841648a79152222e416f41ed808e272406b84a50956147a0e0c7bf165502160058a61066602140c780bb14e201cc038806f009e012c026862b008e07042e184b50b8219540f68a0304d61f143d98a89136e0b248a6882515220b7e4d98a9484d70134027806f00e201cc025800b14c218ac02381ed1406025404b8c850a462a242ce886d05921fac1428a9083db1efc4898231257e) (ReplayFast.packedGroup 6 0x170405d88b50ad62952135c4f10e4e43743d288530f0a4c0c45541e18236294422a81e084cb0764512913f1472046c528811514920ebc30986be84bf04543d98a48849b13c43d98b7b172108e64818eca821b1ecc27886190219076689f8a39022a4d3c52441bb808628f408a8a490caa195c3308a4114aa1b344808cc311a60e1466d94070002156c0dd8720806f00dc51c411b823613f201bc033006e17ac1b486ad0566296208dc115149241c430b81d910b2045452487af14ae1ea463d41158236045489f8a392a4208e4522879119a6289211cd13f1472046c08a90448237294408a811b14b2093489f8a39107208e2126ca4d0f26548211cca87005a23d20b4c417066a45a48ef8c58823705a408d8a4c82d305a4510824d04be2914400872918d608e20b4c169145a09941d283a9145202745124265806a05a4516823d80660e020b4d13f147205a411e8caf049a09861e185e2847b05a489f8a390c322de427484ed01be08f4512845124ad077e36781de84bf00dc01a8ecc82d305a4126ca25047b1e5ca904169944205a411cca29076200d40188033006e3b34522811b026229340658729100239cc51a4169806a00dc08d8a4d1a1605a20f0c3b30752078210ec72b1d1507b630590ca822b045452c8043147a240c10e411583da293448c811483db07b408d8a5083db08e452c88b303d908e602188fd147a087645a8a5483db245452a41e194420bcc51641d9923e29320b4cecd1489046e01a80370f264dca08ac8b314a9041e44b872d0e5611aa069c7a50e4e13c466b87850a32352c0f98579195e289a051c4572451025e0cb81690171025619982631dc20edc97b8a7312ee0db2049cb0d116a2c02048ccfb010b3dbc45e8b3c80e722d43b48b3680e3353c56c406f858e0afc0b681630a6201b202ac80312322354032841d161621646a488bd00a901863e2925c80ab2ce40328b3a809f31a436c8143174237ea026c97928bd012e3378fe8803f002c00f87ff0089002e0268a750126025c0058a7d043a1c02005c04b151a002c4f68a60809b002c530804b18962a32025c06114fa046c0058a61009a013c037807100e6012c02a8a03012a1e3c542825d010a024404982ed14ea32bc27890050d4217f4303861921850186026804f00de01c4039804b00aa280c04a87991512002c53080611522248c08a833e80c30134027806f00e201cc0258055140602543cc8a890b461e2c48b8061009a013c037807100e6012c02a8a03012a1e64544878f106e2a1204ac09515120214026804f00de01c4039804b00aa280c08d823f014629a406989b726de208c0838a6d22520df454a8439291d041e04a8a8918122a548ad80db883a37b2069c0951512046c11f80a314d202140698a6d22520df454a8439121a323a069c00b14c21eb419788051a6220dc397811b04ba098440392a300da034c53e82ed14ea3a8497f834302ce11340ec8dfb1949034e49181e71126281c0f04095809a013c037807100e6012c02a8a03012a025c11e886d10461fac3f68a9101a62a1406d8a95020e239c4519402820f02140518a691746046a06dc11b00162984130823f014629a40428e3b023623d447d8901262a0bbc53e40d3809a013c037807100e6012c02a8a03047a208c08d823f01461d946708a9510621f8439b94c71799015608d80a300e601c4037804f0096013402a8a8901a6036c4db87930e52453441188310fc1036e0058a610e4e034c25b8a65010a0244049896b14e207b40518a690016298408d825d047e02140838a7505da29f41c080ef1395034e02a8a89023608fc0518a69010a002c5308095012e1fac06d8a8510d20e0441180ef21ba29d417680d314fa272c52e4107995e13c473a40db8fd601545448095012e041a02ac055001629843dc811b065e248c11c8a9501b6224492e8a6708b20f8a06dc05504722a5406d8a7108ea205c266868714ba0f9c0698a748473015406d8a71001629843dc8923065e33ac8ad881318a6099206dc055001629843dc811b047e028c53480850122024c197892319d6036c8948a6d1e4e4a8c532953303db3e0c52e40db80aa261451b88b51521015653e80db121a246454a8a91222e29c41768dcd023608fc0518a69010a024c04b90050d421a9c53c87030caa44a45368d6303da05c43258cf900a9036e40080da83db05ac6b140db94fa002c530832f03da2a4411c82ed14ea1ee408d8cff24ba398c44a8a67049a036c44b8caf03e61d6a126d315067d036e69f8d3d2546036a11cc2ed14ea002c53087b9023608fc0518a69010a20544cd8e63112a155c3b18225200a32bc13986a10efa1e1a0f6c00b14c21ee440991f91d6e314c46a41e18b3600020e0ccbd11d1046e0058a6102362a140e08a7d05da309c53a41c183822a240f08823047a2a040f6800b14c2046c54287b310921cbc54a8c250f0a29d426c8238847b1e648a64239946e2a442f286b7116e29e41268a6c83db07840058a6102362a143d9872f109a1fda0f0c00b14c2046c54287b31ee107060058a610236270c54241158f8a168c76086d31886379c19788450002078408a8c770e4104d64858de31d86211435c411b812a024c04b811b14da04d4544879310d6208c4128a95130a113c47a88fb1206243c3508a9114fa196c37f4135810a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4021809d079609c4049825f0109091e12382531589097e48680430796105c19a8c73089e097c79981dd02ee057c120c0d706d9024e021832b05be09040498417066a113c1fe82fd091e073437e919716650bf617e88e28483010c5d9929900860cac1b785c101760904630436f96261a8c58a42df87be0216042809284e3010c1e581e9121e024412fc4170e25090620b827080bb090402e86250a6a10a412f405d84820b7c04a8037013a0f2c093836f00ba0e3c20b93b6871f370c018800b068e0e3c5928c8711660b449db939b1596017c332866907ca110407f83a1019e170c8e083b719ee27f44c989ad1afa1c0426082171d3a164a1dbc335041a15947698001039a09921d0c0310016254c4ab8cf712d242aa1c8c18303a90e3e9db85c1066a42ea02ec2df04820dbc04e8127085a3524800838b0caa232c5de82cb00ba22ec16889ef15fe2bf435685c10dfa060c5cd8b0880bb0cd48c582bf044e2e9402e438b885a4a446c38e64870b1fac5ce436f913e02740108d49085a0f2c0648a431a6a0dcc19a83371b7e54642f8876e819319540649126861324646608e6510e108e621690ae806b0f2c31280e529d208e401a424185be09042148309067f189412f424185be0c2431280e50472090492384cf0bb6177c44b85610aa652ea184c3cb215e10b407e83351a6a02ec070830925220c2e32a85c11eb90c265a58c5f148503f67ee80fc85df22f458742418796189407294e90472097c1b78d35248e090426785db0bbe225c60342df85be06ee48d81ba85bf42bc31581e905be0b749648f4d285607a416f862b05de0274a6f82dd25923d3418480010b2e1c7432a83cb249e0c2c196c0bb28e90c2e19a837302a21d3c9ba840286134b24a15833504190bbe31581e905be0b749648f4d079607a431582dd25920994a15402180422da216fc6c50d92000417688a316d222ec586826b882e112c1628f0884cb112c78482fd091d025604a826515f1097e11c93a8837710b404e83cb03d2097a04ac42d079606ec576826b1a6a4ea405d8ae91fc62bbc315809484d706ec19a826b15cd0916481887111aa078c122823c84d722f457641bb813a010c57d81bb066a22ec57341bb885a0bba01bc09d006e0ea40dd82df04d62bb40218afb11662be4177c3cb1a6a0dac07082f30e9e4a445cc8ba5177a089c06b426b806e0ea41358aef03764ea457483cb0cae17041778af9017634d2179cc992a1d0bbe85d922685db22cc0104265916a2bb4021826485bf00dc1d4842d15f2027420b88b729f50b762ce86770e390ace31581e907960dac1b682330456035c9238caf0e56130c274859d0966154c38e42778e5613a47b3426b806e0ea40dd862b012a2be41328037075206ec315809515f2010c45a8aec8377027419a94fb116e06ea132c8b315f506ee01b83a903be2ba404e83cb15f210b40dd8aef03d2246c12fc81904bd077e6df889b0c4a077a0ddc6ef006e0ea457c809d066a53ec2dd826511762bea01bc09d006e0cd455c81bb159a010c45e8abe84cb010c1e5842d120621c446a92e503c6091418041bb813a06ea12fc8d5047b12641728d5e847336fc44d81df81ca15120ecc2571abd06ee19a8dc0823707a41e5871f03be3814365859d00024b24a1441158b464dc413b80ab8d961b3c000409583d202741e5891b01563c0201bc09d006e0f2c04a811503b208e45658d3506d6399405d822700da046c5de9290823702740dd811b0ab61584560891b1c0908e604e8e531c6d076604a83cb06da035c05d809d022a025401b83cb06d61d3c2f88ba503772afc55d811b244e17045608acb0caa356a08dcabb1fc62afa08ac09d012a00dc55d83cb113e0dac1b6822b046602ec07080d7248e0454a7d811b03760c843a98abf244e1704565865519f906ee263872b23661d6208dc4c70e561e942758d5d0a32052428e411587be1cac40585310e2d025604e842d1596105c71840378796189407294e9006b4ea41b792c9099e176c2ef88970ac2154c38b40318062295445a8a3d008622cc52c4033a3d20002018c1bb022a2924018896b101200c60dd803105522902018c1bb023629440188033144a0ecc1d783a9144228a468c8a2c8067046c52881151492097c0198a21006a28a41d28a2d085600da01ac1bb022a292411c94e9047a2962019c11b14a2045452483ab076228b4514842d012900c6522803314521afc08d8a51006a00c40ec8a250f3a453a0ecc1151492078401b4033806200cc1328a2103b202ec09841d9806a00cc0ec4265837600d401980e503b342a434741bb823629440ec8a210376289408a8a49006a00cc27e81e11eca28b20f0c4f10f660ef425689551b6a38820ecc115149206ec512810d09f906ee08d8a5103761e7c526811514920b3c27e41bb89fa06ec52c811b14a2045452481d907520ecc1d78a2d144228a43b888b91479076651a81e1145a076451482651442282451881bb11762962132c031006645720ecc1bb14b2076411ec8bb146107660f08a2d006200d41408207022a292420b8333076a2754141842108920dcc1cb826924a604620ddc11b14a2076451281bb145a0ea40f0c035047906ee01a811b14a207645128031227e28e41328a2903c228d408a8a4904d629143ce8281040e0ccc0dd8043147a) (ReplayFast.packedGroup 6 0x251c04e889f00661b0c19082dd0ff24b2401b820d0bfe0db41b581390602147c1f48d6529c100ce1e58035002a02440dd8033082e0172048c1e90c3204548f9405d82de06ec0f48619128e02741e581d9023500de30c87f9056500ce00a81bb0121005602e8037002a105c0424015806a0f2c019801509d2028a00ac3cb00660dcc00a8093006a18643018139012a028e6df836a812b130c28d854f17a900ce00a809300d600d404e83cb006608dc26882771b7e0902019c01507963e1200ac09300d200dc02e8035128e02741e58897113632bc2d8836b06da08ac0fa8095002a077412f815f09da100c00093d5285500560f981f500d601a4051803308b204445e98015039500ce30c889f02be100c07080330f92395c080802d01a6123a080c61909da040409c8a7680672434716803281c313c43c492e30c09028e0fa80690146057c201942a81472f4ca154095995e07d444b889f01c2028c04a81c90926123c492888710f61f82051c6df18b21b840518e7b060103862fa85b1112e186444f81dd028a29dc04a86df18b2028c22b87c90b663ef204ac6e90afa16143f44093806a0f2c049889b195e0dac1139246812700dc01a8619012a04fc0ad80e10126077437482711fa1024e0ad80350c32180c070815b006a00dc04a813f00ba251c34a8619013a0f2c08886e91fa215dc09c851906e6024c036817b0346407c26394da81270f2c1b98037006a019c17082db192a123c0498403241903860ad8035006e025409f89470c320f2c3fc825f0c0a04441b6836b248e038409c82db05d208cc1708c950a3e123c2018d6527fe11a20adc035006e025409f805d0c320f2c44f84e909da056c0fc81e300da180409b8161044e0dca0fcc89f079650ac30081110002112c249848f064e24920adc3cb0dd217ec0ee81c902a2124c24780e1178e249209fc619128e0f2c0ad86df18b21b8422b81f903c601b418f8491121a169409f84e90bf636fcaa981790486051406b8523203e135a121cdbf06e6089c05c413f8c32180c09f803e83f3316422b86df0c32251c04e83cb0926123c486831f0b4a01b4070815106e617ec28c817b203e131c16f417b9b2608da0adc619128e02741e585fd054e127c30084ed02c2000480f91e908ae135c2d28523027e123c18f80d39d8e23ea04ac0350c3202741e5889f012a078c0ee806d03f2034c2fe817b09da00ca069c1e300da02741e5889f0dbe316418f84570922243447585a501a613c427485010f9236fc0ad40d387961864069860305d2089c09f81611706146a0fcc03700ba42ba0bdc6190ff2097c27885010f92056e3a58d4681a709ac1b9409580ba00d430c83cb113e025427484ed0a120b7c0aa815702220384000806d063e089c247849928e6115c43f8924812b00dc02e8035128e186404e85fd0d2a0f2c44f90af18b21b8422b8493091e0254475831f25b601b407081a326221f2477486e702f60b7a04ac4931112123a01bc05d006a186444f85af05824b24106803702b6034c2fe4037806a186402e81f905824b2410683090b5e025401b83cb048a0b7c121800104ca1fe430180d301de0c9c723848e84cb0f2c0fc82c1259200d430c805d041a0c2412282df04860004132894705e6034c193848f061e54c4967806c85e70c2496485af07960db492393af24e9090e30c89470daa1fe41219246848b00d430c805d03f20b04964820d0612251c1e58019203e135c28c873705e60912184c1110db21812179c5990af245ca122c5a5000254ec193888509310836021803509d236fca15820d04890b060fc805d113e010c04e83cb00d60b044928d5f082e50aa16fc0d702c20542160c06b006a16bc30c83cb113e056c2cf8907082e0cd41068265048a35d428c855d29d907e602e803503f2241a138c13f0c0509ae09b860284bf18643fc8605026e0db20fcc1dd048a09ac6ba81f8848b0cd420b84e909da00042258fb91e120b040b941f98b5e18642fe40d3806a35d4021805d113e24941e58907082e0cd48ef405d806a186404e83cb113e10b402e80430b5e352406981e303f2051409b9087064209143fc860506d6136477282f308fa1d3c9408f091e41091630c803f09d23e1406b41f98b5e10b41b98d3505e63e146df874f0be22e92069c0350c3202741e581f91a6a1fe40698685071507e601a809d01c2034c1c5842d079618643fc836b013a0384179874f1a92003c5de88cb044e2e9406b40d3885a0f2c6ba838b173209945de8639063e4ffc247405d885a00d44a3809d0612027401a894700ba024c069842d006a186404e83cb113e34d41b58145026e07e404584ed02021ff47e885770b0a146c3aa87c906be1e220fcc0d3079634d409b842d06d607740f1809d006a251c02e86190dd2181443884d909e213a423e80d7045607d494092591e41034e06983cb013a003c465838a81a7027401a894700ba10b41e5889f11b6024c69a836b01c21a5c03585590aba154c12280d3276a07e406b872b046d034e30c809d07960d7c069874f0fcd091630c808b09da1ff428c851b027204042c28245046e1f240fc8788848b08ac3a58caf1f5a035a049c6191132226c19a83371b7e1fe42748a7e801f10b46af823d001d017621683cb048900d604e83cb00ba010c01a8093085a06ec122409380ba)) (q (ReplayFast.packedGroup 6 0x169c26284e90e6a0f44867934109b61d2428d42738c1e0f349578b0f0c1e09cc7ed43d189e63c521e6c3df04e60aa41e683d5008e0cc45cc83ed02d20f4439a80d902c2054a1f6d29122ea314a1e8c69102d24d041e890cf02a613140b043d181b213a486b43cda55e0aa486c433181c600aa139c67f0b5a2fbc65a423d885a059446d410789a6041c73941698d223b5c33f82bd07d903261d78e9080cb225c2ec402b87aa158a00dc273106220f43f040098012006c59e88fd07a23fdc0088dd716461a840158c7718a62fc40ed835d15da2f3c6278aa4805700246eb86a100222c8c00d8b3d11fa3fdc95783d100ca144c46a88711022066c198823d15da0f6461d401b8012006c56b80c91edd006e00d800900ca2ce41e88abf00562cd470988491b022cda064c3cd1212144c639916902d20324709406580ca2cf40048c09003722dc11d4009801208ec45d80c08013119c004801b1665119e04c8b3c8013030400483d791662cf2004c6ef113e245400443d187ae119c1e843d787ae0f444f6832a87a30f4458983d787ae227c7008f1687a30f446728aa487a335b456b83d1167a245462e43d19ada2b5c1e887c71f3a026645980c08057026448a892109ba2c4c195854900563c9c56b91231ada2a92015c09909ba247c484802a8a8312a42a045498476026448a8545916e2cf226ec0991242247c7a041ff8e5a1c9c0ff43c5947e35ea0a7c14f1cd50e0e47a861b0fbd0d7600890610a2611541c1414f878a371a04cc099029e422c3dd8aa518fe2b5c26e8b130a260cac6b640998a8a2ce41ae91e70131151678f8859029e00aa2a0c4f3276902668459045154a3344591400991622ceca238f2f0ac21504225844d000211243f5809915ae107400492b11ad62cd460a8195157e2e5c79d826d166e1cbc4258d768a6b3dbc4608e55120a14d460780ed215e15141ff840111320d0c1628001183e34a497645358a6a151620388c88a6b22d44608f6f215e38bc2008ad7058a1c3400092f5125914a636e834286b30cd41ac45278116021c104433188aa3b441de83308a3f240c46b88d51ad6147c22791490f9e23d228fc043167622f4585451792063f1221ac19f086a0db2285cc53271914260e48d9681a70cf406944ff81be046492a44fd89a6147c291857513d246b47af44f5952630aa26dd2070dd1133607685dc83ff1caca8481fe897317dc76f44b78fd611aa256c3331c3d12ae22f8e0919b9128646594d317310c866458320893f1ca4687447f89a61ca42e5811688eb071c6b0446b8e6e1f9a234cad724b22c02215ca932169104e20985a921d214ec39a90f524da0afc73f82eb240d10a615f94ea882705c42098343242a11348d04413868616a40e481c71bbe43d41f4c17107fe46842998e55114e01b21f3cd7f07310f8e0cb81730ca10f0e5a38b2d29ae1a8c0218b3a876f3f7c564940d15ed07d62d48bdc82bb37cc1208768801335543de8008806307d409f400b8062002c0ae40f3801603ca1d0c00b1fdd0e560058910859b002c166438f8062002c293437b801600c449543738062002c683436f80160dea1b1c031001616e21afc00b0a510c9e018800b16890c960188dee842b002c0188214824b002c0924321801600c441a41038062002c081431f8062002c8ec43098062002c26d429380160a4a179c00b006230fa05ac00b006202d216fc00b26090b76018800b0a1505d6005803102e90b06018800b06490ace018800b0c8d0a9e005930a84ef002c419427180162382135c00b17510996018800b1199097e005841284af00c4005856e849b00c40058a00848b002c0188704848700c43bc42418016286a11cc00b22fd0886005904a842300c4005907a841b00c44fe41f98062444a0fac031174d0766018800b170906ee018800b1295061e005803119ed05f6018800b128101e6018800b00f105ee005893082df002c4a14059801601620adc00b127d05160058baa827f002c6be41398062002c64e411d80162f9208dc00b171104566888fb68203105c5e940e18962154c1f640d3873218341ca40c983863632051c7c50a3102563f4857d1961001e0038b5481270cdc1158038809f013ca1c8878809f1fa42be86e91962021c00c826c806700cc27880430dbe3164370922510aa277c90f872f28724da465887e10a622084033817718e60212019c015006636a42788f5109124d2c33984570f6611dc9978d6f114900ce027803300bb1ecc3978c6c8067017484d8caf112e013c278803303e61e2401acb71143100ce00a8da90066017484d82cf195e16bc0278211012655241b1889f172e00d2049c49f1b7e08e41b8405d8e5e0054027811d09e2127c6df93090f1209b404594391be232c2027c2cf002a13c4397805d0442013a02ec4f100ba2a0c303872f006636a404992c9113a512426185310db9024e00a889f02862e5401a4091879205f202ec0331b52226c2d78caf059e08e402e82c717a5017644f8035a15e3f740648186806700546d484f10c2209346388b9116ee4a24657811d011247140198cc70f1100ce00a811d0066246c857403383721c7c391859d0b464b2469e88a304ae3b1a00ac035002a00cc53780370d9a243c5bb92e311e500de01a80150c3200cc63881bb215d00ce1e58035002a02440dd81e90c32) (ReplayFast.packedGroup 6 0x376425c80ec8843086477541f780122cec2068b010676117c7418abf107e2ce43cf83eb15ae06e41e8809b167a1a8459986fd039a1cbc4248421154a35b458981f7216e2cd2210c33b1d060efc16c838d080e15f44a888c8881b026c2a243eb87a200a459186a108aa374463743e7838e0ee21e8c4551ea1052e0d7814a86cf46bc26a876104560d9c266427d81da09f41f343b3858a0cec7a583d108090e361df833b0a050deea92857e86930c3c087c1c90b0a0002037c2c5057e01bc000852d0a6e043a0f3c91b18a6270424881e70b410ce62ce8c528537112c14d40e581ca1dea14ccb2318762bb20dcc1b91182097e24590ae84ab3d84397862883d711240d341b991462cf20d8cd0b157d069e6378421192a2e520c4c3b50666114424781eb037232e209fc8c1010a069c0048b3b027e2a941d58188827f04fc0d3809d00122cec55f83b307522a941c68aec834f04fc0d384171edd069e09f80091676069c55f83a915da0ccc1d98aa516660e7c460836d1c3e02ec3eb8b12834f04fc46090af034e002459d8995013a0eac55241a79ede04fc1cf800916763c9c6718307166904fe56b800916760ec455283a515da0e7c09f89d51ed5062619c8aec827f002459d8b2307622a941d28aed075e2afc1cf88c11ede42bc224833b17d232b476480ef0002373c97640f581fe090200fc8b3167e002459d8407003e2b5c775820705a60a6407a8f6b02632a940048b3b0f962bb41d583350b8a31cc1b88abf23e228ec411911f17161dea07ac8c113f62c4c19584bd116e17040c4825e803f002459d87930e7e22cc59f840d1602113c0048b3b16661c345899209157e103c20884070f2621644fd834904260d344da898f07d63d840d3886d0a8607e400f813f02b60694463894f127a14d425f849b093a536c054876d2122095455280f50261069e9048859063209ac42f897d12fe15340c3837b034a14d40ac80a5034e06c437f43eb90ca44bc13543d98fda02ec1a6926f119212d478742d585aa21ac3b4856703b10f4e3df84f485ab21ac43282d50a8e051219cc8c103ca42ba14cc00916760054203820706664a3a025c04b15ae0d3446385c080970b4c0048b3b06ea27ec1a38015154a19c402588b704bd0a2e73683d283672d740218b3683172cd40218b54829706cc2f340cf8b86062c067411f888e05f44c640f186824a52075ce6f01e103766578606814f1e943938cef09a6352c08f81f7014e20248d9814b01ba10ac07583d910922f8c3e189c681d7052c3d2872719de07dc8d9833910022024269811f1ebe188c7518d4b01d62494145414b8f4a1c9c6778801023e134caaf87cd02950a2e05380dd0856066c14c40eb8f4a1c9c6778801023e3d7c31185bd03ee029c5e1884901d63ce40a58ef91f61052e0fb87a509a6352c275814b05161e0a14cc493053212521ecc681215d0ce60ce8c77085507de3d28727023e07dc19c889c8297047c75184d30f4a1c9c677814b2abe15cc9e641f78f4a1c9c2698d4b205e07dc393889d023f047c54987a50e4e33bc40483d90b5242ba08fc89b0f4a1c9c54984d32662352c1f58df91db228fc2d385a901da33bc2368451073a047c9bb8809010911b644d83bf0f4a1c9c63e84d326621e946a5826304d237e40768de487d7134c076822b1a95029e39680a687cf03b42ea85d9099e037403643c789b2018a0a7c72f029d0f060fc8702820f189408343b99cb634e21d6c46308c20004422880317ce15f43f283eb11a90e3e3b2838f03b2218c2b38072871b07a41dc84170892124c49182d88713131c6df42f590a2316202bc0570b1641543f7858f0cb221b437c82f50d520c6403cc0791305038e20980e31c32547ca9d8d1100da54c406c4161802e0582151c099008622d400440298052316200ec8a30023004400e838880bf05b41ff401d98aa017c151801d0f623ab204fc84b08a10076151805f003a01242db809e8547017c2db801127362cbc1518af9003a274a151d00b00bf0044857862300be1f1c665405f8022017c5a98b6116b61e347948acb27ea382c7598af8803b339415187fb0f5e0a8c00e862718661fec3c59011078e017c0088b5b1e520eb49dd833301ca46c45f08ecf071a0f9a1d6c01116d222e47598b3c85472b2c02f8b5300222da457c82a316b6092c806891f19c22d82151c7af1911017e008805f0c2e0a8a02fc01100be0f04525838880bf448c57c8b2f0f76004455880f923c6017c5a442a38f76478c23682a30759004600888ef0a26010c57c847d1562128430b8bb3179e2cba250c01109f511f6008862f09f50f66021872f10921e043bf84ef09d632c41aec30510f100461ae8af90a262d24021800900222ecc597847d1c2a0f646248ab088fb0d7457c862f13a50d763d787c712120d746eb446783e609ba1f6c72b0b6239f219bc3371c390f460c98c94806303140668030879b3a34a3440e988b203a20fec3cb28f907d62169003066a07d41e68e4f1dae0afc960842308ee07f469a43cd866a400c4048b99101e3f1c073864508ee308c3a7925883eb16a433f929102d646a427281f4855310bc24284811d4d09ce0a2826482d30bdc0d7837282a3400c2d3860f09424abc15482731c9e107476b86910cfe05a415f83cd068603640b083fd08fa11dc0a843cd8c1e))) (q (q (ReplayFast.packedGroup 6 0x4fc0dc8b33003e2c4c3868b350e522304857844f065616fc2e0827521fa1e4c3b289fb02b625c40028031043e126c24e834f068601cc20383ff07fa208c7b0806f02ce46cc3ef400582b624f400284c0808b209c132401f80662b5c0048b3b0f2606e40258275012a038441488271666046420788c5118e007c59a80450b1e21b438186f9063206ac03c404584ea002459d8793037204fc59989fb02b6051449c838f008a4d9c1e986251549007e0dc801e823300cc56b800916761e4c09f81b9009609d404a80e10b762ccc4fd8351069e02ec08c88c90caa19ac16686f108562cd42e38e8907b2056c305893d1b2a2c8a08cc82703722ccc4fd87f30fea230c13940e1837204fc5998d730cda104442d812c812b012c13a8009167600cc56b813f03721e4c599809501ca04640708d730cda1044430812d96fa0d4208cc40f1d2503962c7912081c3002459d879313f609ac178876a812b002459d879310ca1fac3f683cf1669012e072823f07be2afc0258aed067611243b2809501c20e747c8811881c30cec22481b911662cfc070839d07ce34e2072c3df157e012c576833b00122cec04a81b101264dbc4fb8b3481272bb419d84490eca06e44118825167e4b7c47a809301c2298c36f83b281c30cec127826f1d4a3b3c1df84aa8127112447a92df067632b41ce848104de0384293404b80122cec09f824b06fa0e040d78139147500ce04981a7167200cc042401f803e3a22019c033166e024c59e80e515da105c0968e87166a22cc65d804b167e081c58981fd0261012e0dc8b330fda32ec025868a825b105c19a8033166e024c59e80e515da06e459981b116260cac09685c107ca02ec5918371036a081c65d8b3483630254076412d882e0cd401981b1166e024c59e813f01ca2bb40dc8b3313f62c4c19585c101760dc41b6820707960f245528abf0ce2092c13f8281062a0c5c09683c0834f024c0d390ae8383105c19a8371206a0db20d3c09318120212019c093215e024c59e8009167604fc0728aed0066069c11f8e3b1ea21a8400a8298834f03940048b3b03722ccc0198b230912136400a8ca68067002459d803301cb024c59e80e5167e11540d38f6a81cb41d4049c1931672145c59f809306660b8c0e080e5047e07cc65789f7138a2cd46708b368383024c1da851703722c8c7eb85e701de32b407e40938a2e2cfc57681c10eca024c11e865503f622ec58081f5040107ee28b81c101262cfc27887b311762dec68e8b00812707043978517167e024c1c581fb044a227465780fd0e5e10b47b082c708960a6c21187fd16e107ee0dc8b3316461dec78340938a2e195404981f503f5024e216851715da0704049872f0eca2cfc1a38b130402089444e8caf0b8202ec2b592a525061d3c45d8b7108d20a6c58040938eca2cfc0dc8d8701261954219820112da089619a88b084032c4c0dc8b3316463f5c2e083e5179e0e4437e41c195da145c59f819316722cdc0d888250382382c55f41c18a2e2cfc0e08b351e4e3f720e0c1c101760f2428b8b3f03623f740fa8ce3040e1cfc3f5830b19f907061e48517167e10b41b683351fb906de0db849483632cdc0048b3b03621e4c59c41b180122cec59b878f0f2e06c459a4193885a37b2072c3b5050638cc0fd40e186ca4b7c1628c58812b038495780e1012a113c04240e1a15e03f459f80950872039459b81b908922bb41e880e11b9a44540e085e481c3006407e873712c102560048b3b01c22cd40728b370f1e064c59e80950e6e080447d882310721dac59c823f1976081c0788f6e840342bc0c9d2af01ca064c6468b3883272cfc42c8fdd1f9a3d8472a9411084e057a070c20101c20af458040e18402039439b801900122cec1a08fcd058e3d8472a88511ce2101c0c9937723660dec07084d506ce1d8456b8207044a119c632839d15d90806072873700322cfc7fc8b011f9a3d8472a819302be46cc1bd941109aa440c43b8e9707ad025604a8f611caa070c0c9815e812b025407281b91602080412e82bd916e4abc59e425d8b0a50443744201907207ee7ee8b3e812b1cdc00c8095040206e40fd90410dc507ee7e692af0109039639b80190586212412e8f511b8e02540fd82bd09121e0419e8d9f0a02076c7cb850701ca177c465948484bb10e4161884904ba0cf45ff8b010a8a4abc161433d8586212439b80190af63d1c6588daf0aa607ec053878101ca141c2ef425d858607dc57680091676122411f825d157e0ea41be42c3a15e0b0c21c81b9167e1cdc00c833d07322bb41f5896111610fae6e691150bca23a426c8d1a8733006497d8dcd222a179447484d9104636da19ec1b900320e7c1e88aed067a09a497d83991b9a44546e843d180122cec1d583a9074a2a9455f8ad7085a088c0fe42c3967e22cc59e88b106820b1c67840e581761cdc0048b3b166a00640fb884907a23d44350809503f60b0c3c4878118b2136459187b3157e032456b80e50bd50f46424873700320f4404a81c903f64a7c95943d19cd60f444818f6b16790f46424838d889e3f320fbc1b907a200a4293809b081a2c0422f81f706560fac55283bf25aa0e347528d270afa09a407695090e62131425943eb8372026c59e81f706561034580883f16720fac56b833b08be3a0c55f800916760f440938421166a) (ReplayFast.packedGroup 6 0x9b42444035800a2cdc01a804b164601cc59f8045009e038445d8b010f4e06f40e4841d1cb20d0c27b8bfd211a0a1c144848e81c300d4022804f037a07240e18005166e012c5918073001200cc0dc90d9160210749038a331cb2038444d834307ba13dc73a404f800a2cdc01a804b164601cc0dc86e909f2277a022c0451672001459b804b059e2c8a022c005166e00d40258b2300e62cfc0dc804511621cbc07e86e909f216142be929f17fe372402740fd800a2cdc0198045001200d40258b2300e62cfc458841d089a070c0de81c71cb2481c519889b01c2421c1ee4045966a001459b805d00962c8c0028b37006a01cc0048b3b0f3200cc56b81e115da0e9407e841d003e3fe439788c103722ccc4fd8089037a481c02282bf024a084c10d812f0f9e393c32a8ed700162c4a097c4f70f123a84096c295052101ce9128c58809700d40028b37037217843718903236a001459b81b9006a178437189031b8e001459b81b90bc21b8c0fb8aed00122cec0198ad7074a0df411f8459041216042444035800a2cdc0048b3b00662b5c03c8b3f025a00d41d78abf000a2cdc2f98fdc806b002459d803315ae001459b812d006a2c8c03c8b3f00e623044fd804b16721cbc7ee83df083a112419d85f314660ff47b092c1157e08d4037879f025e1f7c2f380ef073a1ddc8468b3502630864092412f80122cec0028b37025a01e459f803315ae3f742f98abf0fd620249048b34825b2bb4025803315ae002459d83a5000a2cdc0398079167e110401a8b2303722ccc1f288bb160210744fd8b39025a04bc59a80830262195446d92910fd605fc0ad81f90e02218c4158bcf0419056e10d8b9c82630e9422083e5140a1bf42c68187026207e41af923a826306140c18350825f00140538b36825b01cc0048b3b00662b5c0028b37074a01e459f8441006a2c8c0dc8b3307ca22ec580841d118227ec58991d7179e43f4072812d166a361c32a81d4825b0e9445d879904360492072c1f907421c02025c005166e01e459f88bb01b62c0201ac005166e01e459f804b15da22ec01a8b00809706e40028b37006601e407290d91602112420e804a82333d846e440e18926123c48c82fc80e706e40028b370d4201e47eb8b3f0066038457680e521b201cc58040e5800a078459b40e1800a2cdc3508079167e3f740028b3703721a8403c80351fad01e64818e6a80e7001459b81b916663f64350841d006a2bb4224804b8676095201ac41d000a2cdc0048b3b00662b5c1d2801f006a13e427b8044806b3d8465783a50e5e181c0778381047e1e243c28035037e0ffc20087db276214a2022cf6106860ffc1fe816d058a29ea00fc72f08720a6c5d18b70800b002459d803315ae06e459989fb000a2cf4022841d00962c4c03c85e1003e10e4227844905362cfc5768565074a34041be825104a601cc35981bb21fa25741089277166a361c32a8bbf1ada0412039c439083a37b416b401f80962c4c0dc8b3300122cec0708b390f26001459e8079008a10741ef803315ae27ec0398f61167e32bc412801f05ae1dac87e82f701ca2cd42e3905502de262420a8875154a282457684431c16319413582d481cb06e459989fb1b0e3be439486550936385c37e86f9177e2bb40d4858d0235007e59f8b1303722ccc0048b3b16721d944fd86a10d661ac40728b351b0e3be439488090caa126c2a08e17177e181c57680ef074a007a072c6a1104a2c4c0dc8b3300122cec3c98a2f09b217f4303861901de2a9472183b1025e1bcc37a920510c503860028b3d01b6011203cc005167a011406d81b9167201140028b3d00f2024c59f8fd705ad024e20e8903089e45a447a8bcb1b1901e60048b3b00962c4c59181b9166614bc3c98005167a011420e83df00662b5c4fd814b027201e459f8903185a2cd43b5827705ee076203ccb2303722ccc0048b3b0f26052c02283df027230dc29789fb1e0e1dac17b811d06e5012e0028b3d008a323459c92af167e20940048b3b0f260f7c0dc89fb0ed61da426c804b16463f5c26f91390bce04740b482d6809706c40028b3d008a4abc59f8c8d00660544305896305ae10e402583430bfa306c0e3833b284d012e9608ed717f101160228b3500122cec3c7803315ae001459e81b9166627ec0258b1300f22c8c7ee8b3f1206024c13b8c29012a2bb422a8e61077223d40d281c7104607643b58249047e060455f4095874e0b02049c005167a002459d803315ae2c040228b3503722ccc0258b1300f23f7459f890316461d944fd8b39132a200c41c83a50582018421d824706f901e60028b3d01fa01ce4818a8720c21d9a025c005167a4abc07e4045800a2cf40228903101230b46298bf109a2127a022c005167a00cc58081b921b21efc23c403192064cea002cf6b11820014857401f82360e02002c00518122ce2002c0090372230459d803315ae2ccc3c9801f16260cac87e80050b1e039437c8703104e20a40d585ed041900160048b3b03722ccc0198ad70f26007c589804b027e230419590fd07be1d944fd800502de2afc4bd8045080e22cc59f844f0b8216fc7b0834d13c20ad41058031093a01cc6cc8092808b27ec0048b3b03722ccc3c9804b027e43f40a28bbf0eca450c345834f008a085424e80728097103c3fa868a800b002459d803315ae)) (q (ReplayFast.packedGroup 6 0x65c2029545058a154c32986a11aea179c597404f808650ac39a853b1742013c0e3829b01c6004a03fc0432856021c051808100fd028e93681830cfa10a2040c0bb0caa287a03fc197008650ac04080870caa2c7c021942b0e6a14ec5d0804f053601fc0718d7501462cba071c2c529761584a75407f808650ac043804f05362e8403f8405058a35d2051c34317421a842f285bf09b20a3a03fc087032e2cbc021942b01722e84027829b07fe26ac03f404f97421cd4021804f0d8a3f843759336810f065c021942b0ca214cc29d834325462f72040c343017101fe0cb86a10c72179426c85d70a5202e2027c011215e065ca15885916ca284c04585651076143429c812f139e01fc5a98653165e195492d8acb0d421b145a485e70df203bc04091eb1dba355c0bf87eb163e1cfc5fd8217009d02060088b6511321cd405c80bb0b82032458f808115c501fea1590af011604bc0cb85390ca61b142bb86a1165e14344e7807f15f2021c44c87350246179c5e780ef156202e40718d510145021e00890af03a250ac045812f032e14e432985810d422cbc2868b53139e3b746ab87eb02763744043413b80222d942948d31096a49bc5ad4087963e42bc4e791eb033e065c29c86530caa02e46fa8fac80ff42bca1580871a2201fc000853917fe065c09d813f0d8a194a09fd42b215e021c688807f000214e45ff812f165e4e6c2f380ef193e50aa09dc16b290205ca097c1971aea3284a26873502e5048e597939b0bc9021e19d808708ba104c0b893a307fe39548d086a10d92071c6ba819707d2229c59790f500da15742ac85e5014700440cb81d109b2175c051851d01720524318407f858a116c03f40fd8c4a13f2008c0110476227c45e88bb000a010c063409980860012047cdbf0ff213a423a8c1a80cb17f423a8602803b0e4c180401180220a8c00e40118022099c00281c91e5e004448a808f17762e64032819508061f3c70980fc80cb00440328b99122a023c0ca8bbb0f9e100404c80fd84ce056a04cc84f035101965cc8915011e004460a8065177602641a188d107ea0a6c29b87e881830d7499784008133226409740659e5e2eec5cc8b97032a511a008d2b1002216a40e481b0802306d40c28f8b03aa02641a1896102ce05cc0b687d91ce20ff4032801108321a1a008c0c101fa1a44459801081fb4a7434d40659f16075404c806512c102660ea81851f221cd41fd80990fce128c07e914921c903f60ea8f9107f61cd404c87e7094614c47c581b9066a048c07e80050d3605bc09f412383aa3e441fd873501321f9c25183350c3e176c8ac8c82813307547c883f107f606140c891490ac22e6403682e50132048c4768921036e05da04cc18503aa3e441fd819122920cd45cc80110132320a091c0110d3622cc0914099827602620c8cf91066a075426285dd0baa06446ff41d5836a06140fc8f91066a07543e7840118ee07dc26494ea83ef17742ea819d1bfd07560c281b503f23e440ea81fd03ee3c120fdc1fb084907de26481f700d907f67c58185036a07e40dc81d51f220cd4641862722b207f410082bf058a1f6c03684c90a5204ec2c18c89201a21dc3ba885684031cd420087e7180e128c2ea41b983722e920fec4251f0e07ee4678ed7057e10020eac623030a06d40ea81f98686388c4b041f791320d0c2518e7e83ab13147bd41b5830a3f340da82bf03aa188c13e41d5830a3f340da81b9000a0afc76b81c9916a0042032c0a900c906e616282bf0826220493680010afa470c1f183fb1d5d06d60c28fcd036a06e444c94b1068506e67c88173080906d60c28fcd036a06e47c880a9080906e60dc81b5030a3f340768899066a0d0c3f484a30baa189c64190e71ccd06e60da81852292072403681b905d62e641fe84010d360cd48ac90e683734a8c5fb41b5836a06e40e4c5610aa61f920dcc185036a45247e680ed25624a8c34d83fd17ee187c1a18e1913b2176a0dac1851f9a03b482740658c4601920d5c53d1b5e154c2ee4185830a0fdc0d58f9102e60014227813e83573e2c22785a9256242ba0d4c46308c210fa0c2c1852562069e22790ae830b16a47c581838b520a6c4e785390cfa49b432992a3057e0d2420188991ced05be47e842481e31cdc078415b800a04fe45c80c0825f1cd43e98167080503f62ea8dff0bb9038611d8b0a818f03045b340839dae09f2039c2072099013e0a289ae808b1cdc6c4403589da0002019c72b1df5002641c88ff075a23d2002c035167a001459b8009116e2c046d390ae8013001459b800900e600d459e8045167e1b8445b8b01164607dc0e481c3010e1a8472a88491ee64d42004c035215e2cd401a8b3d001200cc56b804f043222dc5808005166e2cec41f8eeb1671013e0198ad7006a2cf400481b9009e22dc5808b35008a0694350813f000a2cdc59d8b3313f62afc2f98aed00e62cfc370883f16462ce406387ed1ae62e7439e82132ace470416e4073806a41d2027c009037200d459e8005166e2cec04188b7160220fc16786e2808b00d48578005166e011462c885521ba00d459e88b7000a2cdc0228c5910aa115c36f8035160220fc47a85b300971cbc162800d12c24da492181770aaa53aa022c1b9006a2cf40028b370dc6149c6c682090b0222dc580805d000a2cdc22781f71f9a) (q (ReplayFast.packedGroup 6 0x95a04bc00500c613641a18db30efe122404b8cb715f1025e1ba87b304d9021e47a90ae80f736cc20287e508c63c62006c0430d42004c002802700420214857815900f6225c39a80a9001a1b7c62c86cd058a1f9429281ab065618d2006c013000a22d40428021004e01ec39a8043165e00346e7407b8fc201bc3ef400d8022010c0e18029004e00840098085215e02dc054807b0412000409a8d4d0e161184162800d0e1e1c242ec87e51f4a359428d85190f920a8414b831080f7004401080a9002602141a180ef000a22d459780430d4200a45a9802716ca42bc04585650afa1b440ed87e516b60fe41f9807f15f201ec1cf83a506da2b8a03fc39d193e09ba03dc011010a24b400288b516ca018c26f80ef14262f3c1538257023a2ac4565936f27c6424417d8ae30582303a025c3a518e62b8a014c013010a009c39487e1058a42bc0218c590051010e00990af18160212014c0110026001445a8b2f16ca021485780270e521f8401087df00de31cc57182c500522be41d2844f0da615f449682091b5e3124558804307de1d843ac8a3f053a3a62021c7291cb2101c5ed834e8053113c1ba833b25be392c0f28cb714c62392013c013000a22d404290af004e46cc020841b05f2369c021833b0052093c72c92a08087004c8578005116a009c02080851b4e0be449680210086437479b404398b24d441e38b2e804f1fac0098085215e009c96f8011002642bc042833b000a22d45b281e503d624b4a208be9193e3164077804e804f00440098005116a2d94021933f120a2d4c3f58af900fe012c03d8001010e004439e8013000a22d45b28b9d034a2cbc04290af004e2d6c17c8da7125a2ecc0e1806306d24704ab3828b18e603fc57182b314b5009e0088005116a2cbc5b288bd20ea26d44c7817d131a111c1be837f17ae512c07780271562272c565407b8026001445a87eb00862be403f804b00f642bc47a88fb121e149a025c01100f624140098005116a2d4c0108b65117a02148578caf17160004162835900962b8ca208b5b074a0c8c188823f26de0e041be81af027101fe009807b215e022c03f8c5911f501fe00887eb0086004c00288b516ca24145a9807f1739021e1d283ab15c6020600a8ab080ff022c021801300f642bc03f890f11f101fe0098005116a2cbc045808915f224145a98021010a42bc4968c4900c60f941b48ab109b201fc5ad872f1b4e1dfc3d98a2280ff00445978af916ca284c1d380f5002a084c571407b8026069c042404f86d22cba021c013010a2f648574027800a22d45978bb32382284c5978c29023900860098085071a42ba009c0432856013c009834302e60b1c39b80210fd23bf429c829a8043021c00880432856013c0b88d11120a02043198013068605cc459802700fe008413c807b0e6e507c00083071f75009e0b8816b004e025a040c04f008650ac0098173068605c40b580810146025e0c684b10c92025a051c04f0102010ca1581711a2201ec00981730e6e0d0c0b5863300fe4cfc01080970fd61f3432593170b0a359c5068f56812f1cdca97906f00da000472f8fba8043010ca15804f00f6004c0b982c70c9212dc010407b80225022010c63300fe010ca15804f02e23444482801302e61cdc1a18799004222cc39f820701e23eec11f809700f500860218020810f010c02782ed0101004e00880432856013c0b8816b0c6614ec2da808700fe004c0638b6908e6038c325810f10463444482827903a61fb4051873d036612d4426835a821f1cd4a98946081c700440218013018e18cca15804f010e01fc239853b0e6a05ac31d8cb31c3209e4a4482c526d21fa45ae882301471fac2da853b0e6a045403687690abe442a009c0110c66010ca15804f010e01fc2da853b0e6a00640b8816b11662d940408bb919661fac70c8905267e1cf425a84b31f5a13640098a2f058a4da45ad407f96a622cc0c5404f8086013c17680a2809f010ca15834301c601fc5cb819717ba0bb4027407f80860bb4071804328564a8c2998bff00fd038e021942b0686038c29c87db05361012071c0432856038c329864f032e0b1c2358c77172d038e021942b0686038c2c28f0d032e0f8c32a8f7924da0d2420282c51aea080c19680b881c70afc8d08403061e0bac3f38897021e194a040c043285605ac32080e302e61cd404041158e7a12d42fc40e38c82010ca15817102d62da41a082c70e6e2ffc2358d110ac231dc3758b6100da26ec5a982e91ed208fc03e80979eaa33845ad404f81c6010ca15804f02e619045ff404f808650ac0718343022a06840cf8681172e013c04b4115808650ac03f82c70e6e3d8a071c04328561cd429d80a302d602060b881150022010ca1580a3010e18ec04085b50a761cd432a8b65267e038c7bc8675163e16fc25a85f92abe2d6a071c043165e16d49cd85e509b2175c2628a968147006403f4081803201fc29d8735008650ac0b58171010e0454040408782e205ac2da853b0e6a06349fb94bb00da2844000408180222d84021853b0e6a50ac5b48b6516a64cfc04085d7096a157439e806d0fd639fa040c4d909ee28bc5ad407f808650ac03f80810146013a040c197139e194414d85330a760d0caa2404f81de065c021942b009e020414d85391942194c6e78b2e8103010ca15834301de) (ReplayFast.packedGroup 6 0x24143c9804f0ec200440098005116a2b8c857800d10922d6c4118b65009601ee51d8aca8097081c025404f9ce2118c013885110461da426c84b31fa61f6c0df8400809700440098005116a2cbc5b283a5215e003442480851ce2118c013802116a601045ad8839120a1e4c0d2882314260d4c02780c50b962c7a021c0290032004c00288b5215e003442480851ce2118c013802116a6010444d84a50ec21d643df83c4807700440098005116a2be401490af001a21240428e7108c6009c0108b5300822d6c5b28823080e010c01d84a50ec2081c51d8acb0462012a01dc013010a00ec95180290026021400690af1ce2118c0138005116a14c425991c509b213a45978bb30bc900ee0148013000a22d4857800d010a39c4231802700422d4c26592a28053004c00288b5215e003442480851ce2118c013802116a601044288343005239541ff803b00fe2be403d82f511ee121c0e5407f86860e741cb826f052a0a243ad407b8022004c00288b5165e0214857800d1ce2118c0148e55014221245ad8b65107224143c981a51046284c027c76b0ed237cc12982408077004c04290af001a39c423180291caa009c6e98dfb00760482014c013010a0d0c857800d1ce206fc0b68011002642bc006884f010a001445a88491ce2118c013802116a601042588daf1ec2101c5b28761040e07cc115839d2af5009e44b87370e6a05b40fc40218026001445a90af001a21245ad80851ce2118c01087cf00fe0ff49bb8405080e01ec57c8043004e013c0b640278026021400288b5215e0034738846300421f3c03f83fd10922d6c9bb840500f62be402188390e72490c175806d02b21f3401388511fa600a203fc011001a1f343f580270026001445a90af10922d6c5b28839120a1e4c0428eb50a51017e1a1805e8043009c0104043802201fc5b240278022004c857800d000a22d44248b5b16ca20e44828793104613646204021802642bc042800d1ce2118c0108343004e3d8402f4027802200840218013010a0d0c00288b5215e00344248b5b1ce2118c5b2802700f62be403fc3a5082e2b8a013c4070042004c0428343215e0034738807f004e05b41f9804f8022004c857800d000a22d44248b5b10462d9451d936f159608fc10282070446012e1a78ae2804f010c0098085215e003473884631caa028401382f501b9009e0088013000a22d4857800d10922d6c5b28839120a1e4c73881a51046284c01340438022004c0428343000a22d4857800d10922d6c5b28839120a1e4c7388463034a208c5099377037e0b1c1ff80a11bf601fc013cb2f074e0572010c013000a22d4042801900421f9c73f802700860fcc025807f010203bc043892d0c52013a043c01304bd020600990af001a21447e980110026001445a8b2f215e00344248b5b16ca20e448287931ce206944118a13117a41d49b7825302ba310407f84e1023e0dfa03fc013000a22d4857800d10922d6c0428e7108c62be403d8011002642bc00288b515f200344248b5b16ca39c44278823038e44c49b7823f1d9d012e0088013000a22d4857800d10922d6c5b28839120a1e4c0428823073e012c57c8d7f1d49012e008804b16c9010e0088013000a22d4857800d10922d6c0428e7108c621445b283ff02b206fc0b18fd300da01ec57c804315c600a41d580808053004429f8013000a22d4597849b215e003441c890510922d6c73881a510462d94509802909c2130c25985ab181e4dbc129811d0236179c1bf80a501860dbc11c407b8022208c5b295610739010e0088013000a22d4597849b215e00344248b5b1ce206944118b65142600a427084c3096616ac607936f023a488408d40298022004c00288b5215e00344248b5b16ca20e4482879310463102013c0210026021419a833b0a52009c0098005116a021419a8ae3096a226c857800d1ce2214417a8fd30bfa04445588d850c162c7a013c011002642bc0068849000a22d457c8ae3107224145ad8e7116ca284c59784c5181e02548e29196804300440098005116a42bc006884916b62d9441c89050f2602147388463034a213c4118a130fb636bc257802107fa10041b29207066a05640df8af90c0e2b8c597936f04a2094c620815d01ea488405280bd163e02ec5e08ab0804314c400992a3010900360088013000a22d45b2802700522d4c03d87350fbe12a4006878b0f1e3e245ad400d8086004c8578085004e01ec39a87e1058a316436987df0afa08240de8463057e14c403684a9000a22d4010800d16b61dfc244807f0836396203fc33b07de04b4136400d8022010c0138013215e021403d87350fc20b1462c86d307061a8400288b516ca2cbc2f3892d00c61f7c2be8209034a080c25782b1093600340148b53142630a465b8af901fe04743b5889d066a2b8c1d28c8b0482084c0f8407b801a010c3508013000a22d40138021010a42bc1a18db30da63164597807b0fbe225c2f3807f01de2be465b8e4a80ff001445a8b2f010a0d0c2f38bcf01de2ac405c80bb01b20cac50f407b8022004c8578085004e010c006834300f6001445a8db318b22cbc5b286d3125a1a840148b530042284c3ee857d1b5e14f410482031ca2118c043806309b2025c5ad807f09be2be45e78ab101462b2c023851b0a3a18943e28c0f065602d448240a38752))))) (q (q (q (ReplayFast.packedGroup 6 0x2be45fb87d080fb1f14197808b0b32376c25340318266011c19787c5055e07cc42c90e31a5a126403094c703ba210a00ec07f1c8a0044023839f003a0cbc3e28133121a03a469d82af14ce266c03e81f324ba0664409943e803b0074006402d97ea07f200ec07f1c8a00740e686d7002e2bbc008802d023a048401892af15d100c604c807f0cae1bf468b86a100b201e4579402d9206078c04c804702761efc01880b3193201b409e821f0ab2148c28e875d112e226439581470282354c0bc80b8803b005c5778099003a02ec0168fe3023500b6957800c803b005c5778011073e26044ff861901de0da408f40178022011c03f839f03d218ac081801d02ae005c2ce81e7005a2bec48781df09260ca40ce92a3086d00b646f801100fe00741cf8103002e16740f393a6803b39140818017002218ac1cf802d003a0452016ce4503e21b4c71f401d8c5607a400e8329282a246c76a8724803b125c48d9414802f18ac1cf8011008e07a40ab8d1f038a33cc0868af3029a00b460c851b002e045436580ab282a01f4191891b26ca0072016c011073e16742cb8001005a0c8c08a807d003b0ab415283bb282a246c00e40178c56011c71c85210a36067c2e987bf002e35420a6c011008e18ac1cf81e91a3e0714679810d15e613b42fd800100fa00b41918115055a141473c94148207391400881f7137a20bc284813280b3391408f86190022011c4f58acf073e171c0a681030e0615a42c785c1019a0d2c19380590e82216c4d384bb09c61da2081ce45073e040a0a6c6fd020707345ef815681eb391400881270dae046c4128e6d105a03d40d283e500ba2bca07fc16b000903d62f285e7020606ec1d280ff12ae308483980ce815b046c0088e450dde0e7c2c48b6b041202240ee85a500d2156402380f5038e070c0a68e0d002e02b46b8800481eb39142f0824701de4dd41b480f4841308242bb85890dde2dac12080111c8a011c123c11b073e35c404c81150d5a28143808655039a428c07a4209823616243778b6b04820044722839f0bc21694000820900d615640238323048e3a9c28a8153180a35c407a42478dde004400083231c8a011c9e68b6b073e1efc156830d060a1f92120c5e10dde03bc12083a512f2179a120c5e101de353c2f340f38d4603ca11dc347075e042a00cc0190e6213dc65784b28303098c0c04235874600ea112c72b1e21087e3968ec4836306fc0d8421d9bca087427f415f832a057c11381b1836601b20d3c1b1034e000210ac8d511a606cc62942118cd22a3a0bcc1c302f1082e3128cc4804b02fc012420586ba09b43f087e90032203c2be81ca84031d643b087bf147d07f650e800083d707ac57181f9916a02620fbce450c5a00420f8c011121e115c19181de83d707ac568844f120623dc47a88a305ea024a0f6c23f01b907ae45e809883bf0e7c8fe8e4483b7170432a828480a706a4083405180a601420c2c4490309023e305808e83071a240c1417780ce05da0eac7291bed0576481815c83a7019c9fb41d18c661a5a0afc63302bd072e319853c82f318cc0bc40058ca200120e4c64d000905ce0b98004837f1a1400241b98c8200120b5c16b000905c60b88004836f18fc00241b58cfe00120d9c683000906c636c8004835719e400241a98a7200120d3c6d50009068629d8004832f14cc0024191832e00120c6c5af0009062e2d4800480a301441b7417582ea0d420c2c3bf05b100f63d9803c811f077c047418391963aa2046c5ab011905f61df89e482ef0baca21416f8f1e1cfa0b6c06b0a1502ce3df80b2815f1ecc0574025804a0c7a011c02305bd058e312833082030cd4080415d885a25920adcc771da105664818d7882932404181413f8e5e2dc209dc7bf279104e61e48a2a826b1cbc9b4412f8b4e07b2037c2c700dd021e61a8086825b1a448ba41238e6639ba090c99d00fd047e36d804a823b51c4013411baa02010a08ad3eb018d043e7e080c68217042c05041078c96001207ac64f000903c6329800481c7041c269862515263dec67c40dd8f261daa008c011076d036600882b8818700441e140b78022147a003c011000d02d600893ca81530044a2e40a380224fe2050c0111591025e0088b46810f00445074085802218c2040c01107b901fe0088af680f700445af404f80222d92025c0111659010e0088b1c80830044570403b80222aba014c01116b1009e0088b50804300443e4401380222dba004c00d1072002447f8803188e36c42178c5311ea154c80c400d802642bc042800d1ce2214442484630052006401d833b00420e741cb83bd04dd00860098005116a42bc042800d1ce2118c013802116a600a401d833b037e0ffc2638013000a22d48578085001a39c44248463004e00845a980410ec2004c00288b5215e02140068e711092118c013802116a60104014803b0086006417382350eb20a3414f8ea480870cec00c846307da3a2c28884a50ec208c47208ea506c212aa01dc0110052004c00288b5215e003442480851ce2118c013802116a601045ad882316ca2be401d8043066a38bc1fe8163057e01b42658761046201ea021c013000a22d401490af001a02147388463004e00845a984c7002200ec0218013000a22d45b28af9005242bc0068849010a39c4231802700422d4c0208b5b1072) (ReplayFast.packedGroup 6 0xcbc02d80fd073e02243e280ab0266129c4f1888f04b2531c2c4801b0e520c749308f230e8901f601e805b1bce0042030c1a10e6a1f7a027c011007a0cbc001805b01fa0e7c04487c5015604cc030804b094e278c447883104b2531c48c807d0b3e013c067926117ee02a2067c7c50276038c03681e301d1012e0ee80d0807b003402d80cf18a6236c0678003009600f408a404b98a602da01ec8b90022033c0df806d0652237c0258c5301fa016c06a804700060e7ca9a803d0146042408dc10719be03d2083c8990e6a05cc201403d808e1ecc5fa872f015e4d04000803d1d31012e0678c530006004407e805b01aa025c1cf813b00da078c6c381bf033e26044ff861901de0da402540cf8006033c083805b1206393c051410990623502059c619008e2e7c05940cf820e240c0678114820f3fdc0d980690006038420e8d6a81ab246c06a868d06723812045c0af032e40fc00281070386022a07ac2bf1cfe0a6c0dc94ea817319a4332841502f6261a057c72f109602e200bc0170fbd0226057808900f9035648d953311ba0ca476a40cf917206ca00bc19700d9000e0018017074a07ac572805b11762b440848ae3083a236c45c81b48007005c1d2811d002207ac57280fd0006429408680f48007046c00b83a502122b8c0f58ae5023a1b5c45d8ad1083a000c02d80fd01ea22e408f80d500da005c1d2801101fa0e7c19480ce8237005c1d2811d02122b8c0f58ae511762b44001811b01e9047e0d98e4e82370e7c00880fd00b6005c1d2841d11aa123436b80cf808e043415681ed15b9000e00b83a502122b8c08e811b01ea178436b8017074a07ac572805b117622e4568841d023e2b6409a90a5002e0e9409a8add0f1607ac57280fd024e048444188e90d6603743b482530376255c61084e30006127406741358f660042090c017074a00441bb80dd0f662b7207ac017074a042457181eb15ca047402d8ad5117622e4568841d023e2b640388f0701ea0de4474411f923606ac46e411d8022005c1d2839f001a0cbc0f58ae51a2644f2084c017074a07ac550405b80b603f600b8e45046a0102045c001256604d202dc0fd073e042404c808b12062e6402d81e30926113c070c8bd01c1022e07e808b0211044645d80e0821303f408a800d117622e40708b9900b6040e0f180d5837e035207ec00d002e0e945cc805b03c603f408181bf01aa2b42081c1eb21a103f60f588b915c903560b58b970346064406a81a1000903a630c8047016603440ab80010242067452940d1822202ce30c8f02815b0ca41759532811707e402740599b0e041c0cb8c52809b05ac0e44031832e041a016c8bd117624ea00ec4310279005e00b801d022a22ec4598ae7083a2be200bc07f00621b5c7228017003a04540088047005a043430c8af30f2620949d38059009a12d43b484d90116146a026c031003a01fc722802d274e01340a88ae8809b01fc7228011005a043457980310dae01340ee81e3003a045441280ad023a1e4c56787410696170a045c1090b490166018801d00fe3914008802d021a005c57786d7009a07740f18af3022a2094056811d0f2618642f0804709da022c28d8b6b0aee181409b90cf023622e402c818d0caa041a045c031003a01fc722802d274e054403f8e45009a078c00b8aef003a04540168011021a2bcc01886d703ba2094056808b00da0b2c2b2811d0f2617844f5811b09ae0164110849b22221da2045c4ed0116391430c8011008e16547c6851b1aca157445c818d034e041a056c7931c8a18640088047073e1efc059917701a21364000832319360ab2016c07f1c8a01340f181dd0022011c1cf80e902761efc059806d005a02b2074c07f1c8a005c4bc811f009a078c0ee81cd00621b5c577801d022a0044023839f023a1bf438086550b1216340748af30f662fd400084ef2522148431288a081d3209467088bb0206179a026c07f00621b5c7228017003a04540268af30f26209407e811d01d2047c4bc85e71176338489c810382d223a2074c01d274e03a403f8e450022011c1cf86191e06055c08181219c1a0582081c07f0062054472240fd809a03a403f8e450022011c1cf87bf0166294c05686191e0603449a340ad80221efc03f80311c8a005c5778047023e25e407e80ad1b761792026c07f1c8a005c008810d02061364026410380fe3914008810d0f6600c400b8047073e040c3128cf301123cf2081c01d00fe391400b8011021a00c45778115023e1ecc023839f023602b40908f0681d301fc0188e45002e2bbc00e81150022011c1cf8163023603a408187b3021a047c02680ad1e0e1364090c51d01de12d48a889fe8207007403f8e45002e2bbc008816300621b5c08a811d024205fc0238acf076227ac1cf8af3274e24a441285c7145e33840df905509b2040c08f89790bce23a40d782f701c9040e30c818d02ae30140028d6516d6146a074c01d022a22e44598af9037e361a05cc1a90fbd00c603f8e45002200c41cf80b91026003205cc13b01561f140998047065e0abc0f983db111e24642cc859f15f202bc03694c703c6123c20d87d08063004403f8e4501560e7c3e28133008e0cbc15781f31d4e49844eb943f006102ae09987c5065e0c342538841015d00c60188133008e0cbc3e282af03e651e42cc80af298e)) (q (ReplayFast.packedGroup 6 0x1124678404b85c6081c854842d176a088c025802f160e22e40b787eb021100be22481f5005d012e77092f703c2114c1e6402d805a012ca594067831a41e2025c065001500b645d802c806b044c037804b035a00d2016c0671146002c0168799009e01941df88c113de2b44038823b27da0492038cafd13de0dd407186e5160e13644128ce104ee262c03794cb15fe23a40a582f7088901be1308619195e2de2033c00b00ca174202ecc532521013e45182d0805b002c451804f005a2d045548adb162e032c7f188bb160a00c620e844914660cec7b092c119e20b140378030805b228c027800b005a436402e8065883a1124519833b1ec24b0467882c500de22e4018c17102d605cc0c88001173201b439a87df0b0a00c202ec10b27da50f454f8e0f15a100b6451804f0f32002c46082d1026634140b088bb016a2a7c5688afd160e35b42e380b88047169c011860b21e6114404184ed00ce023434c4023877a182caa58e2b0186023200fca3321ce0cec5198449083a3d8496080ed1dae4a442ee84c502cd002e01194910016008ca59400b803e00dc011802d00ba228c0118799188a0b44460800b21b24fb4a1e8ab915a231947f590fd0729002e45180230006007c0938799188a0b4402e88c107aa22ec5688afd024a2fec87e82130436011c005865501723fdc493873d0fd6236c08d8431090e1ecc05980eb01a61104072405d8ba2008e00f803700462d3c50583df1182000c56f88b901fe03640988ac68047008c0b080d9003e22e402e805f0181008e00f802302c21e641ef801f118201c46228065156e04c45674071883a39941c5918b17321d3c1ac81011a060a6c0af88b9020e337a032c8a3003e0584168879907be049c4608c451172009402e805f026a2fec038812521fa019410d807500ee1ac40724071810e2ad2032c7991182049487e821904362b1441280fd074e035422188e880bf2e643978e4f015e06cc07a806c80bb10740814023806e000a00fc01f2922007c011802d805a2b9a011c0231146036400f805d0246036445d8ab911720064771953880330634397889d1b7e3aac0d084f70032143c032405d9f86230486c8b0513de2b446998124803f013400f88b90279014620e8f61005d007e011804d028601744518023009a0144356801f00e24e245888abd16ea2a8a00fc8a3004601340288fc30e860f7c4608147003e2aa456d8ac322360594707401f804603647e1874307be2304078814700ba228c011804d00a21a9c0408fc30e860f7c00f805e828f01744518023009a014435380811576007c8668a3b16310176011804d117204f402e8b4f15ea2b1c58d8adf16ea2ab209ec41d066a03ec06881bf036601b415f92c11a0611dc6c8405d809a008c7e180d90e860f7c460814300ba04f40a380f11551051e5e78abd15aa2dd4593414395e22ba45678a9d156e032c064413d9146008c02680d900a2020445c8fc30e860f7c460805d003e030402f80f1953604c454c40c1969a2094a8a405f80be2dd4043d0a514762b7202fc8c1158a2ad493b8c2f017235b200fc18d083a3f0c451872f003e051c7b080871eb621345e481a702e203c402f4087a4ca0bfca3180c080bb1d0c4608b1715a64a6c092405196822bbc58a8aa715b22dd4560402f866a2e549609549038100960da80d080470584a4881611146048c45181610046013c09e808700ba307435886b30026479445d8d05160a2b9c54f8b07104a0e9c3b5805104220352011c1612922228c0b0812302c2228c0278c1d010e10b445c91e5068e09d445d802f160a2b9c54f87992a560174a9c88251be60374012805111b6008c1c2405d82ae017442681a6824722ec0a640eb802623045828b0915a22c1c41280fc80bb0634091872f01d601740a18dfb01e30684078408782c2013c4518003010e230460e88bb160a2c245688afd153e11943cc812502cb35b416980b882c322e407f4157879210b43978165047a01840df8dbf27d2005a0a6d4cb27e5046e7fb82a911b503fe08d80d1883a03fc94880d10321046e20e81bf03662e6403682bf065254d408d40ff883a236c94880ff034206a43ea8343053633c20a3c18d02831cbc734889d09ee019209ec6a71839023e096808f0c89013e2e8804d883a22e40da818b009e0134948410ba9fa042a007c3cb001d04de2168e10826b2ba458c90cd117628ec57e81d7157504ce1de80e282431aa435d86fc820b256c0ec810522f5047e32b81cf0b7e1a8c03191c1005e083a08ec8bd15f904561a28b30805f199401741098362236a012c655037e06cc2df85c100da0b2c0124031836600c207ec5c719c21ac435988bb024a43f410980d500160bc4a514087810e279a07dccf5037e06cc8d58d6a81d3198c87d40e38e5e03ea06ac1d9030e05141af84bd1d11034e95486bd1d7d005e5cc801681a305ac5cb40458e5220240228bed01da3b5c067c7291012236c203929d09aa177405d807c8187019c04140ab99be072a054c6a30d4e2cc2045c89b04b63562044c26901a501f63b0820706ad01a6035806925222e64397841d0115016e62986910416226c1df92ab072d013e0da88db03164a44407816b01fe15f40d0829b08dd00f639387a50451006e44c87370e6a3cd2008c1970fcd000e001804f00fa030c04b8011007a) (ReplayFast.packedGroup 6 0x228c5a58ab300ea2c8402c804b189251140408dcd083a033c76b8691057e074c66f829b039607ec0198f2505c2123a005c00516c62d543cc88a315ca285c460800b005a2b32005c00516c62d544518b4b003a2c840058017077e049c5728a17003e011c01a80e316622d7400387eb0046195401883bf042a236c23880110e6a1cdca84874c80471e6429785c71fd643f45df85bf173612ec3578270803f0efc0938a1701d2195c01a80e3166202a45ae85c71735007600b800b000a228c00e81b5031600c4027401d800a228c00b81511662002c5a5836901de007496a9444803b228c0028b4b02c6189402d929116fe19540e68d16802f228c0028ae51566005c59083b116c62d5450b801c802f00145728ab30762228c5a5800b16aa2d8c00f9445002e06d40c580070fd6236c64989f4802f2b9455983b10f32285c13a802300ae2cc407b806306d21364077801716ba49dc61484df01e5005e992891d013e0602005c00516c62d5457288a30006285c460800b004a2c8400b8acd21b2086406489a3069e03341ca4017914600145aa800b004a2c8400b812716c61e645728afb00062d2c50b83d501fe2c3c832804700562cc436380951fd62d743d98bf500a601743f587f106be02bc1d08bd100023b4c05d81dd030e27fc077917a80bb0a2c190886480a709d41898b811d4e0b2c135402b808e2c3c83283d516c62d545a58a17031a18640868b5d000e49dc1d387ef028a2f4405d898102a600ac0e680ef0caa340437e82430e0500ae02383d5024e054c01580ef18f234040e4843d0d420392012c017000a228c012818b036a013ea2281630416017200bc8a3000a2b9400b8acd00062d8c3cc821921b2285c4608124802f00145b1879915ca228c0018b4b142e230400b8b2101d23f8c32b80c50b7e093445e8124802f0f5400288a3169640240a88b3101520da407781630c4a011c0aa81cd090e3aea005c00516aa2b944518afb1566002c00b8acd288a2dd40128b20802f228c0028ab316c62d545728003142e005c590801d800e032c1b19204802f00145728b6316aa1e6445180031566002c07f8b0f081609d45a58afb142e062c0da80171662315c07c843d08760e0400e804f16ba001c179835e809f1d94034830918a6366c0f7401d817a45e41f080a4802f04b40038c531b35002e0028ab316aa2b94451800315f62d2c624902316622c842d3800b159a511430581410a562d72005c00511462d2c5b18b550f32285c13a8057000e0bbc3f588c107be107414988db040e3b5c15f816c800b002c00b842d000a0b8c1198064800b001401b8017801622e400b80872921005e027801d1172001400588a30106005c86c806700e24674404805280cf1a8403394ca80e320941df88e90872037411f93390736362c57f4053877e02bc4b384510a06131c06f40179146002c00e88b9000a04ec0d88809042a063c04387291b0e01c4629842f086211c40cb8017207e4ed4a088d8d0116014a00ec8b90016021ca48800b1172021c404800300fa0014451801d21b250f455c8ad115ce01cc6c3865502520222039c40718a60d3c2688072810f202406881b10366021a00ec72902761efc00e407d9172002c02cc1b50096361c62984d5032e045a017c1b11b0d0016017800b1146016403e82c921520b8c1da9549045608cc04681910362379410e8005039215f4101852708a24322046c02f00b201f485495491466002c171823304560ed419988a3085a20243948d87207e10d42a981d0810728cc19d806f02d605c464c8e4f036206e40db82b7057600040b984e7044901f64518059005e002c4048729117200c403b810b21b250f45688a9f0196437c2038c5309a201f203bc7290f7e4234117801c8023314c21784850022065c1aa8717054901c63948071077a20247fb8d8718a610bc238954b1c562e32038c41d08920462026c4d3209900be026802f11462bd455680b11636002c03a8adf00e22b1c45c813d00ee2c248708b5680eb032c61790f1080e01d2026c02f009a524203bc18d271600f2017c02f085a228c0058d87117200e60d8946f04660e2401c402f805e016445190d90016202445c8fc3010606c40d9808715722b9c03b8089a9f24672043c72901ea06a40e940839b0e0344203846480ef436402f8465287a2b4454f84071c1e032c03acd87040e195420f904c80bf03440df805e80b3002c2e4800b11462024394807700ea134c10087e11f3e22e40c581b500b101de0058729101243dc269812f025a11fc0da86930402320c05540759b3a002a017c00b005e01c609b8dbf085a4dac118804b03aa494a00ec1b1003a361a025c7291012172a017c00b005e012c103822f0006002c1a7840700cb361c45c81b08097002c3df908c805f22ec45c80ff15a100b686c823b0261002e016800b11760194584402d801600b4171833300e2012c017874f00de52ca017c02d00e2012c00582e3044600bca59407180160b8c8548333085a228c2c884ad17324a4404e874f00d6089c2358553248d01ae3a780d7046e1cd403587e703a20682025c8bb001600b41718207215202ec199842d00961d3c0378071160e05bc3f588b911b606d40d981db15f901c6005802d06660b8c3a7806f11462c0c85480bb076a2f0c2e88afd1fc606440c6808880df))) (q (q (ReplayFast.packedGroup 5 0x81494f800080170014481800b08aa005c13d814922de47145f481ad1a464e7a00bc903077a115473088f50b0a37a45458e711fee080c0de815b072e1d34249831b0fce154c629400b8016004e0028903013200544518093117a2c22005c0070016228c008c013000a0044682800303d6240c04c80150126047400b88bd1609005e81186570cbe05d400b8aeb00462bca00bc657039e2efc81190fd0242005c68b8b2904ee041200bc20d07420e9c2048b06802b2a1c8308c591bb9004600291970131002e00289030f66053a003d2af000b228c0028b4b001610b400380111642005485482e3017608cc7f1802e802b228c003800b085a005401c8d86802b001400b8acd15f60ea400888a316c61e7c590800700162d2c32b8fe30b7e12d400c8b5d049641341038281002a2acc0958380803310b45a58b211fc602ec19b87390eca047c01e8b30802f001c005842d0121004600385c90015001e005842d1146001400890a90176005c59080070fd60e1c46d401785c60ed4854842d095a039c00d8b9925223b5c16d82e119be0622008c00516c62d543cc800b085a228c57d8011159a0ea400b8b21003a00645ae800704961fac51d88db1046217432a81b300c209fc6df82070e760aaa00cc00500160054559801d1146005c5908b5515f6004456683a916c62d2c50b801916622f3c07c8bd71fd608442f4917b0472085c74e401d9146001400b8b2116aa2bec0088acd07522d8c0058b4b142e195c7f1865f0b7e073c00a84bb1566084405f801d16ba001c1d382450fe21aa4192401d95f62acc6248b3101760bbc0288c230536112c3fe813e802f0014451800b085a0074002800b03ea0bba008c005001610b44518011003e005c1e4842d036206fc0d9822d02720dac6df803724a5007e216801d836a005e46d87eb000d004600583c9000a228c5a5801116423f8c05d8d35066a0bba008c00515f6002c4518b4b00222acc624808f16610046005842d067d002e00288a30022005ca228031002e004400288a3288a0cec0378a3f15ca10740058b4b003a2c8432b90230b7e2acc25a83bf03fe06143b081e31931007600b8011000a228ca22833b00de28fc026800a802f002c03b800511462d2c572800b00221efc0258b210cae35b45598047006a0452008c00b000a228c4048729002251140438e4f0caa005c59085bf096a413408b8a3f0aa6337c0e8829b2291005e00288a300062b940088acd0016511457d80451046029c51d8b5c80230044005872910120014572800311462d2c0258b21002e04ec039802e802f195c2df84b51e25004600587291012000c0028afb15ca) (ReplayFast.packedGroup 4 0x1e000800700220104730890308aa23d42c28099012e003c54592af1b8e05f402190230075005e45c80c6801f005c00740139232004a008c001085a02da007c001001e004406380991146006604980e08023237c0008010801f003c00bc32f0f8a2464676847a8027085440d8ce903623512008c8b901fe028a007c011000b001400080c7014622e40434005800a001e0008006800b000400280a1004e031c03d807f001e000406380a31172017a007c029104a3422003c0c7117200c408840058002031c45c80ff0221000600289030016120c0058001000a240c46c815d0132001c0e8819b001e004c024819518e6067c8548c130caa202400b8021010a04742df84b522190006002800b02ba304c46c890301320f2400c800103a201b405681768003001400588d91206304c1e4815b08ae1164000844f085a10d40cf88992756252473888f28033304c46c81590305002e00281eb003208ec005890300e630b200cc0050016240c50a4013800a004648180148017002c009800500223984481845511ea161441181eb013207946f492af151605f400c8b41162e408c55440198032021402480211806136401f401996862c648118aaa8027001404d80119146006400292af0022004a00cc0050016005e03c922512060264424872f25a6)) (q (ReplayFast.packedGroup 2 0x1600181930001000e00180050132240c00a8018800b000c02a80048007002c00d800b191a002c009800b0012465c0038003001e230445c8b55142e2b94566810f1642086432b85bf003e12f41ef82930e7d006e48c800f185a006c6234007800e002400e80db003f22e4177401d8026001a00dcd2f18a5) (q (ReplayFast.packedGroup 1 0x146c38007007100160028003085a02dc06381110006003c19a800701f6034409e88cb036206fc1e5918b044e01ac69a40078006001421680b7002d) (ReplayFast.packedGroup 0 0x344518003000a001c6468001018e07d40884007991a0042002c003085a))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h61 h64 h96 h100 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u117 Z2780 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z835 65),Z3924,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1478 u125 125),(R Z2219 u123 123)⟩,⟨⟨(R u71 Z308 71),Z2897,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z975 u148 148),Z4001,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u96 Z1626 96),Z2362⟩,⟨⟨Z493,Z3293,Z493,Z493⟩,⟨(R u71 Z1144 71),Z4081,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1828 100),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z641 6),Z3547,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R u71 Z2002 71),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2805,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z872,Z3943,Z872,Z872⟩,Z1513,Z2262⟩,⟨⟨Z368,Z3095,Z368,Z368⟩,⟨Z996,Z4021,Z996,Z996⟩,(R u65 Z1670 65),Z2382⟩,⟨⟨Z524,(R u96 Z3309 96),Z524,Z524⟩,⟨Z1193,Z4122,Z1193,Z1193⟩,(R u100 Z1850 100),Z2485⟩,⟨⟨(R u70 Z679 70),Z3644,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1377,Z2051,Z2674⟩⟩,⟨⟨⟨Z141,Z2838,Z141,Z141⟩,⟨Z899,Z3963,Z899,Z899⟩,Z1552,Z2311⟩,⟨⟨Z427,Z3158,Z427,Z427⟩,⟨Z1041,Z4040,Z1041,Z1041⟩,(R Z1716 u36 36),Z2408⟩,⟨⟨Z560,Z3376,Z560,Z560⟩,⟨(R u121 Z1260 121),Z4140,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1909 6),(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨(R u71 Z726 71),Z3823,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1408 96),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2875,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z931,Z3981,Z931,Z931⟩,Z1575,Z2335⟩,⟨⟨Z459,(R u61 Z3225 61),Z459,Z459⟩,⟨(R u70 Z1095 70),Z4060,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1763,Z2427⟩,⟨⟨(R Z604 u5 5),Z3441,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1306,Z4163,Z1306,Z1306⟩,(R u70 Z1951 70),(R Z2592 u122 122)⟩,⟨⟨(R u96 Z775 96),Z3904,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1431,Z2170,(R (R u117 Z2748 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u117 Z2784 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z846,Z3928,Z846,Z846⟩,Z1486,Z2250⟩,⟨⟨(R u71 Z312 71),Z2903,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z979,Z4007,Z979,Z979⟩,(R u96 Z1631 96),Z2367⟩,⟨⟨Z501,(R u96 Z3297 96),Z501,Z501⟩,⟨(R u71 Z1152 71),Z4086,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1835 100),Z2464⟩,⟨⟨(R u6 Z650 6),Z3603,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1351,Z2011,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2813,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z3947,Z878,Z878⟩,(R u96 Z1518 96),(R u100 Z2266 100)⟩,⟨⟨(R u65 Z399 65),(R (R Z3100 u122 122) u123 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1000,Z4025,Z1000,Z1000⟩,(R u65 Z1679 65),Z2386⟩,⟨⟨Z528,Z3318,Z528,Z528⟩,⟨(R u96 Z1200 96),Z4126,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1879,(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R u7 Z694 7),Z3661,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1384,(R u121 Z2096 121),Z2678⟩⟩,⟨⟨⟨Z188,(R u117 Z2843 117),Z188,Z188⟩,⟨Z905,Z3967,Z905,Z905⟩,(R u96 Z1561 96),Z2320⟩,⟨⟨Z434,(R (R (R Z3184 u58 58) u64 64) u190 190),Z434,Z434⟩,⟨(R Z1051 u69 69),Z4045,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1724,Z2412⟩,⟨⟨Z568,Z3384,Z568,Z568⟩,⟨Z1280,Z4145,Z1280,Z1280⟩,(R u6 Z1923 6),Z2570⟩,⟨⟨(R u71 Z732 71),Z3865,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1412 96),Z2150,Z2695⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z2883 u64 64) u184 184),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z939,Z3985,Z939,Z939⟩,Z1586,Z2342⟩,⟨⟨Z468,(R (R (R Z3236 u59 59) u64 64) u191 191),Z468,Z468⟩,⟨(R u70 Z1102 70),Z4066,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1774 100),Z2432⟩,⟨⟨Z613,Z3471,Z613,Z613⟩,⟨Z1316,Z4167,Z1316,Z1316⟩,(R u7 Z1967 7),(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨(R u96 Z784 96),Z3908,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1455,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R (R u117 Z2752 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u117 Z2788 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z852,Z3934,Z852,Z852⟩,Z1500,(R u100 Z2254 100)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2909,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z984,Z4011,Z984,Z984⟩,(R u96 Z1635 96),Z2372⟩,⟨⟨Z507,Z3301,Z507,Z507⟩,⟨Z1158,Z4113,Z1158,Z1158⟩,(R u100 Z1840 100),Z2470⟩,⟨⟨(R u70 Z664 70),Z3613,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1360,(R Z2033 u36 36),Z2651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2824,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3951,Z886,Z886⟩,(R u96 Z1523 96),Z2272⟩,⟨⟨(R u65 Z408 65),(R Z3104 u122 122),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1004,Z4030,Z1004,Z1004⟩,(R u65 Z1685 65),Z2390⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3327,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1212,Z4131,Z1212,Z1212⟩,(R u117 Z1884 117),(R u121 Z2528 121)⟩,⟨⟨(R u7 Z704 7),Z3696,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1391,(R u121 Z2104 121),Z2682⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u117 Z2847 117),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z913,Z3973,Z913,Z913⟩,(R u96 Z1565 96),(R Z2327 u125 125)⟩,⟨⟨Z443,Z3204,Z443,Z443⟩,⟨(R u6 Z1073 6),Z4049,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1731 100),Z2416⟩,⟨⟨Z576,Z3390,Z576,Z576⟩,⟨(R (R (R Z1292 u25 25) u58 58) u154 154),Z4150,(R (R (R Z1292 u25 25) u58 58) u154 154),(R (R (R Z1292 u25 25) u58 58) u154 154)⟩,(R u70 Z1938 70),Z2579⟩,⟨⟨Z746,Z3872,Z746,Z746⟩,Z1416,Z2158,(R u117 Z2732 117)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2887,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z949,Z3993,Z949,Z949⟩,(R u96 Z1617 96),Z2348⟩,⟨⟨Z477,Z3257,Z477,Z477⟩,⟨(R u7 Z1116 7),Z4070,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1780 100),Z2437⟩,⟨⟨Z622,Z3491,Z622,Z622⟩,(R Z1320 u122 122),(R u7 Z1978 7),Z2621⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z3912,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1460,Z2201,Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2793,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z860,Z3938,Z860,Z860⟩,(R u96 Z1509 96),(R u100 Z2258 100)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z2943 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z988,Z4015,Z988,Z988⟩,(R u96 Z1639 96),Z2378⟩,⟨⟨Z516,(R u96 Z3305 96),Z516,Z516⟩,⟨(R Z1184 u32 32),Z4117,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u100 Z1846 100),Z2476⟩,⟨⟨(R u70 Z673 70),Z3637,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1372 u123 123),(R u100 Z2043 100),Z2658⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u117 Z2834 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,Z3959,Z895,Z895⟩,Z1534,Z2304⟩,⟨⟨Z417,(R u61 (R u57 Z3117 57) 61),Z417,Z417⟩,⟨(R u117 Z1034 117),Z4034,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1699,Z2395⟩,⟨⟨Z555,Z3353,Z555,Z555⟩,⟨(R u121 Z1252 121),Z4136,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u117 Z1892 117),Z2541⟩,⟨⟨(R u71 Z717 71),Z3757,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1404,Z2112,Z2686⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2859,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z925,Z3977,Z925,Z925⟩,(R u96 Z1570 96),Z2331⟩,⟨⟨Z451,(R Z3208 u125 125),Z451,Z451⟩,⟨(R u70 Z1086 70),Z4055,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,Z2421⟩,⟨⟨Z580,Z3417,Z580,Z580⟩,⟨Z1296,Z4155,Z1296,Z1296⟩,(R u70 Z1946 70),(R Z2588 u122 122)⟩,⟨⟨(R u96 Z768 96),Z3900,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1420 96),(R Z2166 u122 122),(R u117 Z2739 117)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2892,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z954,Z3997,Z954,Z954⟩,(R u96 Z1621 96),Z2358⟩,⟨⟨Z484,(R Z3261 u125 125),Z484,Z484⟩,⟨(R u7 Z1129 7),Z4075,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1789,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z630 u69 69),Z3505,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1328,(R u71 Z1994 71),Z2632⟩,⟨⟨(R u65 Z828 65),Z3920,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1468,Z2211,Z2771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u117 Z2781 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z837 65),Z3925,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1479 u125 125),(R Z2220 u123 123)⟩,⟨⟨(R u71 Z309 71),Z2898,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z976 u148 148),Z4002,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u96 Z1627 96),Z2363⟩,⟨⟨Z495,(R u96 Z3294 96),Z495,Z495⟩,⟨(R u71 Z1146 71),Z4082,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1830 100),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z644 6),Z3550,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z2003 71),Z2643⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2806,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z3944,Z873,Z873⟩,Z1514,(R u100 Z2263 100)⟩,⟨⟨(R u1 Z370 1),Z3096,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z997,Z4022,Z997,Z997⟩,(R u65 Z1673 65),Z2383⟩,⟨⟨Z525,(R u96 Z3310 96),Z525,Z525⟩,⟨(R u96 Z1194 96),Z4123,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u100 Z1851 100),Z2486⟩,⟨⟨Z682,Z3645,Z682,Z682⟩,Z1378,(R u100 Z2054 100),Z2675⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2839,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z900,Z3964,Z900,Z900⟩,Z1553,Z2313⟩,⟨⟨Z428,(R u61 Z3166 61),Z428,Z428⟩,⟨(R u117 Z1043 117),Z4041,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u100 Z1720 100),Z2409⟩,⟨⟨Z563,Z3378,Z563,Z563⟩,⟨(R u121 Z1261 121),Z4141,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1918 6),(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨(R u71 Z727 71),Z3824,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1409,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2691⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z2880 u64 64) u184 184),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z933,Z3982,Z933,Z933⟩,Z1576,Z2336⟩,⟨⟨Z460,(R u61 Z3226 61),Z460,Z460⟩,⟨(R u70 Z1097 70),Z4061,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1768 u36 36),Z2429⟩,⟨⟨Z609,Z3443,Z609,Z609⟩,⟨Z1307,Z4164,Z1307,Z1307⟩,Z1952,(R Z2593 u122 122)⟩,⟨⟨(R u96 Z777 96),Z3905,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u61 Z1432 61),Z2188,(R u117 Z2749 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u117 Z2785 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z3931,Z847,Z847⟩,Z1487,(R u100 Z2251 100)⟩,⟨⟨(R u71 Z313 71),Z2906,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z980,Z4008,Z980,Z980⟩,(R u96 Z1632 96),Z2368⟩,⟨⟨Z503,Z3298,Z503,Z503⟩,⟨(R u71 Z1153 71),Z4087,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1836 100),Z2467⟩,⟨⟨(R u6 Z651 6),Z3608,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1354,Z2013,Z2647⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2814,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z3948,Z880,Z880⟩,(R u96 Z1519 96),(R u100 Z2267 100)⟩,⟨⟨(R u65 Z402 65),(R (R Z3101 u122 122) u123 123),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1001,Z4026,Z1001,Z1001⟩,(R u65 Z1681 65),Z2387⟩,⟨⟨Z529,Z3319,Z529,Z529⟩,⟨Z1202,Z4128,Z1202,Z1202⟩,Z1880,(R u121 Z2522 121)⟩,⟨⟨(R u7 Z695 7),Z3670,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1385,(R u121 Z2098 121),(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u117 Z2844 117),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z907,Z3968,Z907,Z907⟩,(R u96 Z1562 96),(R Z2323 u125 125)⟩,⟨⟨Z437,Z3198,Z437,Z437⟩,⟨Z1057,Z4046,Z1057,Z1057⟩,Z1725,Z2413⟩,⟨⟨Z569,Z3385,Z569,Z569⟩,⟨Z1283,Z4146,Z1283,Z1283⟩,(R u6 Z1924 6),Z2571⟩,⟨⟨Z735,Z3866,Z735,Z735⟩,(R u96 Z1413 96),Z2152,(R u117 Z2727 117)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z2884 u64 64) u184 184),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z942,Z3986,Z942,Z942⟩,(R u96 Z1614 96),Z2343⟩,⟨⟨Z469,Z3245,Z469,Z469⟩,⟨(R u70 Z1103 70),Z4067,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1775 100),Z2433⟩,⟨⟨Z616,Z3472,Z616,Z616⟩,(R Z1317 u122 122),(R u7 Z1968 7),(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨Z787,Z3909,Z787,Z787⟩,Z1456,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2790,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z854,Z3935,Z854,Z854⟩,(R Z1502 u32 32),Z2255⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2910,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z985,Z4012,Z985,Z985⟩,(R u96 Z1636 96),Z2374⟩,⟨⟨Z510,Z3302,Z510,Z510⟩,⟨Z1163,Z4114,Z1163,Z1163⟩,(R u100 Z1841 100),Z2471⟩,⟨⟨(R u70 Z667 70),Z3632,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1365,(R Z2034 u36 36),Z2652⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2829 u53 53),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3952,Z889,Z889⟩,Z1525,Z2276⟩,⟨⟨(R u65 Z409 65),(R u61 (R u57 Z3106 57) 61),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1015,Z4031,Z1015,Z1015⟩,Z1687,Z2392⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3328,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R u121 Z1246 121),Z4132,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u117 Z1886 117),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z706 7),Z3749,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1395,(R u121 Z2106 121),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2849,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z916,Z3974,Z916,Z916⟩,(R u96 Z1566 96),(R Z2328 u125 125)⟩,⟨⟨Z446,(R (R Z3205 u122 122) u125 125),Z446,Z446⟩,⟨(R u6 Z1074 6),Z4052,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1733 100),Z2418⟩,⟨⟨Z577,Z3412,Z577,Z577⟩,⟨(R (R (R Z1293 u25 25) u58 58) u154 154),Z4151,(R (R (R Z1293 u25 25) u58 58) u154 154),(R (R (R Z1293 u25 25) u58 58) u154 154)⟩,(R u70 Z1940 70),Z2580⟩,⟨⟨Z752,Z3896,Z752,Z752⟩,Z1417,Z2161,(R u117 Z2733 117)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2888,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z950,Z3994,Z950,Z950⟩,(R u96 Z1618 96),Z2353⟩,⟨⟨Z478,(R (R Z3258 u123 123) u125 125),Z478,Z478⟩,⟨(R u7 Z1118 7),Z4071,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1783,Z2439⟩,⟨⟨Z625,Z3498,Z625,Z625⟩,(R Z1321 u122 122),(R u71 Z1988 71),Z2623⟩,⟨⟨(R u65 Z821 65),Z3917,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1462,Z2203,Z2767⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2794,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z863,Z3940,Z863,Z863⟩,(R u96 Z1510 96),Z2259⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z2944 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z989,Z4016,Z989,Z989⟩,Z1640,Z2379⟩,⟨⟨Z519,(R u96 Z3306 96),Z519,Z519⟩,⟨(R Z1187 u32 32),Z4119,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u100 Z1847 100),Z2482⟩,⟨⟨(R u70 Z674 70),Z3639,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1373 u123 123),Z2045,Z2660⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u117 Z2835 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z896,Z3960,Z896,Z896⟩,Z1545,Z2306⟩,⟨⟨Z421,(R u61 (R u57 Z3118 57) 61),Z421,Z421⟩,⟨Z1035,Z4037,Z1035,Z1035⟩,Z1701,Z2399⟩,⟨⟨Z556,Z3372,Z556,Z556⟩,⟨(R u121 Z1255 121),Z4137,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u117 Z1895 117),Z2560⟩,⟨⟨(R u71 Z720 71),Z3810,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1405,Z2117,(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2862,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z926,Z3978,Z926,Z926⟩,Z1571,Z2332⟩,⟨⟨Z453,(R (R Z3209 u122 122) u125 125),Z453,Z453⟩,⟨(R u70 Z1089 70),Z4056,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1757,Z2422⟩,⟨⟨Z586,Z3424,Z586,Z586⟩,⟨Z1298,Z4156,Z1298,Z1298⟩,(R u70 Z1947 70),(R Z2589 u122 122)⟩,⟨⟨Z769,Z3901,Z769,Z769⟩,Z1421,(R Z2167 u122 122),(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2894,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z957,Z3998,Z957,Z957⟩,(R u96 Z1622 96),Z2359⟩,⟨⟨Z486,(R (R Z3263 u123 123) u125 125),Z486,Z486⟩,⟨(R u7 Z1130 7),Z4076,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1798,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨(R Z631 u69 69),Z3524,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1339,(R u71 Z1997 71),Z2636⟩,⟨⟨(R u65 Z830 65),Z3921,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1471,Z2214,(R Z2776 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u117 Z2782 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z840,Z3926,Z840,Z840⟩,(R Z1480 u125 125),(R Z2221 u123 123)⟩,⟨⟨(R u71 Z310 71),Z2899,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z977 u148 148),Z4003,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u96 Z1628 96),Z2365⟩,⟨⟨Z496,Z3295,Z496,Z496⟩,⟨(R u71 Z1148 71),Z4083,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1831 100),Z2462⟩,⟨⟨(R u6 Z647 6),Z3551,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),(R u71 Z2004 71),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2811,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z875,Z3945,Z875,Z875⟩,Z1516,(R u100 Z2264 100)⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3098,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨Z998,Z4023,Z998,Z998⟩,(R u65 Z1675 65),Z2384⟩,⟨⟨Z526,Z3311,Z526,Z526⟩,⟨Z1196,Z4124,Z1196,Z1196⟩,Z1852,Z2487⟩,⟨⟨Z686,Z3647,Z686,Z686⟩,Z1379,Z2061,(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2840,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z902,Z3965,Z902,Z902⟩,(R Z1555 u32 32),Z2315⟩,⟨⟨Z431,(R u61 Z3167 61),Z431,Z431⟩,⟨(R u117 Z1045 117),Z4042,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u100 Z1721 100),Z2410⟩,⟨⟨Z564,Z3380,Z564,Z564⟩,⟨Z1263,Z4143,Z1263,Z1263⟩,(R u6 Z1920 6),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z729 71),Z3825,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1410,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z2881 u64 64) u184 184),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z935,Z3983,Z935,Z935⟩,Z1578,Z2340⟩,⟨⟨Z463,(R u61 Z3227 61),Z463,Z463⟩,⟨(R u70 Z1099 70),Z4062,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1769 u36 36),Z2430⟩,⟨⟨Z610,Z3469,Z610,Z610⟩,⟨Z1309,Z4165,Z1309,Z1309⟩,Z1958,Z2594⟩,⟨⟨Z778,Z3906,Z778,Z778⟩,(R u61 Z1437 61),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R (R u117 Z2750 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u117 Z2786 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z849,Z3932,Z849,Z849⟩,Z1488,Z2252⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2907,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z981,Z4009,Z981,Z981⟩,(R u96 Z1633 96),Z2369⟩,⟨⟨Z504,(R u96 Z3299 96),Z504,Z504⟩,⟨(R u71 Z1155 71),Z4088,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1837 100),Z2468⟩,⟨⟨(R u6 Z653 6),Z3610,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1356,Z2019,Z2648⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2815,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3949,Z882,Z882⟩,(R u96 Z1520 96),Z2268⟩,⟨⟨(R u65 Z403 65),(R (R Z3102 u122 122) u123 123),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1002,Z4028,Z1002,Z1002⟩,(R u65 Z1682 65),Z2388⟩,⟨⟨Z538,Z3320,Z538,Z538⟩,⟨(R u96 Z1204 96),Z4129,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u117 Z1881 117),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z700 7),Z3689,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1389,(R u121 Z2100 121),Z2680⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u117 Z2845 117),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z909,Z3971,Z909,Z909⟩,(R u96 Z1563 96),(R Z2325 u125 125)⟩,⟨⟨Z440,Z3199,Z440,Z440⟩,⟨(R u6 Z1069 6),Z4047,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1727,Z2414⟩,⟨⟨Z574,Z3386,Z574,Z574⟩,⟨Z1286,Z4147,Z1286,Z1286⟩,(R u6 Z1925 6),Z2573⟩,⟨⟨Z739,Z3868,Z739,Z739⟩,(R u96 Z1414 96),Z2154,(R u117 Z2729 117)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z2885 u64 64) u184 184),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z945,Z3987,Z945,Z945⟩,(R u96 Z1615 96),Z2345⟩,⟨⟨Z472,Z3246,Z472,Z472⟩,⟨Z1105,Z4068,Z1105,Z1105⟩,(R u100 Z1777 100),Z2434⟩,⟨⟨Z618,Z3488,Z618,Z618⟩,(R Z1318 u122 122),(R u7 Z1976 7),(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨Z792,Z3910,Z792,Z792⟩,Z1457,Z2198,Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2791,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z856,Z3936,Z856,Z856⟩,(R Z1505 u32 32),Z2256⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2911,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z986,Z4013,Z986,Z986⟩,(R u96 Z1637 96),Z2376⟩,⟨⟨Z512,(R u96 Z3303 96),Z512,Z512⟩,⟨Z1170,Z4115,Z1170,Z1170⟩,(R u100 Z1842 100),Z2473⟩,⟨⟨(R u70 Z668 70),Z3633,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1370 u123 123),(R u100 Z2038 100),Z2654⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2832 u53 53),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z3957,Z892,Z892⟩,Z1526,(R (R Z2298 u41 41) u173 173)⟩,⟨⟨(R u65 Z411 65),(R u61 (R u57 Z3111 57) 61),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4032,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1693,Z2393⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3351,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨(R u121 Z1249 121),Z4133,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1889,(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R Z709 u143 143),Z3752,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u96 Z1402 96),(R u121 Z2107 121),Z2684⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2850,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z919,Z3975,Z919,Z919⟩,(R u96 Z1567 96),Z2329⟩,⟨⟨Z448,(R (R Z3206 u122 122) u125 125),Z448,Z448⟩,⟨(R u6 Z1076 6),Z4053,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1736,Z2419⟩,⟨⟨Z578,Z3413,Z578,Z578⟩,⟨(R (R (R Z1294 u25 25) u58 58) u154 154),Z4152,(R (R (R Z1294 u25 25) u58 58) u154 154),(R (R (R Z1294 u25 25) u58 58) u154 154)⟩,(R u70 Z1941 70),Z2583⟩,⟨⟨(R Z760 u32 32),Z3897,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1418 96),(R Z2164 u122 122),(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2889,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z951,Z3995,Z951,Z951⟩,(R u96 Z1619 96),Z2356⟩,⟨⟨Z480,(R (R Z3259 u123 123) u125 125),Z480,Z480⟩,⟨(R u7 Z1120 7),Z4073,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1784,Z2444⟩,⟨⟨(R Z627 u69 69),Z3500,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1322,(R u71 Z1991 71),Z2626⟩,⟨⟨(R u65 Z824 65),Z3918,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1465,Z2207,Z2768⟩⟩⟩,⟨⟨⟨⟨Z35,Z2796,Z35,Z35⟩,⟨Z866,Z3941,Z866,Z866⟩,(R u96 Z1511 96),(R u100 Z2260 100)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z990,Z4017,Z990,Z990⟩,(R u1 Z1644 1),Z2380⟩,⟨⟨Z521,Z3307,Z521,Z521⟩,⟨Z1190,Z4120,Z1190,Z1190⟩,(R u100 Z1848 100),Z2483⟩,⟨⟨(R u70 Z676 70),Z3641,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1374 u123 123),(R u100 Z2048 100),Z2662⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u117 Z2836 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z3961,Z897,Z897⟩,Z1546,Z2307⟩,⟨⟨Z424,(R u61 (R u57 Z3124 57) 61),Z424,Z424⟩,⟨(R u117 Z1037 117),Z4038,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1710,Z2401⟩,⟨⟨Z557,Z3373,Z557,Z557⟩,⟨(R u121 Z1257 121),Z4138,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1900 u69 69),(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨(R u71 Z721 71),Z3816,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1406 96),Z2135,Z2688⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2863,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z928,Z3979,Z928,Z928⟩,Z1572,Z2333⟩,⟨⟨Z454,(R Z3210 u122 122),Z454,Z454⟩,⟨(R u70 Z1091 70),Z4057,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1758,Z2424⟩,⟨⟨Z592,Z3425,Z592,Z592⟩,⟨Z1300,Z4157,Z1300,Z1300⟩,(R u70 Z1949 70),Z2590⟩,⟨⟨(R u96 Z771 96),Z3902,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1425,(R Z2168 u122 122),(R u117 Z2745 117)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2895,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z972 u148 148),Z3999,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u96 Z1623 96),Z2360⟩,⟨⟨Z487,Z3291,Z487,Z487⟩,⟨(R u71 Z1139 71),Z4079,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1826 100),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z632 u69 69),Z3545,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u71 Z1999 71),Z2639⟩,⟨⟨(R u65 Z832 65),Z3922,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1476 u125 125),(R Z2217 u123 123),(R Z2777 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u117 Z2783 117),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3927,Z845,Z845⟩,Z1481,(R Z2222 u123 123)⟩,⟨⟨(R u71 Z311 71),Z2900,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z978,Z4004,Z978,Z978⟩,(R u96 Z1629 96),Z2366⟩,⟨⟨Z500,Z3296,Z500,Z500⟩,⟨(R u71 Z1150 71),Z4084,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1833 100),Z2463⟩,⟨⟨(R u6 Z648 6),Z3602,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1349,Z2005,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2812,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z3946,Z876,Z876⟩,Z1517,Z2265⟩,⟨⟨(R u65 Z396 65),(R (R Z3099 u122 122) u123 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z999,Z4024,Z999,Z999⟩,(R u65 Z1676 65),Z2385⟩,⟨⟨Z527,Z3317,Z527,Z527⟩,⟨(R u96 Z1198 96),Z4125,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R (R Z1876 u5 5) u53 53),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z691 7),Z3651,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1383,(R u121 Z2093 121),Z2677⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2841,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z903,Z3966,Z903,Z903⟩,(R Z1558 u32 32),Z2317⟩,⟨⟨Z433,(R u61 Z3168 61),Z433,Z433⟩,⟨(R u117 Z1048 117),Z4044,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u100 Z1722 100),Z2411⟩,⟨⟨Z566,Z3382,Z566,Z566⟩,⟨Z1269,Z4144,Z1269,Z1269⟩,(R u6 Z1921 6),Z2568⟩,⟨⟨(R u71 Z730 71),Z3854,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1411,Z2145,(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2882 u184 184),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z937,Z3984,Z937,Z937⟩,Z1579,Z2341⟩,⟨⟨Z466,Z3231,Z466,Z466⟩,⟨(R u70 Z1100 70),Z4063,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1773 100),Z2431⟩,⟨⟨Z612,Z3470,Z612,Z612⟩,⟨Z1312,Z4166,Z1312,Z1312⟩,(R u7 Z1965 7),Z2613⟩,⟨⟨(R u96 Z781 96),Z3907,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u61 Z1443 61),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R (R u117 Z2751 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u117 Z2787 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z850,Z3933,Z850,Z850⟩,Z1499,Z2253⟩,⟨⟨Z315,Z2908,Z315,Z315⟩,⟨Z982,Z4010,Z982,Z982⟩,(R u96 Z1634 96),Z2371⟩,⟨⟨Z506,(R u96 Z3300 96),Z506,Z506⟩,⟨(R u71 Z1156 71),Z4089,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1839 100),Z2469⟩,⟨⟨(R u70 Z661 70),Z3611,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1359,Z2025,Z2649⟩⟩,⟨⟨⟨Z88,Z2823,Z88,Z88⟩,⟨Z884,Z3950,Z884,Z884⟩,(R u96 Z1522 96),(R u100 Z2269 100)⟩,⟨⟨(R u65 Z405 65),(R Z3103 u123 123),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1003,Z4029,Z1003,Z1003⟩,(R u65 Z1684 65),Z2389⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3321,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨(R u96 Z1207 96),Z4130,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1883,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R u7 Z703 7),Z3690,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1390,(R u121 Z2102 121),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u117 Z2846 117),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z911,Z3972,Z911,Z911⟩,(R u96 Z1564 96),(R Z2326 u125 125)⟩,⟨⟨Z442,Z3200,Z442,Z442⟩,⟨(R u6 Z1071 6),Z4048,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1730 100),Z2415⟩,⟨⟨Z575,Z3388,Z575,Z575⟩,⟨(R (R (R Z1291 u25 25) u58 58) u154 154),Z4149,(R (R (R Z1291 u25 25) u58 58) u154 154),(R (R (R Z1291 u25 25) u58 58) u154 154)⟩,(R u70 Z1935 70),Z2574⟩,⟨⟨Z743,Z3871,Z743,Z743⟩,Z1415,Z2156,(R u117 Z2730 117)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2886,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z947,Z3988,Z947,Z947⟩,(R u96 Z1616 96),Z2346⟩,⟨⟨Z474,Z3247,Z474,Z474⟩,⟨Z1110,Z4069,Z1110,Z1110⟩,(R u100 Z1778 100),Z2435⟩,⟨⟨Z619,Z3489,Z619,Z619⟩,(R Z1319 u122 122),(R u7 Z1977 7),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u1 Z795 1),Z3911,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1459,Z2200,Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2792,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z858,Z3937,Z858,Z858⟩,(R u96 Z1508 96),(R u100 Z2257 100)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z2942 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z987,Z4014,Z987,Z987⟩,(R u96 Z1638 96),Z2377⟩,⟨⟨Z513,Z3304,Z513,Z513⟩,⟨Z1176,Z4116,Z1176,Z1176⟩,(R u100 Z1845 100),Z2475⟩,⟨⟨(R u70 Z670 70),Z3635,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1371 u123 123),(R u100 Z2042 100),Z2656⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u117 Z2833 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3958,Z894,Z894⟩,Z1532,Z2303⟩,⟨⟨(R u65 Z412 65),(R u61 (R u57 Z3112 57) 61),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1032,Z4033,Z1032,Z1032⟩,Z1698,Z2394⟩,⟨⟨Z554,Z3352,Z554,Z554⟩,⟨(R u121 Z1251 121),Z4134,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u117 Z1890 117),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨(R u71 Z714 71),Z3756,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1403,(R u121 Z2109 121),(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2857,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z921,Z3976,Z921,Z921⟩,(R u96 Z1569 96),Z2330⟩,⟨⟨Z450,(R (R Z3207 u122 122) u125 125),Z450,Z450⟩,⟨(R u6 Z1077 6),Z4054,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1744,Z2420⟩,⟨⟨Z579,Z3415,Z579,Z579⟩,⟨(R (R Z1295 u58 58) u154 154),Z4154,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R u70 Z1944 70),Z2586⟩,⟨⟨(R Z763 u32 32),Z3898,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u96 Z1419 96),Z2165,(R u117 Z2738 117)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2890,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z952,Z3996,Z952,Z952⟩,(R u96 Z1620 96),Z2357⟩,⟨⟨Z481,(R (R Z3260 u123 123) u125 125),Z481,Z481⟩,⟨(R u7 Z1127 7),Z4074,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1786,Z2450⟩,⟨⟨(R Z628 u69 69),Z3501,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1327,(R u71 Z1993 71),Z2627⟩,⟨⟨(R u65 Z826 65),Z3919,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1466,Z2209,Z2770⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2797,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z868,Z3942,Z868,Z868⟩,Z1512,Z2261⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3052,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z992,Z4018,Z992,Z992⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2381⟩,⟨⟨Z522,(R u96 Z3308 96),Z522,Z522⟩,⟨(R u96 Z1191 96),Z4121,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u100 Z1849 100),Z2484⟩,⟨⟨(R u70 Z677 70),Z3642,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1375,(R u100 Z2049 100),Z2665⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2837,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z898,Z3962,Z898,Z898⟩,Z1547,Z2309⟩,⟨⟨Z425,(R u61 (R Z3129 u53 53) 61),Z425,Z425⟩,⟨(R u117 Z1039 117),Z4039,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R Z1715 u36 36),Z2406⟩,⟨⟨Z558,Z3375,Z558,Z558⟩,⟨(R u121 Z1258 121),Z4139,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1905,(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨(R u71 Z723 71),Z3817,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1407 96),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2869,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z929,Z3980,Z929,Z929⟩,Z1573,Z2334⟩,⟨⟨Z457,Z3211,Z457,Z457⟩,⟨(R u70 Z1093 70),Z4059,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1760,Z2425⟩,⟨⟨(R Z601 u5 5),Z3427,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1303,Z4162,Z1303,Z1303⟩,(R u70 Z1950 70),(R Z2591 u122 122)⟩,⟨⟨Z772,Z3903,Z772,Z772⟩,Z1428,(R Z2169 u122 122),(R (R u117 Z2747 117) u125 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2896,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z973 u148 148),Z4000,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u96 Z1624 96),Z2361⟩,⟨⟨Z490,Z3292,Z490,Z490⟩,⟨(R u71 Z1142 71),Z4080,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1827 100),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z633,Z3546,Z633,Z633⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R u71 Z2000 71),(R Z2641 u123 123)⟩,⟨⟨(R u65 Z834 65),Z3923,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1477 u125 125),Z2218,(R Z2778 u53 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
